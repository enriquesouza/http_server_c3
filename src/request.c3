module foundation::http;


import std::core::ascii;
import std::core::string;
import std::core::types;
import std::core::mem;
import std::collections::list;
import std::collections::maybe;
import std::math;
import std::net::url;
import std::time;
import std::time::clock;
import json_c3;


const sz REQUEST_MAXIMUM_HEADER_SECTION_BYTE_COUNT = 64 * 1024;

const sz REQUEST_MAXIMUM_LINE_BYTE_COUNT = 8 * 1024;

const int REQUEST_MAXIMUM_HEADER_COUNT = 100;

const int REQUEST_MAXIMUM_PATH_PART_COUNT = 12;

const sz REQUEST_READ_SCRATCH_BYTE_COUNT = 8 * 1024;

const Duration REQUEST_ARRIVAL_DEADLINE = 3 * time::SEC;

const Duration REQUEST_HEADER_DEADLINE = 5 * time::SEC;

const sz REQUEST_BODY_MINIMUM_THROUGHPUT_BYTES_PER_SECOND = 16 * 1024;
const Duration REQUEST_BODY_DEADLINE_CEILING = 120 * time::SEC;

const int REQUEST_MAXIMUM_TRAILER_COUNT = 100;

const sz REQUEST_MAXIMUM_TRAILER_SECTION_BYTE_COUNT = 64 * 1024;

const String REQUEST_CONTINUE_RESPONSE_TEXT = "HTTP/1.1 100 Continue\r\n\r\n";

const String REQUEST_HEADER_NAME_CONTENT_LENGTH    = "content-length";
const String REQUEST_HEADER_NAME_TRANSFER_ENCODING = "transfer-encoding";

const AsciiCharset REQUEST_OWS_SET = ascii::@create_set(" \t");

const AsciiCharset REQUEST_TOKEN_SET = ascii::@create_set("!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz");

const String REQUEST_HEADER_NAME_HOST = "host";

const long THE_CHUNK_SIZE_SANITY_BOUND = ((long)1) << 56;


struct HeaderPair
{
	String name;
	String header_value;
}

struct DecodedQueryPair
{
	String name;
	String parameter_value;
}

struct RouteValue
{
	String name;
	String value;
}

struct QueryCollection
{
	Request* request;
}

enum HttpVersion : (String text)
{
	HTTP_1_0 { "HTTP/1.0" },
	HTTP_1_1 { "HTTP/1.1" },
}

struct Request
{
	String method;
	String target_path;
	String query_string;
	HttpVersion http_version;
	HeaderPair[] header_pairs;
	char[] body_bytes;
	bool keep_alive;
	DecodedQueryPair[] decoded_query_pairs;
	bool decoded_query_pairs_are_ready;
	String[REQUEST_MAXIMUM_PATH_PART_COUNT] path_parts;
	int path_part_count;
	RouteValue[REQUEST_MAXIMUM_PATH_PART_COUNT] route_value_slots;
	int route_value_count;
	String peer_address;
	bool trusts_the_forwarded_name;
	QueryCollection query;
	Allocator arena;
	any[] provided_states;
}

enum RequestRefusalKind : int
{
	NONE,
	BODY_TOO_LARGE,
	REQUEST_LINE_TOO_LONG,
	HEADER_SECTION_TOO_LARGE,
	HEADER_PHASE_TIMED_OUT,
	BODY_PHASE_TIMED_OUT,
	ARENA_EXHAUSTED,
}

excuse { REQUEST_SOURCE_TIMED_OUT, REQUEST_SOURCE_FAILED, REQUEST_SINK_FAILED }

alias ByteSourceFn = fn sz?(void* source_context, char[] destination, Duration maximum_wait);

alias ByteSinkFn = fn sz?(void* sink_context, String bytes);

alias BodyLimitFn = fn sz(Request* request);

struct RequestReader
{
	void* source_context;
	ByteSourceFn source_read_fn;
	ByteSinkFn continue_write_fn;
	BodyLimitFn body_limit_fn;

	List{char} pending_buffer;
	sz consumed_byte_count;

	Maybe{Clock} phase_deadline;

	RequestRefusalKind last_refusal_kind;
}

enum BodyReadOutcome : int
{
	OK,
	MALFORMED,
	TOO_LARGE,
	TIMED_OUT,
}


fn RequestReader* create_the_request_reader(void* source_context, ByteSourceFn source_read_fn, ByteSinkFn continue_write_fn)
{
	RequestReader* reader = mem::new(RequestReader);
	reader.source_context = source_context;
	reader.source_read_fn = source_read_fn;
	reader.continue_write_fn = continue_write_fn;
	reader.body_limit_fn = null;
	reader.pending_buffer.init(mem);
	reader.consumed_byte_count = 0;
	reader.phase_deadline.reset();
	reader.last_refusal_kind = RequestRefusalKind.NONE;
	return reader;
}

fn void dispose_the_request_reader(RequestReader* reader)
{
	if (reader == null)
	{
		return;
	}
	reader.pending_buffer.free();
	mem::free(reader);
}

fn void arm_the_read_phase(RequestReader* reader, Duration budget) @private
{
	reader.phase_deadline.set(clock::now() + budget);
}

fn void disarm_the_read_phase(RequestReader* reader) @private
{
	reader.phase_deadline.reset();
}

fn Duration get_the_remaining_phase_duration(RequestReader* reader) @private
{
	if (try deadline = reader.phase_deadline.get())
	{
		return deadline.nano_diff(clock::now()).to_duration();
	}
	return time::DURATION_ZERO;
}

enum ReceiveOutcome : int @private
{
	RECEIVED,
	EOF,
	TIMED_OUT,
	FAILED,
}

fn ReceiveOutcome receive_once_into_the_buffer(RequestReader* reader) @private
{
	while (true)
	{
		Duration remaining = get_the_remaining_phase_duration(reader);
		if (remaining <= time::DURATION_ZERO)
		{
			return ReceiveOutcome.TIMED_OUT;
		}
		char[REQUEST_READ_SCRATCH_BYTE_COUNT] scratch_bytes;
		sz? received_byte_count = reader.source_read_fn(reader.source_context, scratch_bytes[..], remaining);
		if (catch err = received_byte_count)
		{
			if (err == REQUEST_SOURCE_TIMED_OUT)
			{
				if (get_the_remaining_phase_duration(reader) > time::DURATION_ZERO)
				{
					continue;
				}
				return ReceiveOutcome.TIMED_OUT;
			}
			return ReceiveOutcome.FAILED;
		}
		if (received_byte_count > 0)
		{
			reader.pending_buffer.push_all(scratch_bytes[:received_byte_count]);
			return ReceiveOutcome.RECEIVED;
		}
		return ReceiveOutcome.EOF;
	}
}

fn bool refill_until_the_buffer_holds(RequestReader* reader, sz needed_byte_count) @private
{
	while (reader.pending_buffer.len() < needed_byte_count)
	{
		if (receive_once_into_the_buffer(reader) != ReceiveOutcome.RECEIVED)
		{
			return false;
		}
	}
	return true;
}

fn void drop_the_consumed_bytes(RequestReader* reader) @private
{
	if (reader.consumed_byte_count == 0)
	{
		return;
	}
	sz kept_byte_count = (sz)reader.pending_buffer.len() - reader.consumed_byte_count;
	if (kept_byte_count == 0)
	{
		reader.pending_buffer.clear();
		reader.consumed_byte_count = 0;
		return;
	}
	char[] pending_view = reader.pending_buffer.array_view();
	mem::move(pending_view[..kept_byte_count], pending_view[reader.consumed_byte_count..], kept_byte_count);
	reader.pending_buffer.size = kept_byte_count;
	reader.consumed_byte_count = 0;
}


enum RequestStartOutcome : int @private
{
	READY,
	TIMED_OUT,
	CLOSED,
}

fn RequestStartOutcome wait_for_the_request_line_start(RequestReader* reader) @private
{
	if (reader.pending_buffer.len() > reader.consumed_byte_count)
	{
		return RequestStartOutcome.READY;
	}
	arm_the_read_phase(reader, REQUEST_ARRIVAL_DEADLINE);
	ReceiveOutcome receive_result = receive_once_into_the_buffer(reader);
	disarm_the_read_phase(reader);
	switch (receive_result)
	{
		case ReceiveOutcome.RECEIVED:
			return RequestStartOutcome.READY;
		case ReceiveOutcome.TIMED_OUT:
			return RequestStartOutcome.TIMED_OUT;
		case ReceiveOutcome.EOF:
		case ReceiveOutcome.FAILED:
			return RequestStartOutcome.CLOSED;
	}
}

excuse
{
	HEADER_READ_FAILED,
	HEADER_PHASE_TIMED_OUT,
	REQUEST_LINE_TOO_LONG,
	HEADER_SECTION_TOO_LARGE,
}

fn sz? read_the_header_section(RequestReader* reader) @private
{
	arm_the_read_phase(reader, REQUEST_HEADER_DEADLINE);
	defer disarm_the_read_phase(reader);
	sz section_start_index = reader.consumed_byte_count;
	sz scan_start_index = section_start_index;
	while (true)
	{
		String stored_bytes = (String)reader.pending_buffer.array_view();
		if (try found_offset = stored_bytes[scan_start_index..].index_of("\r\n\r\n"))
		{
			sz section_end_index = scan_start_index + found_offset;
			sz request_line_end_index = stored_bytes.index_of_char_from('\r', section_start_index) ?? section_end_index;
			if (request_line_end_index - section_start_index > REQUEST_MAXIMUM_LINE_BYTE_COUNT)
			{
				reader.last_refusal_kind = RequestRefusalKind.REQUEST_LINE_TOO_LONG;
				return REQUEST_LINE_TOO_LONG~;
			}
			if (section_end_index - section_start_index > REQUEST_MAXIMUM_HEADER_SECTION_BYTE_COUNT)
			{
				reader.last_refusal_kind = RequestRefusalKind.HEADER_SECTION_TOO_LARGE;
				return HEADER_SECTION_TOO_LARGE~;
			}
			return section_end_index;
		}
		if (stored_bytes.len - section_start_index > REQUEST_MAXIMUM_HEADER_SECTION_BYTE_COUNT + 3)
		{
			reader.last_refusal_kind = RequestRefusalKind.HEADER_SECTION_TOO_LARGE;
			return HEADER_SECTION_TOO_LARGE~;
		}
		if (stored_bytes.len > scan_start_index + 3)
		{
			scan_start_index = stored_bytes.len - 3;
		}
		switch (receive_once_into_the_buffer(reader))
		{
			case ReceiveOutcome.RECEIVED:
				continue;
			case ReceiveOutcome.TIMED_OUT:
				return HEADER_PHASE_TIMED_OUT~;
			case ReceiveOutcome.EOF:
			case ReceiveOutcome.FAILED:
				return HEADER_READ_FAILED~;
		}
	}
}

fn bool check_if_the_text_is_a_token(String text) @private
{
	if (text.len == 0)
	{
		return false;
	}
	return array::@all(text, fn bool (char text_byte, sz index) => REQUEST_TOKEN_SET.contains(text_byte));
}

fn bool check_if_the_header_section_carries_no_stray_control_byte(String section_bytes) @private
{
	foreach (byte_index, section_byte : section_bytes)
	{
		if (section_byte == '\t')
		{
			continue;
		}
		if (section_byte == '\r')
		{
			if (byte_index + 1 >= section_bytes.len || section_bytes[byte_index + 1] != '\n')
			{
				return false;
			}
			continue;
		}
		if (section_byte == '\n')
		{
			if (byte_index == 0 || section_bytes[byte_index - 1] != '\r')
			{
				return false;
			}
			continue;
		}
		if (ascii::is_cntrl(section_byte))
		{
			return false;
		}
	}
	return true;
}


fn bool parse_the_request_line(Request* request, String request_line) @private
{
	String[3] parts;
	String[]? split_parts = request_line.split_to_buffer(" ", parts[0..]);
	if (catch split_parts)
	{
		return false;
	}
	if (split_parts.len != 3)
	{
		return false;
	}
	String method = split_parts[0];
	String target = split_parts[1];
	String version = split_parts[2];
	if (!check_if_the_text_is_a_token(method))
	{
		return false;
	}
	if (version == "HTTP/1.0")
	{
		request.http_version = HttpVersion.HTTP_1_0;
	}
	else if (version == "HTTP/1.1")
	{
		request.http_version = HttpVersion.HTTP_1_1;
	}
	else
	{
		return false;
	}
	request.method = method;
	return parse_the_request_target(request, target);
}

fn int? split_the_path_into_segments(String path, String[] segments) @private
{
	String trimmed_path = path.trim_left("/");
	if (trimmed_path.len == 0)
	{
		return 0;
	}
	String[]? split_segments = trimmed_path.split_to_buffer("/", segments);
	if (catch err = split_segments)
	{
		return err~;
	}
	return (int)split_segments.len;
}

fn bool parse_the_request_target(Request* request, String target)
{
	if (!target.starts_with("/") || !array::@all(target, fn bool (char target_byte, sz index) => target_byte.is_graph()))
	{
		return false;
	}
	if (try query_mark_index = target.index_of_char('?'))
	{
		request.target_path = target[:query_mark_index];
		request.query_string = target[query_mark_index + 1..];
	}
	else
	{
		request.target_path = target;
		request.query_string = "";
	}
	int? path_part_count = split_the_path_into_segments(request.target_path, request.path_parts[0..]);
	if (catch path_part_count)
	{
		return false;
	}
	request.path_part_count = path_part_count;
	return true;
}

fn bool append_the_header(Request* request, HeaderPair[] header_pair_block, String name, String raw_value) @private
{
	String header_value = raw_value.trim_charset(REQUEST_OWS_SET);
	if (!check_if_the_text_is_a_token(name))
	{
		return false;
	}
	if (request.header_pairs.len >= REQUEST_MAXIMUM_HEADER_COUNT)
	{
		return false;
	}
	header_pair_block[request.header_pairs.len] = { .name = name, .header_value = header_value };
	request.header_pairs = header_pair_block[:request.header_pairs.len + 1];
	return true;
}

fn int count_the_header(Request* request, String name) @private
{
	int header_count = 0;
	foreach (header_pair : request.header_pairs)
	{
		if (header_pair.name.compare_to_ignore_case(name) == 0)
		{
			header_count = header_count + 1;
		}
	}
	return header_count;
}

fn bool check_if_the_singleton_headers_are_valid(Request* request) @private
{
	if (count_the_header(request, REQUEST_HEADER_NAME_CONTENT_LENGTH) > 1)
	{
		return false;
	}
	if (count_the_header(request, REQUEST_HEADER_NAME_TRANSFER_ENCODING) > 1)
	{
		return false;
	}
	int host_count = count_the_header(request, REQUEST_HEADER_NAME_HOST);
	if (host_count > 1)
	{
		return false;
	}
	return host_count == 1 || request.http_version == HttpVersion.HTTP_1_0;
}

fn bool parse_the_header_lines(Request* request, HeaderPair[] header_pair_block, String head, sz line_start_index) @private
{
	sz line_start = line_start_index;
	while (line_start < head.len)
	{
		if (head[line_start] == '\n')
		{
			line_start = line_start + 1;
			continue;
		}
		sz line_end       = head.index_of_char_from('\r', line_start) ?? head.len;
		if (line_end == line_start)
		{
			return false;
		}
		if (head[line_start].is_blank())
		{
			return false;
		}
		sz colon_index;
		if (try found_colon = head.index_of_char_from(':', line_start))
		{
			if (found_colon >= line_end)
			{
				return false;
			}
			colon_index = found_colon;
		}
		else
		{
			return false;
		}
		if (!append_the_header(
			request,
			header_pair_block,
			head[line_start:colon_index - line_start],
			head[colon_index + 1:line_end - colon_index - 1]
		))
		{
			return false;
		}
		line_start = line_end + 1;
	}
	return true;
}

fn bool check_if_the_list_carries_the_token(String commas, String token) @private
{
	Splitter list_members = commas.tokenize_all(",");
	while (try String list_member = list_members.next())
	{
		String trimmed_token = list_member.trim_charset(REQUEST_OWS_SET);
		if (trimmed_token.compare_to_ignore_case(token) == 0)
		{
			return true;
		}
	}
	return false;
}

fn void decide_keep_alive(Request* request) @private
{
	bool keep_alive = request.http_version == HttpVersion.HTTP_1_1;
	bool saw_close = false;
	bool saw_keep_alive = false;
	foreach (&header_pair : request.header_pairs)
	{
		if (header_pair.name.compare_to_ignore_case("connection") != 0)
		{
			continue;
		}
		if (check_if_the_list_carries_the_token(header_pair.header_value, "close"))
		{
			saw_close = true;
		}
		if (check_if_the_list_carries_the_token(header_pair.header_value, "keep-alive"))
		{
			saw_keep_alive = true;
		}
	}
	if (saw_close)
	{
		request.keep_alive = false;
		return;
	}
	if (saw_keep_alive)
	{
		request.keep_alive = true;
		return;
	}
	request.keep_alive = keep_alive;
}

fn bool parse_the_head_of_the_request(RequestReader* reader, Request* request, sz section_end_index) @private
{
	sz section_start_index = reader.consumed_byte_count;
	String section_bytes  = (String)reader.pending_buffer.array_view()[section_start_index..section_end_index - 1];
	if (!check_if_the_header_section_carries_no_stray_control_byte(section_bytes))
	{
		return false;
	}
	String head = section_bytes.copy(request.arena);
	sz request_line_end_index = head.index_of_char('\r') ?? head.len;
	if (!parse_the_request_line(request, head[:request_line_end_index]))
	{
		return false;
	}
	HeaderPair[] header_pair_block = alloc::alloc_array(request.arena, HeaderPair, REQUEST_MAXIMUM_HEADER_COUNT);
	request.header_pairs = header_pair_block[:0];
	if (!parse_the_header_lines(request, header_pair_block, head, request_line_end_index + 1))
	{
		return false;
	}
	if (!check_if_the_singleton_headers_are_valid(request))
	{
		return false;
	}
	decide_keep_alive(request);
	return true;
}


fn String get_the_header(Request* request, String name)
{
	if (request == null)
	{
		return "";
	}
	foreach (header_pair : request.header_pairs)
	{
		if (header_pair.name.compare_to_ignore_case(name) == 0)
		{
			return header_pair.header_value;
		}
	}
	return "";
}

fn String get_the_path(Request* request)
{
	if (request == null)
	{
		return "";
	}
	return request.target_path;
}

fn String get_the_query_string(Request* request)
{
	if (request == null)
	{
		return "";
	}
	return request.query_string;
}

fn String get_the_method(Request* request)
{
	if (request == null)
	{
		return "";
	}
	return request.method;
}

fn String get_the_protocol(Request* request)
{
	if (request == null)
	{
		return "";
	}
	return request.http_version.text;
}

fn String get_the_body(Request* request)
{
	if (request == null)
	{
		return "";
	}
	return (String)request.body_bytes;
}

fn String get_the_content_type(Request* request)
{
	return get_the_header(request, RESPONSE_HEADER_CONTENT_TYPE);
}

macro void @read_the_json_body(#request, #response, #body, #refusal_text = EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT)
{
	if (try parsed_body = json_c3::from_json{$Typefrom($Typeof(#body))}(get_the_body(#request)))
	{
		#body = parsed_body;
	}
	else
	{
		write_the_invalid_error_to_the_response(#response, #refusal_text);
		return;
	}
}

fn bool read_the_json_body(Request* request, HttpResponse* response, Body* out_body)<Body>
{
	return read_the_json_body_with_the_refusal{Body}(request, response, EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT, out_body);
}

fn bool read_the_json_body_with_the_refusal(
	Request* request,
	HttpResponse* response,
	String refusal_text,
	Body* out_body
)<Body>
{
	if (try parsed_body = json_c3::from_json{Body}(get_the_body(request)))
	{
		*out_body = parsed_body;
		return true;
	}
	write_the_invalid_error_to_the_response(response, refusal_text);
	return false;
}

fn bool has_json_content_type(Request* request)
{
	String media_type = get_the_header(request, RESPONSE_HEADER_CONTENT_TYPE);
	String plain_json = RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT;
	return media_type.len >= plain_json.len && media_type[:plain_json.len].compare_to_ignore_case(plain_json) == 0;
}

fn long? parse_the_content_length(String content_length_value) @private
{
	if (content_length_value.len == 0)
	{
		return REQUEST_ABSENT~;
	}
	if (!array::@all(content_length_value, fn bool (char content_length_byte, sz index) => content_length_byte.is_digit()))
	{
		return REQUEST_ABSENT~;
	}
	if (try parsed = content_length_value.to_long())
	{
		return parsed;
	}
	return REQUEST_ABSENT~;
}

fn long? parse_the_chunk_size(String chunk_size_line) @private
{
	sz digit_index = chunk_size_line.index_of_char(';') ?? chunk_size_line.len;
	if (digit_index == 0)
	{
		return REQUEST_ABSENT~;
	}
	String hex_span = chunk_size_line[:digit_index];
	if (!array::@all(hex_span, fn bool (char chunk_digit_byte, sz index) => chunk_digit_byte.is_xdigit()))
	{
		return REQUEST_ABSENT~;
	}
	long? maybe_size = hex_span.to_long(16);
	if (catch maybe_size)
	{
		return REQUEST_ABSENT~;
	}
	long parsed_size = maybe_size;
	if ((parsed_size >> 4) > THE_CHUNK_SIZE_SANITY_BOUND)
	{
		return REQUEST_ABSENT~;
	}
	if (array::@any(chunk_size_line[digit_index..], fn bool (char extension_byte, sz index) => extension_byte != '\t' && extension_byte.is_cntrl()))
	{
		return REQUEST_ABSENT~;
	}
	return parsed_size;
}

fn sz? read_the_line_end(RequestReader* reader, sz start_index, sz line_start_index) @private
{
	sz scan_index = start_index;
	while (true)
	{
		String stored_bytes = (String)reader.pending_buffer.array_view();
		if (try line_end_index = stored_bytes.index_of_char_from('\r', scan_index))
		{
			if (line_end_index - line_start_index > REQUEST_MAXIMUM_LINE_BYTE_COUNT)
			{
				return REQUEST_ABSENT~;
			}
			return line_end_index;
		}
		if (stored_bytes.len - line_start_index > REQUEST_MAXIMUM_LINE_BYTE_COUNT)
		{
			return REQUEST_ABSENT~;
		}
		if (receive_once_into_the_buffer(reader) != ReceiveOutcome.RECEIVED)
		{
			return REQUEST_ABSENT~;
		}
	}
}

fn sz? read_the_complete_line_end(RequestReader* reader, sz start_index) @private
{
	sz? maybe_line_end_index = read_the_line_end(reader, start_index, start_index);
	if (catch maybe_line_end_index)
	{
		return REQUEST_ABSENT~;
	}
	sz line_end_index = maybe_line_end_index;
	if (!refill_until_the_buffer_holds(reader, line_end_index + 2))
	{
		return REQUEST_ABSENT~;
	}
	return line_end_index;
}

struct ReadLine @private
{
	String line;
	sz next_index;
}

fn ReadLine? take_the_line(RequestReader* reader, sz start_index) @private
{
	sz? maybe_line_end_index = read_the_complete_line_end(reader, start_index);
	if (catch maybe_line_end_index)
	{
		return REQUEST_ABSENT~;
	}
	sz line_end_index = maybe_line_end_index;
	String stored_bytes = (String)reader.pending_buffer.array_view();
	if (stored_bytes[line_end_index + 1] != '\n')
	{
		return REQUEST_ABSENT~;
	}
	return {
		.line = stored_bytes[start_index:line_end_index - start_index].tcopy(),
		.next_index = line_end_index + 2,
	};
}

fn void arm_the_body_phase(RequestReader* reader, sz announced_body_byte_count) @private
{
	sz throughput_seconds = announced_body_byte_count / REQUEST_BODY_MINIMUM_THROUGHPUT_BYTES_PER_SECOND;
	sz ceiling_seconds = (sz)(REQUEST_BODY_DEADLINE_CEILING / time::SEC);
	Duration throughput_budget = time::sec((long)min(throughput_seconds, ceiling_seconds));
	Duration budget = math::clamp(
		throughput_budget,
		REQUEST_HEADER_DEADLINE,
		REQUEST_BODY_DEADLINE_CEILING
	);
	arm_the_read_phase(reader, budget);
}

fn void write_the_continue_expectation(RequestReader* reader, Request* request) @private
{
	if (reader.continue_write_fn == null)
	{
		return;
	}
	String expectation = get_the_header(request, "expect");
	if (expectation.len == 0 || expectation.compare_to_ignore_case("100-continue") != 0)
	{
		return;
	}
	if (request.http_version != HttpVersion.HTTP_1_1)
	{
		return;
	}
	(void)reader.continue_write_fn(reader.source_context, REQUEST_CONTINUE_RESPONSE_TEXT);
}

fn BodyReadOutcome refuse_the_body_read_failure(RequestReader* reader) @private
{
	Duration remaining = get_the_remaining_phase_duration(reader);
	disarm_the_read_phase(reader);
	if (remaining > time::DURATION_ZERO)
	{
		return BodyReadOutcome.MALFORMED;
	}
	return BodyReadOutcome.TIMED_OUT;
}

fn BodyReadOutcome read_the_body_with_the_content_length(
	RequestReader* reader,
	Request* request,
	sz body_start_index,
	sz maximum_body_byte_count,
	String content_length_header
) @private
{
	long? content_length = parse_the_content_length(content_length_header);
	if (catch content_length)
	{
		return BodyReadOutcome.MALFORMED;
	}
	if ((ulong)content_length > (ulong)maximum_body_byte_count)
	{
		return BodyReadOutcome.TOO_LARGE;
	}
	if (content_length > 0)
	{
		write_the_continue_expectation(reader, request);
	}
	arm_the_body_phase(reader, (sz)content_length);
	if (!refill_until_the_buffer_holds(reader, body_start_index + (sz)content_length))
	{
		return refuse_the_body_read_failure(reader);
	}
	disarm_the_read_phase(reader);
	String stored_bytes = (String)reader.pending_buffer.array_view();
	request.body_bytes = stored_bytes[body_start_index:(sz)content_length].tcopy();
	reader.consumed_byte_count = body_start_index + (sz)content_length;
	return BodyReadOutcome.OK;
}

fn BodyReadOutcome read_the_chunked_body(
	RequestReader* reader,
	Request* request,
	sz body_start_index,
	sz maximum_body_byte_count
) @private
{
	List{char} reassembled_body_buffer;
	reassembled_body_buffer.tinit();
	defer reassembled_body_buffer.free();
	if (maximum_body_byte_count < 0)
	{
		disarm_the_read_phase(reader);
		return BodyReadOutcome.TOO_LARGE;
	}
	sz next_chunk_index     = body_start_index;
	sz total_body_byte_count = 0;
	arm_the_body_phase(reader, maximum_body_byte_count);
	while (true)
	{
		ReadLine? chunk_line = take_the_line(reader, next_chunk_index);
		if (catch chunk_line)
		{
			return refuse_the_body_read_failure(reader);
		}
		String chunk_size_line = chunk_line.line;
		next_chunk_index = chunk_line.next_index;
		long? chunk_size = parse_the_chunk_size(chunk_size_line);
		if (catch chunk_size)
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.MALFORMED;
		}
		if (chunk_size == 0)
		{
			break;
		}
		if ((sz)chunk_size > maximum_body_byte_count - total_body_byte_count)
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.TOO_LARGE;
		}
		total_body_byte_count = total_body_byte_count + (sz)chunk_size;
		if (next_chunk_index > sz::max - 2 || (sz)chunk_size > sz::max - next_chunk_index - 2)
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.TOO_LARGE;
		}
		if (!refill_until_the_buffer_holds(reader, next_chunk_index + (sz)chunk_size + 2))
		{
			return refuse_the_body_read_failure(reader);
		}
		String stored_bytes = (String)reader.pending_buffer.array_view();
		reassembled_body_buffer.push_all(stored_bytes[next_chunk_index:(sz)chunk_size]);
		if (stored_bytes[next_chunk_index + (sz)chunk_size] != '\r'
			|| stored_bytes[next_chunk_index + (sz)chunk_size + 1] != '\n')
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.MALFORMED;
		}
		next_chunk_index = next_chunk_index + (sz)chunk_size + 2;
	}
	int trailer_line_count      = 0;
	sz trailer_byte_total_count = 0;
	while (true)
	{
		ReadLine? read_line = take_the_line(reader, next_chunk_index);
		if (catch read_line)
		{
			return refuse_the_body_read_failure(reader);
		}
		String trailer_line = read_line.line;
		next_chunk_index = read_line.next_index;
		if (trailer_line.len == 0)
		{
			break;
		}
		if (!check_if_the_header_section_carries_no_stray_control_byte(trailer_line))
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.MALFORMED;
		}
		trailer_line_count = trailer_line_count + 1;
		trailer_byte_total_count = trailer_byte_total_count + trailer_line.len;
		if (trailer_byte_total_count > REQUEST_MAXIMUM_TRAILER_SECTION_BYTE_COUNT)
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.TOO_LARGE;
		}
		if (trailer_line_count > REQUEST_MAXIMUM_TRAILER_COUNT)
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.MALFORMED;
		}
	}
	disarm_the_read_phase(reader);
	request.body_bytes = reassembled_body_buffer.to_tarray();
	reader.consumed_byte_count = next_chunk_index;
	return BodyReadOutcome.OK;
}

fn BodyReadOutcome read_the_message_body(
	RequestReader* reader,
	Request* request,
	sz maximum_body_byte_count,
	sz body_start_index
) @private
{
	bool has_transfer_encoding = count_the_header(request, REQUEST_HEADER_NAME_TRANSFER_ENCODING) > 0;
	bool has_content_length = count_the_header(request, REQUEST_HEADER_NAME_CONTENT_LENGTH) > 0;
	if (has_transfer_encoding)
	{
		if (has_content_length || request.http_version != HttpVersion.HTTP_1_1)
		{
			return BodyReadOutcome.MALFORMED;
		}
		if (get_the_header(request, REQUEST_HEADER_NAME_TRANSFER_ENCODING).compare_to_ignore_case("chunked") != 0)
		{
			return BodyReadOutcome.MALFORMED;
		}
		write_the_continue_expectation(reader, request);
		return read_the_chunked_body(reader, request, body_start_index, maximum_body_byte_count);
	}
	if (has_content_length)
	{
		return read_the_body_with_the_content_length(reader, request, body_start_index, maximum_body_byte_count, get_the_header(request, REQUEST_HEADER_NAME_CONTENT_LENGTH));
	}
	request.body_bytes = "";
	reader.consumed_byte_count = body_start_index;
	return BodyReadOutcome.OK;
}

fn Request*? read_the_request(RequestReader* reader, sz maximum_body_byte_count)
{
	if (reader == null || reader.source_read_fn == null)
	{
		return REQUEST_ABSENT~;
	}
	reader.last_refusal_kind = RequestRefusalKind.NONE;
	disarm_the_read_phase(reader);
	drop_the_consumed_bytes(reader);
	if (wait_for_the_request_line_start(reader) != RequestStartOutcome.READY)
	{
		return REQUEST_ABSENT~;
	}
	Request* request = mem::tnew(Request);
	request.query = { .request = request };
	request.arena = tmem;
	sz? section_end_index = read_the_header_section(reader);
	if (catch header_fault = section_end_index)
	{
		if (header_fault == HEADER_PHASE_TIMED_OUT)
		{
			reader.last_refusal_kind = RequestRefusalKind.HEADER_PHASE_TIMED_OUT;
		}
		return REQUEST_ABSENT~;
	}
	if (!parse_the_head_of_the_request(reader, request, section_end_index))
	{
		return REQUEST_ABSENT~;
	}
	sz body_limit = maximum_body_byte_count;
	if (reader.body_limit_fn != null)
	{
		body_limit = math::clamp(reader.body_limit_fn(request), (sz)0, maximum_body_byte_count);
	}
	BodyReadOutcome outcome = read_the_message_body(reader, request, body_limit, section_end_index + 4);
	switch (outcome)
	{
		case BodyReadOutcome.OK:
			return request;
		case BodyReadOutcome.TOO_LARGE:
			reader.last_refusal_kind = RequestRefusalKind.BODY_TOO_LARGE;
			return REQUEST_ABSENT~;
		case BodyReadOutcome.TIMED_OUT:
			reader.last_refusal_kind = RequestRefusalKind.BODY_PHASE_TIMED_OUT;
			return REQUEST_ABSENT~;
		case BodyReadOutcome.MALFORMED:
			return REQUEST_ABSENT~;
	}
}


fn long? read_the_whole_number_from_the_text_span(String text) @private
{
	String digit_run = text;
	if (text.len > 0 && (text[0] == '+' || text[0] == '-'))
	{
		digit_run = text[1..];
	}
	if (digit_run.len == 0)
	{
		return REQUEST_ABSENT~;
	}
	if (!array::@all(digit_run, fn bool (char digit_byte, sz index) => digit_byte.is_digit()))
	{
		return REQUEST_ABSENT~;
	}
	if (try whole_number = text.to_long())
	{
		return whole_number;
	}
	return REQUEST_ABSENT~;
}


fn String decode_the_form_text_span(Allocator arena, String span) @private
{
	if (span.len == 0)
	{
		return "";
	}
	if (try decoded = url::decode(arena, span, url::UrlEncodingMode.QUERY))
	{
		return decoded;
	}
	return "";
}

fn void fill_the_decoded_query_pair_list_once(Request* request) @private
{
	if (request.decoded_query_pairs_are_ready)
	{
		return;
	}
	String raw_query = request.query_string;
	if (raw_query.len == 0)
	{
		request.decoded_query_pairs_are_ready = true;
		return;
	}
	Allocator arena = tmem;
	if (request.arena != null)
	{
		arena = request.arena;
	}
	List{DecodedQueryPair} pairs;
	pairs.init(arena, raw_query.count("&") + 1);
	Splitter pair_splitter = raw_query.tokenize_all("&", true);
	while (try String raw_pair = pair_splitter.next())
	{
		String decoded_name;
		String decoded_value = "";
		if (try equals_index = raw_pair.index_of_char('='))
		{
			decoded_name = decode_the_form_text_span(arena, raw_pair[:equals_index]);
			decoded_value = decode_the_form_text_span(arena, raw_pair[equals_index + 1..]);
		}
		else
		{
			decoded_name = decode_the_form_text_span(arena, raw_pair);
		}
		pairs.push({ .name = decoded_name, .parameter_value = decoded_value });
	}
	request.decoded_query_pairs = pairs.array_view();
	request.decoded_query_pairs_are_ready = true;
}

fn String? get_the_query_value(Request* request, String name)
{
	if (request == null)
	{
		return REQUEST_ABSENT~;
	}
	fill_the_decoded_query_pair_list_once(request);
	foreach (decoded_pair : request.decoded_query_pairs)
	{
		if (decoded_pair.name == name)
		{
			return decoded_pair.parameter_value;
		}
	}
	return REQUEST_ABSENT~;
}

fn String QueryCollection.get(&self, String name) @operator([])
{
	return get_the_query_value(self.request, name) ?? "";
}

fn bool QueryCollection.contains(&self, String name)
{
	return @ok(get_the_query_value(self.request, name));
}

macro TextValue? convert_the_request_text(String raw) <TextValue> @private
{
	$if TextValue == String:
		return raw;
	$else
		$if TextValue == bool:
			if (raw.compare_to_ignore_case("true") == 0 || raw == "1")
			{
				return true;
			}
			if (raw.compare_to_ignore_case("false") == 0 || raw == "0")
			{
				return false;
			}
			return REQUEST_ABSENT~;
		$else
			$if TextValue == float:
				if (try parsed = raw.to_float())
				{
					return parsed;
				}
				return REQUEST_ABSENT~;
			$else
				$if TextValue::kind == TypeKind.FLOAT:
					if (try parsed = raw.to_double())
					{
						return (TextValue)parsed;
					}
					return REQUEST_ABSENT~;
				$else
					$if TextValue::kind == TypeKind.SIGNED_INT ||| TextValue::kind == TypeKind.UNSIGNED_INT:
						return string::to_integer{TextValue}(raw);
					$else
						$error "unsupported query type";
					$endif
				$endif
			$endif
		$endif
	$endif
}

macro QueryValue? query(Request* request, String name) <QueryValue>
{
	if (try raw = get_the_query_value(request, name))
	{
		return convert_the_request_text{QueryValue}(raw);
	}
	return REQUEST_ABSENT~;
}

macro PathValue path(Request* request, String name) <PathValue>
{
	$if PathValue == String:
		return find_the_route_value(request, name) ?? "";
	$else
		$if PathValue::kind == TypeKind.POINTER:
			if (try raw = find_the_route_value(request, name))
			{
				var $Inner = PathValue::inner;
			if (try parsed = convert_the_request_text{$Inner}(raw))
			{
				$Inner* slot = @tclone(parsed);
				return slot;
			}
			}
			return null;
		$else
			$error "path supports String or pointer types";
		$endif
	$endif
}

fn State* state(Request* request)<State>
{
	if (request == null)
	{
		return null;
	}
	foreach (any entry : request.provided_states)
	{
		if (entry.type == State::typeid)
		{
			return (State*)entry.ptr;
		}
	}
	return null;
}

excuse { REQUEST_ABSENT, }