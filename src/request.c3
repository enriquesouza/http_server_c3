module foundation::http;


import std::core::ascii;
import std::core::string;
import std::core::types;
import std::core::mem;
import std::collections::list;
import std::time::clock;
import json_c3;


const sz REQUEST_MAXIMUM_HEADER_SECTION_BYTE_COUNT = 64 * 1024;

const sz REQUEST_MAXIMUM_LINE_BYTE_COUNT = 8 * 1024;

const int REQUEST_MAXIMUM_HEADER_COUNT = 100;

const int REQUEST_MAXIMUM_PATH_PART_COUNT = 12;

const sz REQUEST_READ_SCRATCH_BYTE_COUNT = 8 * 1024;

const long REQUEST_ARRIVAL_DEADLINE_MILLISECONDS = 3 * 1000;

const long REQUEST_HEADER_DEADLINE_MILLISECONDS = 5 * 1000;

const sz REQUEST_BODY_MINIMUM_THROUGHPUT_BYTES_PER_SECOND = 16 * 1024;
const long REQUEST_BODY_DEADLINE_CEILING_MILLISECONDS     = 120 * 1000;

const String REQUEST_CONTINUE_RESPONSE_TEXT = "HTTP/1.1 100 Continue\r\n\r\n";

const String REQUEST_HEADER_NAME_CONTENT_LENGTH    = "content-length";
const String REQUEST_HEADER_NAME_TRANSFER_ENCODING = "transfer-encoding";

const AsciiCharset REQUEST_OWS_SET = ascii::@create_set(" \t");

const long THE_INT64_MINIMUM = -9223372036854775807L - 1;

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

struct Request
{
	String method;
	String target_path;
	String query_string;
	String http_version;
	HeaderPair[] header_pairs;
	char[] body_bytes;
	bool keep_alive;
	DecodedQueryPair[] decoded_query_pairs;
	bool decoded_query_pairs_are_ready;
	String[REQUEST_MAXIMUM_PATH_PART_COUNT] path_parts;
	int path_part_count;
	RouteValue[REQUEST_MAXIMUM_PATH_PART_COUNT] route_value_slots;
	int route_value_count;
	QueryCollection query;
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

alias ByteSourceFn = fn sz(void* source_context, char[] destination, long maximum_wait_milliseconds);

alias ByteSinkFn = fn sz(void* sink_context, String bytes);

struct RequestReader
{
	void* source_context;
	ByteSourceFn source_read_fn;
	ByteSinkFn continue_write_fn;

	List{char} pending_buffer;
	sz consumed_byte_count;

	long phase_started_milliseconds;
	long phase_deadline_milliseconds;

	RequestRefusalKind last_refusal_kind;
}

enum BodyReadOutcome : int
{
	OK,
	MALFORMED,
	TOO_LARGE,
	TIMED_OUT,
}


fn long get_the_monotonic_milliseconds() @private
{
	return (long)(clock::now() / 1_000_000);
}


fn RequestReader* create_the_request_reader(void* source_context, ByteSourceFn source_read_fn, ByteSinkFn continue_write_fn)
{
	RequestReader* reader = mem::new(RequestReader);
	reader.source_context = source_context;
	reader.source_read_fn = source_read_fn;
	reader.continue_write_fn = continue_write_fn;
	reader.pending_buffer.init(mem);
	reader.consumed_byte_count = 0;
	reader.phase_started_milliseconds = 0;
	reader.phase_deadline_milliseconds = 0;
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

fn void arm_the_read_phase(RequestReader* reader, long budget_milliseconds) @private
{
	reader.phase_started_milliseconds = get_the_monotonic_milliseconds();
	reader.phase_deadline_milliseconds = reader.phase_started_milliseconds + budget_milliseconds;
}

fn void disarm_the_read_phase(RequestReader* reader) @private
{
	reader.phase_started_milliseconds = 0;
	reader.phase_deadline_milliseconds = 0;
}

fn long get_the_remaining_phase_milliseconds(RequestReader* reader) @private
{
	if (reader.phase_deadline_milliseconds == 0)
	{
		return 0;
	}
	return reader.phase_deadline_milliseconds - get_the_monotonic_milliseconds();
}

fn int receive_once_into_the_buffer(RequestReader* reader) @private
{
	while (true)
	{
		long remaining_milliseconds = get_the_remaining_phase_milliseconds(reader);
		if (remaining_milliseconds <= 0)
		{
			return -2;
		}
		char[REQUEST_READ_SCRATCH_BYTE_COUNT] scratch_bytes;
		sz received_byte_count = reader.source_read_fn(reader.source_context, scratch_bytes[0..], remaining_milliseconds);
		if (received_byte_count > 0)
		{
			reader.pending_buffer.push_all(scratch_bytes[:received_byte_count]);
			return 1;
		}
		if (received_byte_count == 0)
		{
			return 0;
		}
		if (received_byte_count == -2)
		{
			if (get_the_remaining_phase_milliseconds(reader) > 0)
			{
				continue;
			}
			return -2;
		}
		return -1;
	}
}

fn bool refill_until_the_buffer_holds(RequestReader* reader, sz needed_byte_count) @private
{
	while ((sz)reader.pending_buffer.len() < needed_byte_count)
	{
		if (receive_once_into_the_buffer(reader) != 1)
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
	String kept_bytes = (String)reader.pending_buffer.array_view()[reader.consumed_byte_count..];
	List{char} remaining_buffer;
	remaining_buffer.init(mem);
	remaining_buffer.push_all(kept_bytes);
	reader.pending_buffer.free();
	reader.pending_buffer = remaining_buffer;
	reader.consumed_byte_count = 0;
}


fn int wait_for_the_request_line_start(RequestReader* reader) @private
{
	if ((sz)reader.pending_buffer.len() > reader.consumed_byte_count)
	{
		return 1;
	}
	arm_the_read_phase(reader, REQUEST_ARRIVAL_DEADLINE_MILLISECONDS);
	int receive_result = receive_once_into_the_buffer(reader);
	disarm_the_read_phase(reader);
	if (receive_result == 1)
	{
		return 1;
	}
	return receive_result == -2 ? 0 : -1;
}

fn long read_the_header_section(RequestReader* reader) @private
{
	arm_the_read_phase(reader, REQUEST_HEADER_DEADLINE_MILLISECONDS);
	while (true)
	{
		sz? section_end_index = ((String)reader.pending_buffer.array_view()).index_of("\r\n\r\n");
		if (@ok(section_end_index))
		{
			sz? request_line_end_index = ((String)reader.pending_buffer.array_view()).index_of_char_from(
				'\r',
				reader.consumed_byte_count
			);
			if (@ok(
				request_line_end_index
			) && (request_line_end_index!! - reader.consumed_byte_count) > REQUEST_MAXIMUM_LINE_BYTE_COUNT)
			{
				reader.last_refusal_kind = RequestRefusalKind.REQUEST_LINE_TOO_LONG;
				disarm_the_read_phase(reader);
				return -3;
			}
			if ((section_end_index!! - reader.consumed_byte_count) > REQUEST_MAXIMUM_HEADER_SECTION_BYTE_COUNT)
			{
				reader.last_refusal_kind = RequestRefusalKind.HEADER_SECTION_TOO_LARGE;
				disarm_the_read_phase(reader);
				return -4;
			}
			disarm_the_read_phase(reader);
			return (long)section_end_index!!;
		}
		sz stored_byte_count = (sz)reader.pending_buffer.len();
		if (stored_byte_count - reader.consumed_byte_count > REQUEST_MAXIMUM_HEADER_SECTION_BYTE_COUNT)
		{
			reader.last_refusal_kind = RequestRefusalKind.HEADER_SECTION_TOO_LARGE;
			disarm_the_read_phase(reader);
			return -4;
		}
		int receive_result = receive_once_into_the_buffer(reader);
		if (receive_result == -2)
		{
			disarm_the_read_phase(reader);
			return -2;
		}
		if (receive_result != 1)
		{
			disarm_the_read_phase(reader);
			return -1;
		}
	}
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


fn String copy_the_head_into_the_pool(String section_bytes) @private
{
	return section_bytes.tcopy();
}

fn bool parse_the_request_line(Request* request, String request_line) @private
{
	sz? first_space_index = request_line.index_of_char(' ');
	if (!@ok(first_space_index) || first_space_index!! == 0)
	{
		return false;
	}
	sz? second_space_index = request_line.index_of_char_from(' ', first_space_index!! + 1);
	if (!@ok(second_space_index))
	{
		return false;
	}
	String version = request_line[second_space_index!! + 1..];
	if (version != "HTTP/1.0" && version != "HTTP/1.1")
	{
		return false;
	}
	request.method = request_line[:first_space_index!!];
	request.http_version = version;
	return true;
}

fn int split_the_path_into_segments(String path, String[] segments) @private
{
	int segment_count = 0;
	sz segment_cursor = 0;
	while (segment_cursor < path.len && path[segment_cursor] == '/')
	{
		segment_cursor = segment_cursor + 1;
	}
	while (segment_cursor < path.len && segment_count < segments.len)
	{
		sz? next_slash_index = path.index_of_char_from('/', segment_cursor);
		sz segment_end_index = @ok(next_slash_index) ? next_slash_index!! : path.len;
		segments[segment_count] = path[segment_cursor:segment_end_index - segment_cursor];
		segment_count = segment_count + 1;
		if (!@ok(next_slash_index))
		{
			return segment_count;
		}
		segment_cursor = next_slash_index!! + 1;
		if (segment_cursor == path.len && segment_count < segments.len)
		{
			segments[segment_count] = path[segment_cursor:0];
			segment_count = segment_count + 1;
			return segment_count;
		}
	}
	return segment_count;
}

fn bool parse_the_request_target(Request* request, String target)
{
	if (target.len == 0 || target[0] != '/')
	{
		return false;
	}
	sz? query_mark_index = target.index_of_char('?');
	if (!@ok(query_mark_index))
	{
		request.target_path = target;
		request.query_string = "";
	}
	else
	{
		request.target_path = target[:query_mark_index!!];
		request.query_string = target[query_mark_index!! + 1..];
	}
	request.path_part_count = split_the_path_into_segments(request.target_path, request.path_parts[0..]);
	return true;
}

fn bool append_the_header(Request* request, HeaderPair[] header_pair_block, String name, String raw_value) @private
{
	String header_value = raw_value.trim_charset(REQUEST_OWS_SET);
	if (name.len == 0)
	{
		return false;
	}
	if (name.contains_char(' ') || name.contains_char('\t'))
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

fn bool check_if_the_framing_headers_are_not_repeated(Request* request) @private
{
	int content_length_count    = 0;
	int transfer_encoding_count = 0;
	foreach (header_pair : request.header_pairs)
	{
		if (header_pair.name.compare_to_ignore_case(REQUEST_HEADER_NAME_CONTENT_LENGTH) == 0)
		{
			content_length_count = content_length_count + 1;
		}
		else if (header_pair.name.compare_to_ignore_case(REQUEST_HEADER_NAME_TRANSFER_ENCODING) == 0)
		{
			transfer_encoding_count = transfer_encoding_count + 1;
		}
	}
	return content_length_count <= 1 && transfer_encoding_count <= 1;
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
		sz? line_end_index = head.index_of_char_from('\r', line_start);
		sz line_end       = @ok(line_end_index) ? line_end_index!! : head.len;
		if (line_end == line_start)
		{
			return false;
		}
		if (head[line_start] == ' ' || head[line_start] == '\t')
		{
			return false;
		}
		sz? colon_index = head.index_of_char_from(':', line_start);
		if (!@ok(colon_index) || colon_index!! >= line_end)
		{
			return false;
		}
		if (!append_the_header(
			request,
			header_pair_block,
			head[line_start:colon_index!! - line_start],
			head[colon_index!! + 1:line_end - colon_index!! - 1]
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
	String[] list_members = commas.tsplit(",");
	foreach (list_member : list_members)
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
	request.keep_alive = request.http_version[7] == '1';
	String connection = get_the_header(request, "connection");
	if (check_if_the_list_carries_the_token(connection, "close"))
	{
		request.keep_alive = false;
	}
	if (check_if_the_list_carries_the_token(connection, "keep-alive"))
	{
		request.keep_alive = true;
	}
}

fn bool parse_the_head_of_the_request(RequestReader* reader, Request* request, sz section_end_index) @private
{
	sz section_start_index = reader.consumed_byte_count;
	String section_bytes  = (String)reader.pending_buffer.array_view()[section_start_index..section_end_index - 1];
	if (!check_if_the_header_section_carries_no_stray_control_byte(section_bytes))
	{
		return false;
	}
	String head                  = copy_the_head_into_the_pool(section_bytes);
	sz? maybe_request_line_end_index = head.index_of_char('\r');
	sz request_line_end_index       = @ok(maybe_request_line_end_index) ? maybe_request_line_end_index!! : head.len;
	String request_line           = head[:request_line_end_index];
	if (!parse_the_request_line(request, request_line))
	{
		return false;
	}
	sz? first_space_index = request_line.index_of_char(' ');
	sz? last_space_index  = request_line.rindex_of_char(' ');
	if (!@ok(first_space_index) || !@ok(last_space_index))
	{
		return false;
	}
	if (!parse_the_request_target(request, request_line[first_space_index!! + 1..last_space_index!! - 1]))
	{
		return false;
	}
	HeaderPair[] header_pair_block = mem::talloc_array(HeaderPair, REQUEST_MAXIMUM_HEADER_COUNT);
	request.header_pairs = header_pair_block[:0];
	if (!parse_the_header_lines(request, header_pair_block, head, request_line_end_index + 1))
	{
		return false;
	}
	if (!check_if_the_framing_headers_are_not_repeated(request))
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
	return request != null ? request.target_path : "";
}

fn String get_the_query_string(Request* request)
{
	return request != null ? request.query_string : "";
}

fn String get_the_method(Request* request)
{
	return request != null ? request.method : "";
}

fn String get_the_protocol(Request* request)
{
	return request != null ? request.http_version : "";
}

fn String get_the_body(Request* request)
{
	return request != null ? (String)request.body_bytes : "";
}

fn String get_the_content_type(Request* request)
{
	return get_the_header(request, RESPONSE_HEADER_CONTENT_TYPE);
}

macro void @read_the_json_body(#request, #response, #body, #refusal_text = EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT)
{
	var body_maybe = json_c3::from_json{$Typefrom($Typeof(#body))}(get_the_body(#request));
	if (@catch(body_maybe))
	{
		write_the_invalid_error_to_the_response(#response, #refusal_text);
		return;
	}
	#body = body_maybe!!;
}

fn bool read_the_json_body(Request* request, HttpResponse* response, Value* out_body)<Value>
{
	return read_the_json_body_with_the_refusal(request, response, EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT, out_body);
}

fn bool read_the_json_body_with_the_refusal(
	Request* request,
	HttpResponse* response,
	String refusal_text,
	Value* out_body
)<Value>
{
	Value? body_maybe = json_c3::from_json{Value}(get_the_body(request));
	if (@catch(body_maybe))
	{
		write_the_invalid_error_to_the_response(response, refusal_text);
		return false;
	}
	*out_body = body_maybe!!;
	return true;
}

fn bool has_json_content_type(Request* request)
{
	String media_type = get_the_header(request, RESPONSE_HEADER_CONTENT_TYPE);
	String plain_json = RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT;
	return media_type.len >= plain_json.len && media_type[:plain_json.len].compare_to_ignore_case(plain_json) == 0;
}

fn long parse_the_content_length(String content_length_value) @private
{
	if (content_length_value.len == 0)
	{
		return -1;
	}
	foreach (content_length_byte : content_length_value)
	{
		if (content_length_byte < '0' || content_length_byte > '9')
		{
			return -1;
		}
	}
	long? parsed_length = read_the_whole_number_from_the_text_span(content_length_value);
	if (!@ok(parsed_length))
	{
		return -1;
	}
	return parsed_length!!;
}

fn long parse_the_chunk_size(String chunk_size_line) @private
{
	long parsed_size = 0;
	sz digit_index   = 0;
	while (digit_index < chunk_size_line.len && chunk_size_line[digit_index] != ';')
	{
		long digit_value = get_the_hex_digit_value(chunk_size_line[digit_index]);
		if (digit_value < 0 || parsed_size > THE_CHUNK_SIZE_SANITY_BOUND)
		{
			return -1;
		}
		parsed_size = parsed_size * 16 + digit_value;
		digit_index = digit_index + 1;
	}
	return digit_index == 0 ? -1 : parsed_size;
}

fn long read_the_line_end(RequestReader* reader, sz start_index, sz line_start_index) @private
{
	sz scan_index = start_index;
	while (true)
	{
		String stored_bytes = (String)reader.pending_buffer.array_view();
		sz? line_end_index   = stored_bytes.index_of_char_from('\r', scan_index);
		if (@ok(line_end_index))
		{
			if (line_end_index!! - line_start_index > REQUEST_MAXIMUM_LINE_BYTE_COUNT)
			{
				return -1;
			}
			return (long)line_end_index!!;
		}
		if (stored_bytes.len - line_start_index > REQUEST_MAXIMUM_LINE_BYTE_COUNT)
		{
			return -1;
		}
		if (receive_once_into_the_buffer(reader) != 1)
		{
			return -1;
		}
	}
}

fn long read_the_complete_line_end(RequestReader* reader, sz start_index) @private
{
	long line_end_index = read_the_line_end(reader, start_index, start_index);
	if (line_end_index < 0)
	{
		return line_end_index;
	}
	if (!refill_until_the_buffer_holds(reader, (sz)line_end_index + 2))
	{
		return -1;
	}
	return line_end_index;
}

fn long take_the_line(RequestReader* reader, sz start_index, String* out_line) @private
{
	long line_end_index = read_the_complete_line_end(reader, start_index);
	if (line_end_index < 0)
	{
		return -1;
	}
	String stored_bytes = (String)reader.pending_buffer.array_view();
	*out_line = stored_bytes[start_index:(sz)line_end_index - start_index].tcopy();
	return line_end_index + 2;
}

fn void arm_the_body_phase(RequestReader* reader, sz announced_body_byte_count) @private
{
	sz throughput_budget_milliseconds = (announced_body_byte_count / REQUEST_BODY_MINIMUM_THROUGHPUT_BYTES_PER_SECOND)
		* 1000;
	long budget_milliseconds         = (long)throughput_budget_milliseconds < REQUEST_HEADER_DEADLINE_MILLISECONDS ? REQUEST_HEADER_DEADLINE_MILLISECONDS
		: ((long)throughput_budget_milliseconds > REQUEST_BODY_DEADLINE_CEILING_MILLISECONDS ? REQUEST_BODY_DEADLINE_CEILING_MILLISECONDS
			: (long)throughput_budget_milliseconds);
	arm_the_read_phase(reader, budget_milliseconds);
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
	if (request.http_version != "HTTP/1.1")
	{
		return;
	}
	sz ignore_written_byte_count = (sz)reader.continue_write_fn(reader.source_context, REQUEST_CONTINUE_RESPONSE_TEXT);
	(void)ignore_written_byte_count;
}

fn BodyReadOutcome refuse_the_body_read_failure(RequestReader* reader) @private
{
	long remaining_milliseconds = get_the_remaining_phase_milliseconds(reader);
	disarm_the_read_phase(reader);
	return remaining_milliseconds > 0 ? BodyReadOutcome.MALFORMED : BodyReadOutcome.TIMED_OUT;
}

fn BodyReadOutcome read_the_body_with_the_content_length(
	RequestReader* reader,
	Request* request,
	sz body_start_index,
	sz maximum_body_byte_count,
	String content_length_header
) @private
{
	long content_length = parse_the_content_length(content_length_header);
	if (content_length < 0)
	{
		return BodyReadOutcome.MALFORMED;
	}
	if ((ulong)content_length > (ulong)maximum_body_byte_count)
	{
		return BodyReadOutcome.TOO_LARGE;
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
	sz next_chunk_index     = body_start_index;
	sz total_body_byte_count = 0;
	arm_the_body_phase(reader, maximum_body_byte_count);
	while (true)
	{
		String chunk_size_line;
		long next_index = take_the_line(reader, next_chunk_index, &chunk_size_line);
		if (next_index < 0)
		{
			return refuse_the_body_read_failure(reader);
		}
		next_chunk_index = (sz)next_index;
		long chunk_size = parse_the_chunk_size(chunk_size_line);
		if (chunk_size < 0)
		{
			disarm_the_read_phase(reader);
			return BodyReadOutcome.MALFORMED;
		}
		if (chunk_size == 0)
		{
			break;
		}
		total_body_byte_count = total_body_byte_count + (sz)chunk_size;
		if (total_body_byte_count > maximum_body_byte_count)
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
			return BodyReadOutcome.MALFORMED;
		}
		next_chunk_index = next_chunk_index + (sz)chunk_size + 2;
	}
	while (true)
	{
		String trailer_line;
		long next_index = take_the_line(reader, next_chunk_index, &trailer_line);
		if (next_index < 0)
		{
			return BodyReadOutcome.MALFORMED;
		}
		next_chunk_index = (sz)next_index;
		if (trailer_line.len == 0)
		{
			break;
		}
	}
	request.body_bytes = ((String)reassembled_body_buffer.array_view())[:reassembled_body_buffer.len()].tcopy();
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
	String transfer_encoding = get_the_header(request, REQUEST_HEADER_NAME_TRANSFER_ENCODING);
	String content_length    = get_the_header(request, REQUEST_HEADER_NAME_CONTENT_LENGTH);
	if (transfer_encoding.len > 0)
	{
		if (content_length.len > 0)
		{
			return BodyReadOutcome.MALFORMED;
		}
		if (!check_if_the_list_carries_the_token(transfer_encoding, "chunked"))
		{
			return BodyReadOutcome.MALFORMED;
		}
		return read_the_chunked_body(reader, request, body_start_index, maximum_body_byte_count);
	}
	if (content_length.len > 0)
	{
		return read_the_body_with_the_content_length(reader, request, body_start_index, maximum_body_byte_count, content_length);
	}
	request.body_bytes = "";
	reader.consumed_byte_count = body_start_index;
	return BodyReadOutcome.OK;
}

fn Request* read_the_request(RequestReader* reader, sz maximum_body_byte_count)
{
	if (reader == null || reader.source_read_fn == null)
	{
		return null;
	}
	reader.last_refusal_kind = RequestRefusalKind.NONE;
	disarm_the_read_phase(reader);
	drop_the_consumed_bytes(reader);
	if (wait_for_the_request_line_start(reader) != 1)
	{
		return null;
	}
	Request* request = mem::tnew(Request);
	request.query = { .request = request };
	request.method = "";
	request.target_path = "";
	request.query_string = "";
	request.http_version = "";
	request.body_bytes = "";
	request.keep_alive = false;
	request.decoded_query_pairs_are_ready = false;
	request.path_part_count = 0;
	request.route_value_count = 0;
	long section_end_index = read_the_header_section(reader);
	if (section_end_index == -3 || section_end_index == -4)
	{
		return null;
	}
	if (section_end_index == -2)
	{
		reader.last_refusal_kind = RequestRefusalKind.HEADER_PHASE_TIMED_OUT;
		return null;
	}
	if (section_end_index < 0)
	{
		return null;
	}
	if (!parse_the_head_of_the_request(reader, request, (sz)section_end_index))
	{
		return null;
	}
	write_the_continue_expectation(reader, request);
	BodyReadOutcome outcome = read_the_message_body(reader, request, maximum_body_byte_count, (sz)section_end_index + 4);
	if (outcome == BodyReadOutcome.TOO_LARGE)
	{
		reader.last_refusal_kind = RequestRefusalKind.BODY_TOO_LARGE;
		return null;
	}
	if (outcome == BodyReadOutcome.TIMED_OUT)
	{
		reader.last_refusal_kind = RequestRefusalKind.BODY_PHASE_TIMED_OUT;
		return null;
	}
	if (outcome != BodyReadOutcome.OK)
	{
		return null;
	}
	return request;
}


fn ulong? read_the_digits_from_the_span(String digit, ulong maximum_value) @private
{
	ulong accumulated = 0;
	foreach (digit_byte : digit)
	{
		if (digit_byte < '0' || digit_byte > '9')
		{
			return REQUEST_ABSENT~;
		}
		ulong digit_number = (ulong)(digit_byte - '0');
		if (accumulated > (maximum_value - digit_number) / 10)
		{
			return REQUEST_ABSENT~;
		}
		accumulated = accumulated * 10 + digit_number;
	}
	return accumulated;
}

fn long? read_the_whole_number_from_the_text_span(String text) @private
{
	if (text.len == 0)
	{
		return REQUEST_ABSENT~;
	}
	bool is_negative    = text[0] == '-';
	sz first_digit_index = (text[0] == '+' || is_negative) ? 1 : 0;
	if (first_digit_index >= text.len)
	{
		return REQUEST_ABSENT~;
	}
	ulong maximum_value = is_negative ? 9223372036854775808UL : 9223372036854775807UL;
	ulong? accumulated = read_the_digits_from_the_span(text[first_digit_index..], maximum_value);
	if (!@ok(accumulated))
	{
		return REQUEST_ABSENT~;
	}
	if (is_negative)
	{
		return accumulated!! == 9223372036854775808UL ? THE_INT64_MINIMUM : -(long)accumulated!!;
	}
	return (long)accumulated!!;
}

fn long get_the_hex_digit_value(char digit_byte) @private
{
	if (digit_byte >= '0' && digit_byte <= '9')
	{
		return (long)(digit_byte - '0');
	}
	if (digit_byte >= 'a' && digit_byte <= 'f')
	{
		return (long)(digit_byte - 'a') + 10;
	}
	if (digit_byte >= 'A' && digit_byte <= 'F')
	{
		return (long)(digit_byte - 'A') + 10;
	}
	return -1;
}


fn String decode_the_form_text_span(String span) @private
{
	if (span.len == 0)
	{
		return "";
	}
	char[] decoded_bytes = mem::talloc_array(char, span.len);
	sz read_index        = 0;
	sz write_index       = 0;
	while (read_index < span.len)
	{
		char raw_byte = span[read_index];
		if (raw_byte == '+')
		{
			decoded_bytes[write_index++] = ' ';
			read_index++;
			continue;
		}
		if (raw_byte == '%' && read_index + 2 < span.len && get_the_hex_digit_value(
			span[read_index + 1]
		) >= 0 && get_the_hex_digit_value(span[read_index + 2]) >= 0)
		{
			decoded_bytes[write_index++] = (char)(get_the_hex_digit_value(
				span[read_index + 1]
			) * 16 + get_the_hex_digit_value(span[read_index + 2]));
			read_index = read_index + 3;
			continue;
		}
		decoded_bytes[write_index++] = raw_byte;
		read_index++;
	}
	return (String)decoded_bytes[:write_index];
}


fn int count_the_query_pair_count(String raw_query) @private
{
	if (raw_query.len == 0)
	{
		return 0;
	}
	int ampersand_count = 0;
	foreach (raw_byte : raw_query)
	{
		if (raw_byte == '&')
		{
			ampersand_count = ampersand_count + 1;
		}
	}
	return 1 + ampersand_count;
}

fn void fill_the_decoded_query_pair_list_once(Request* request) @private
{
	if (request.decoded_query_pairs_are_ready)
	{
		return;
	}
	String raw_query = request.query_string;
	int pair_count   = count_the_query_pair_count(raw_query);
	if (pair_count == 0)
	{
		request.decoded_query_pairs_are_ready = true;
		return;
	}
	DecodedQueryPair* pair_block = (DecodedQueryPair*)mem::talloc_array(DecodedQueryPair, (sz)pair_count);
	sz written_pair_count         = 0;
	sz pair_cursor               = 0;
	while (pair_cursor < raw_query.len)
	{
		sz? ampersand_index  = raw_query.index_of_char_from('&', pair_cursor);
		sz pair_end_index     = @ok(ampersand_index) ? ampersand_index!! : raw_query.len;
		sz? equals_index     = raw_query.index_of_char_from('=', pair_cursor);
		bool carries_value   = @ok(equals_index) && equals_index!! < pair_end_index;
		sz name_end_index     = carries_value ? equals_index!! : pair_end_index;
		String decoded_name  = decode_the_form_text_span(raw_query[pair_cursor:name_end_index - pair_cursor]);
		String decoded_value = "";
		if (carries_value)
		{
			sz value_start_index = name_end_index + 1;
			decoded_value = decode_the_form_text_span(raw_query[value_start_index:pair_end_index - value_start_index]);
		}
		pair_block[written_pair_count] = { .name = decoded_name, .parameter_value = decoded_value };
		written_pair_count = written_pair_count + 1;
		pair_cursor = pair_end_index + 1;
	}
	request.decoded_query_pairs = pair_block[:written_pair_count];
	request.decoded_query_pairs_are_ready = true;
}

fn String get_the_query_value(Request* request, String name, bool* out_found)
{
	*out_found = false;
	if (request == null)
	{
		return "";
	}
	fill_the_decoded_query_pair_list_once(request);
	foreach (decoded_pair : request.decoded_query_pairs)
	{
		if (decoded_pair.name == name)
		{
			*out_found = true;
			return decoded_pair.parameter_value;
		}
	}
	return "";
}

fn String QueryCollection.get(&self, String name) @operator([])
{
	bool was_found = false;
	return get_the_query_value(self.request, name, &was_found);
}

fn bool QueryCollection.contains(&self, String name)
{
	bool was_found = false;
	(void)get_the_query_value(self.request, name, &was_found);
	return was_found;
}

macro Value? convert_the_request_text(String raw) <Value> @private
{
	$if Value == String:
		return raw;
	$else
		$if Value == bool:
			String folded = raw.to_lower_tcopy();
			if (folded == "true" || folded == "1") return true;
			if (folded == "false" || folded == "0") return false;
			return REQUEST_ABSENT~;
		$else
			$if Value == float:
				float? parsed = raw.to_float();
				if (@catch(parsed)) return REQUEST_ABSENT~;
				return parsed!!;
			$else
				$if Value::kind == TypeKind.FLOAT:
					double? parsed = raw.to_double();
					if (@catch(parsed)) return REQUEST_ABSENT~;
					return (Value)parsed!!;
				$else
					$if Value::kind == TypeKind.SIGNED_INT ||| Value::kind == TypeKind.UNSIGNED_INT:
						return string::to_integer{Value}(raw);
					$else
						$if Value::kind == TypeKind.POINTER:
							var $Inner = Value::inner;
							$Inner? parsed_inner = convert_the_request_text{$Inner}(raw);
							if (@catch(parsed_inner)) return REQUEST_ABSENT~;
							$Inner* slot = mem::talloc($Inner);
							*slot = parsed_inner!!;
							return slot;
						$else
							$error "unsupported query type";
						$endif
					$endif
				$endif
			$endif
		$endif
	$endif
}

macro Value? query(Request* request, String name) <Value>
{
	bool was_found = false;
	String raw    = get_the_query_value(request, name, &was_found);
	if (!was_found)
	{
		return REQUEST_ABSENT~;
	}
	return convert_the_request_text{Value}(raw);
}

macro Value path(Request* request, String name) <Value>
{
	String? raw_maybe = find_the_route_value(request, name);
	$if Value == String:
		return @ok(raw_maybe) ? raw_maybe!! : "";
	$else
		$if Value::kind == TypeKind.POINTER:
			if (@catch(raw_maybe))
			{
				return null;
			}
			var $Inner = Value::inner;
			$Inner? parsed = convert_the_request_text{$Inner}(raw_maybe!!);
			if (@catch(parsed))
			{
				return null;
			}
			$Inner* slot = mem::talloc($Inner);
			*slot = parsed!!;
			return slot;
		$else
			$error "path supports String or pointer types";
		$endif
	$endif
}

excuse { REQUEST_ABSENT, }