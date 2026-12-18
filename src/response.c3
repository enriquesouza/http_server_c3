module foundation::http;


import std::io;
import std::collections::list;
import std::collections::maybe;
import std::core::ascii;
import std::core::dstring;
import std::core::mem;
import std::core::string;
import std::net::tcp;
import std::time;
import std::time::clock;
import libc;
import moka;
import json_c3;


const String HTTP_REQUEST_NUMBER_HEADER = "x-request-id";

const String RESPONSE_HEADER_CONTENT_TYPE               = "content-type";
const String RESPONSE_HEADER_CONTENT_LENGTH             = "content-length";
const String RESPONSE_HEADER_VARY                       = "vary";
const String RESPONSE_HEADER_RETRY_AFTER                = "retry-after";
const String RESPONSE_HEADER_CONTENT_DISPOSITION        = "content-disposition";
const String RESPONSE_HEADER_STRICT_TRANSPORT_SECURITY  = "strict-transport-security";
const String RESPONSE_HEADER_CACHE_CONTROL              = "cache-control";
const String RESPONSE_CACHE_CONTROL_PRIVATE_NO_STORE    = "private, no-store";
const String RESPONSE_CONTENT_TYPE_JSON_TEXT            = "application/json; charset=utf-8";
const String RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT      = "application/json";
const String RESPONSE_CONTENT_TYPE_TEXT_TEXT            = "text/plain; charset=utf-8";
const String RESPONSE_HEADER_CONTENT_ENCODING           = "content-encoding";
const String RESPONSE_ENCODING_BROTLI_TEXT              = "br";
const String RESPONSE_HEADER_ACCEPT_ENCODING            = "accept-encoding";
const String RESPONSE_VARY_ACCEPT_ENCODING              = "Accept-Encoding";
const String RESPONSE_LINE_STRICT_TRANSPORT_SECURITY    = "strict-transport-security: max-age=63072000; includeSubDomains; preload\r\n";
const String RESPONSE_STATUS_LINE_UNKNOWN_PREFIX_TEXT   = "HTTP/1.1 ";
const String RESPONSE_STATUS_LINE_UNKNOWN_SUFFIX_TEXT   = " \r\n";
const String RESPONSE_HEADER_CONTENT_LENGTH_PREFIX_TEXT = "content-length: ";
const String RESPONSE_HEADER_LINE_END_TEXT              = "\r\n\r\n";

const int HTTP_STATUS_OK = 200;


const int HTTP_STATUS_PAYLOAD_TOO_LARGE = 413;


struct SendBlock
{
	void* block_base;
	sz block_byte_count;
}

extern fn CInt writev(CInt socket_descriptor, SendBlock* blocks, CInt block_count) @cname("writev");

const CInt RESPONSE_SEND_FLAGS = env::LINUX ??? 0x4000 : 0;


const int RESPONSE_MAXIMUM_HEADER_COUNT = 64;

const Duration RESPONSE_SEND_TOTAL_DEADLINE = time::MIN;

enum PrebuiltStatusLine : int
{
	OK,
	CREATED,
	ACCEPTED,
	NO_CONTENT,
	PARTIAL_CONTENT,
	MOVED_PERMANENTLY,
	FOUND,
	NOT_MODIFIED,
	TEMPORARY_REDIRECT,
	PERMANENT_REDIRECT,
	BAD_REQUEST,
	UNAUTHORIZED,
	FORBIDDEN,
	NOT_FOUND,
	METHOD_NOT_ALLOWED,
	NOT_ACCEPTABLE,
	REQUEST_TIMEOUT,
	CONFLICT,
	GONE,
	PAYLOAD_TOO_LARGE,
	UNSUPPORTED_MEDIA_TYPE,
	UNPROCESSABLE_ENTITY,
	TOO_MANY_REQUESTS,
	REQUEST_HEADER_FIELDS_TOO_LARGE,
	INTERNAL_SERVER_ERROR,
	NOT_IMPLEMENTED,
	BAD_GATEWAY,
	SERVICE_UNAVAILABLE,
	GATEWAY_TIMEOUT,
}

fn int PrebuiltStatusLine.status_code(self)
{
	switch (self)
	{
		case OK: return 200;
		case CREATED: return 201;
		case ACCEPTED: return 202;
		case NO_CONTENT: return 204;
		case PARTIAL_CONTENT: return 206;
		case MOVED_PERMANENTLY: return 301;
		case FOUND: return 302;
		case NOT_MODIFIED: return 304;
		case TEMPORARY_REDIRECT: return 307;
		case PERMANENT_REDIRECT: return 308;
		case BAD_REQUEST: return 400;
		case UNAUTHORIZED: return 401;
		case FORBIDDEN: return 403;
		case NOT_FOUND: return 404;
		case METHOD_NOT_ALLOWED: return 405;
		case NOT_ACCEPTABLE: return 406;
		case REQUEST_TIMEOUT: return 408;
		case CONFLICT: return 409;
		case GONE: return 410;
		case PAYLOAD_TOO_LARGE: return 413;
		case UNSUPPORTED_MEDIA_TYPE: return 415;
		case UNPROCESSABLE_ENTITY: return 422;
		case TOO_MANY_REQUESTS: return 429;
		case REQUEST_HEADER_FIELDS_TOO_LARGE: return 431;
		case INTERNAL_SERVER_ERROR: return 500;
		case NOT_IMPLEMENTED: return 501;
		case BAD_GATEWAY: return 502;
		case SERVICE_UNAVAILABLE: return 503;
		case GATEWAY_TIMEOUT: return 504;
	}
}

fn String PrebuiltStatusLine.status_line(self)
{
	switch (self)
	{
		case OK: return "HTTP/1.1 200 OK\r\n";
		case CREATED: return "HTTP/1.1 201 Created\r\n";
		case ACCEPTED: return "HTTP/1.1 202 Accepted\r\n";
		case NO_CONTENT: return "HTTP/1.1 204 No Content\r\n";
		case PARTIAL_CONTENT: return "HTTP/1.1 206 Partial Content\r\n";
		case MOVED_PERMANENTLY: return "HTTP/1.1 301 Moved Permanently\r\n";
		case FOUND: return "HTTP/1.1 302 Found\r\n";
		case NOT_MODIFIED: return "HTTP/1.1 304 Not Modified\r\n";
		case TEMPORARY_REDIRECT: return "HTTP/1.1 307 Temporary Redirect\r\n";
		case PERMANENT_REDIRECT: return "HTTP/1.1 308 Permanent Redirect\r\n";
		case BAD_REQUEST: return "HTTP/1.1 400 Bad Request\r\n";
		case UNAUTHORIZED: return "HTTP/1.1 401 Unauthorized\r\n";
		case FORBIDDEN: return "HTTP/1.1 403 Forbidden\r\n";
		case NOT_FOUND: return "HTTP/1.1 404 Not Found\r\n";
		case METHOD_NOT_ALLOWED: return "HTTP/1.1 405 Method Not Allowed\r\n";
		case NOT_ACCEPTABLE: return "HTTP/1.1 406 Not Acceptable\r\n";
		case REQUEST_TIMEOUT: return "HTTP/1.1 408 Request Timeout\r\n";
		case CONFLICT: return "HTTP/1.1 409 Conflict\r\n";
		case GONE: return "HTTP/1.1 410 Gone\r\n";
		case PAYLOAD_TOO_LARGE: return "HTTP/1.1 413 Payload Too Large\r\n";
		case UNSUPPORTED_MEDIA_TYPE: return "HTTP/1.1 415 Unsupported Media Type\r\n";
		case UNPROCESSABLE_ENTITY: return "HTTP/1.1 422 Unprocessable Entity\r\n";
		case TOO_MANY_REQUESTS: return "HTTP/1.1 429 Too Many Requests\r\n";
		case REQUEST_HEADER_FIELDS_TOO_LARGE: return "HTTP/1.1 431 Request Header Fields Too Large\r\n";
		case INTERNAL_SERVER_ERROR: return "HTTP/1.1 500 Internal Server Error\r\n";
		case NOT_IMPLEMENTED: return "HTTP/1.1 501 Not Implemented\r\n";
		case BAD_GATEWAY: return "HTTP/1.1 502 Bad Gateway\r\n";
		case SERVICE_UNAVAILABLE: return "HTTP/1.1 503 Service Unavailable\r\n";
		case GATEWAY_TIMEOUT: return "HTTP/1.1 504 Gateway Timeout\r\n";
	}
}

const String RESPONSE_REFUSAL_HEAD_TEXT = "HTTP/1.1 500 Internal Server Error\r\ncontent-length: 0\r\n\r\n";

enum SecurityHeader : int
{
	PERMISSIONS_POLICY,
	REFERRER_POLICY,
	CONTENT_SECURITY_POLICY,
	X_FRAME_OPTIONS,
	X_CONTENT_TYPE_OPTIONS,
}

fn String SecurityHeader.name(self)
{
	switch (self)
	{
		case PERMISSIONS_POLICY: return "permissions-policy";
		case REFERRER_POLICY: return "referrer-policy";
		case CONTENT_SECURITY_POLICY: return "content-security-policy";
		case X_FRAME_OPTIONS: return "x-frame-options";
		case X_CONTENT_TYPE_OPTIONS: return "x-content-type-options";
	}
}

fn String SecurityHeader.line(self)
{
	switch (self)
	{
		case PERMISSIONS_POLICY: return "permissions-policy: geolocation=(), microphone=(), camera=()\r\n";
		case REFERRER_POLICY: return "referrer-policy: strict-origin-when-cross-origin\r\n";
		case CONTENT_SECURITY_POLICY: return "content-security-policy: default-src 'none'; frame-ancestors 'none'; base-uri 'none'\r\n";
		case X_FRAME_OPTIONS: return "x-frame-options: DENY\r\n";
		case X_CONTENT_TYPE_OPTIONS: return "x-content-type-options: nosniff\r\n";
	}
}

const AsciiCharset RESPONSE_OWS_SET = ascii::@create_set(" \t");

alias CachedBodyReleaseFn = fn void(CachedBody* cached_body);
alias ErrorRendererFn = fn String(String message);

struct HttpResponse
{
	int status;
	List{HeaderPair} header_pairs;
	DString body_buffer;
	Maybe{char[]} borrowed_body_bytes;
	CachedBody* cached_body;
	CachedBodyReleaseFn release_the_cached_body;
	ErrorRendererFn error_renderer;
	bool has_unwritable_header;
}

fn HttpResponse* create_the_response()
{
	HttpResponse* response = mem::tnew(HttpResponse);
	response.status = 0;
	response.header_pairs.init(tmem);
	response.body_buffer = dstring::new(tmem);
	response.borrowed_body_bytes.reset();
	response.cached_body = null;
	response.release_the_cached_body = null;
	response.error_renderer = null;
	response.has_unwritable_header = false;
	return response;
}

fn void write_the_borrowed_json_to_the_response(HttpResponse* response, int status, String json_body, String content_type)
{
	response.status = status;
	response.borrowed_body_bytes.set(json_body);
	response.body_buffer.clear();
	response.body_buffer.append_char('B');
	write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, content_type);
	write_the_header_to_the_response(response, RESPONSE_HEADER_VARY, RESPONSE_VARY_ACCEPT_ENCODING);
}

fn void release_the_cached_body_of_the_response(HttpResponse* response) @private
{
	if (response == null)
	{
		return;
	}
	if (response.cached_body != null && response.release_the_cached_body != null)
	{
		response.release_the_cached_body(response.cached_body);
	}
	response.cached_body = null;
	response.release_the_cached_body = null;
}

fn void dispose_the_response(HttpResponse* response)
{
	if (response == null)
	{
		return;
	}
	release_the_cached_body_of_the_response(response);
	response.header_pairs = { };
	response.body_buffer = { };
	response.borrowed_body_bytes.reset();
	response.cached_body = null;
	response.release_the_cached_body = null;
	response.error_renderer = null;
}

fn char[] read_the_body_bytes_of_the_response(HttpResponse* response)
{
	if (response == null)
	{
		return {};
	}
	char[] body_bytes = response.body_buffer.str_view();
	if (try borrowed = response.borrowed_body_bytes.get() && body_bytes.len > 0)
	{
		body_bytes = borrowed;
	}
	return body_bytes;
}

fn void clear_the_body_of_the_response(HttpResponse* response)
{
	if (response == null)
	{
		return;
	}
	response.body_buffer.clear();
	response.borrowed_body_bytes.reset();
}


fn bool check_if_the_header_text_is_writable(String text) @private
{
	return !array::@any(text, fn bool (char text_byte, sz index) => text_byte != '\t' && text_byte.is_cntrl());
}

fn bool check_if_the_header_is_writable(String name, String value) @private
{
	return check_if_the_text_is_a_token(name) && check_if_the_header_text_is_writable(value);
}

fn bool check_if_the_header_is_framing(String name) @private
{
	return name.compare_to_ignore_case(RESPONSE_HEADER_CONTENT_LENGTH) == 0 || name.compare_to_ignore_case(REQUEST_HEADER_NAME_TRANSFER_ENCODING) == 0;
}

fn void latch_the_unwritable_header_refusal(HttpResponse* response) @private
{
	if (!response.has_unwritable_header)
	{
		io::eprintn("a response header carried a control byte or an invalid name — the response is refused");
		response.has_unwritable_header = true;
	}
}

fn void write_the_header_to_the_response(HttpResponse* response, String name, String value)
{
	if (response == null)
	{
		return;
	}
	if (!check_if_the_header_is_writable(name, value))
	{
		latch_the_unwritable_header_refusal(response);
		return;
	}
	if (response.header_pairs.len() >= RESPONSE_MAXIMUM_HEADER_COUNT)
	{
		return;
	}
	response.header_pairs.reserve(1);
	Allocator header_allocator = response.header_pairs.allocator;
	response.header_pairs.push({
		.name = name.copy(header_allocator),
		.header_value = value.copy(header_allocator),
	});
}

fn void write_the_retry_after_header_to_the_response(HttpResponse* response, long retry_after_seconds)
{
	if (response == null)
	{
		return;
	}
	write_the_header_to_the_response(response, RESPONSE_HEADER_RETRY_AFTER, string::tformat("%d", retry_after_seconds));
}


fn void write_the_buffer_body_to_the_response(HttpResponse* response, int status, String body) @private
{
	if (response == null)
	{
		return;
	}
	response.status = status;
	response.body_buffer.clear();
	response.borrowed_body_bytes.reset();
	if (body.len > 0)
	{
		response.body_buffer.append(body);
	}
}

fn void write_the_status_line_to_the_response(HttpResponse* response, int status)
{
	write_the_buffer_body_to_the_response(response, status, "");
}

fn void write_the_no_content_response(HttpResponse* response)
{
	write_the_status_line_to_the_response(response, 204);
}

fn void write_the_private_no_store_headers(HttpResponse* response)
{
	write_the_header_to_the_response(response, RESPONSE_HEADER_CACHE_CONTROL, "private, no-store, max-age=0");
	write_the_header_to_the_response(response, "pragma", "no-cache");
	write_the_header_to_the_response(response, RESPONSE_HEADER_VARY, "Cookie, Authorization");
}

fn void write_text_to_the_response(HttpResponse* response, int status, String text)
{
	write_the_buffer_body_to_the_response(response, status, text);
	write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, RESPONSE_CONTENT_TYPE_TEXT_TEXT);
}

fn void write_the_typed_json_body_to_the_response(
	HttpResponse* response,
	int status,
	String json_body,
	String content_type
) @private
{
	write_the_buffer_body_to_the_response(response, status, json_body);
	write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, content_type);
}

fn void write_json_to_the_response(HttpResponse* response, int status, String json_body)
{
	write_the_typed_json_body_to_the_response(response, status, json_body, RESPONSE_CONTENT_TYPE_JSON_TEXT);
	write_the_header_to_the_response(response, RESPONSE_HEADER_VARY, RESPONSE_VARY_ACCEPT_ENCODING);
}

macro void @write_the_ok_json(HttpResponse* response, #value)
{
	write_the_plain_json_to_the_response(response, HTTP_STATUS_OK, json_c3::to_json{$Typefrom($Typeof(#value))}(&#value));
}

fn String to_json(JsonOut* value)<JsonOut>
{
	return json_c3::to_json{JsonOut}(value);
}

fn JsonIn? from_json(String json_text)<JsonIn>
{
	return json_c3::from_json{JsonIn}(json_text);
}

fn String? without_json_keys(String json_text, String[] removed_key_texts)
{
	return json_c3::without_keys_in_json(json_text, removed_key_texts);
}

fn void write_the_plain_json_to_the_response(HttpResponse* response, int status, String json_body)
{
	write_the_typed_json_body_to_the_response(response, status, json_body, RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT);
}



enum ErrorKind : int (int status_code)
{
	INVALID             { 400 },
	UNAUTHORIZED        { 401 },
	FORBIDDEN           { 403 },
	NOT_FOUND           { 404 },
	CONFLICT            { 409 },
	INTERNAL            { 500 },
	SERVICE_UNAVAILABLE { 503 },
}

struct ErrorBody
{
	String error;
}

struct ErrorModel
{
	ErrorKind kind;
	String message;
	Maybe{String} detail;
}

const String RESPONSE_MESSAGE_INTERNAL_ERROR_TEXT = "An error occurred.";

fn ErrorModel build_the_error_value(ErrorKind kind, String message, Maybe{String} detail) @private
{
	return { kind, message, detail };
}

fn ErrorModel build_the_copied_error(ErrorKind kind, String reason) @private
{
	return build_the_error_value(kind, reason, maybe::EMPTY{String});
}

fn String render_the_error_body(String message)
{
	ErrorBody error_body = { .error = message };
	return json_c3::to_json{ErrorBody}(&error_body);
}

fn void write_error_to_the_response(HttpResponse* response, ErrorModel* error)
{
	if (response == null || error == null)
	{
		return;
	}
	response.status = error.kind.status_code;
	clear_the_body_of_the_response(response);
	if (error.kind == ErrorKind.UNAUTHORIZED)
	{
		return;
	}
	if (response.error_renderer != null)
	{
		response.body_buffer.append(response.error_renderer(error.message));
		write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT);
		return;
	}
	response.body_buffer.append(render_the_error_body(error.message));
	write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT);
}


fn void write_the_invalid_error_to_the_response(HttpResponse* response, String message)
{
	if (response == null)
	{
		return;
	}
	ErrorModel invalid_error = build_the_copied_error(ErrorKind.INVALID, message);
	write_error_to_the_response(response, &invalid_error);
}

fn void write_the_conflict_error_to_the_response(HttpResponse* response, String message)
{
	if (response == null)
	{
		return;
	}
	ErrorModel conflict_error = build_the_copied_error(ErrorKind.CONFLICT, message);
	write_error_to_the_response(response, &conflict_error);
}

fn void write_the_forbidden_error_to_the_response(HttpResponse* response, String reason)
{
	if (response == null)
	{
		return;
	}
	ErrorModel forbidden_error = build_the_copied_error(ErrorKind.FORBIDDEN, reason);
	write_error_to_the_response(response, &forbidden_error);
}

fn void write_the_not_found_error_to_the_response(HttpResponse* response, String missing_name)
{
	if (response == null)
	{
		return;
	}
	ErrorModel not_found_error = build_the_error_value(
		ErrorKind.NOT_FOUND,
		string::tformat("%s not found.", missing_name),
		maybe::EMPTY{String}
	);
	write_error_to_the_response(response, &not_found_error);
}

fn void write_the_internal_error_to_the_response(HttpResponse* response, String reason)
{
	if (response == null)
	{
		return;
	}
	io::eprintn(reason);
	ErrorModel internal_error = build_the_error_value(ErrorKind.INTERNAL, RESPONSE_MESSAGE_INTERNAL_ERROR_TEXT, maybe::value{String}(reason));
	write_error_to_the_response(response, &internal_error);
}

fn void write_the_service_unavailable_error_to_the_response(HttpResponse* response, String reason)
{
	if (response == null)
	{
		return;
	}
	ErrorModel unavailable_error = build_the_copied_error(ErrorKind.SERVICE_UNAVAILABLE, reason);
	write_error_to_the_response(response, &unavailable_error);
}

fn void write_the_unauthorized_error_to_the_response(HttpResponse* response)
{
	if (response == null)
	{
		return;
	}
	ErrorModel unauthorized_error = build_the_error_value(ErrorKind.UNAUTHORIZED, "", maybe::EMPTY{String});
	write_error_to_the_response(response, &unauthorized_error);
}


fn bool read_the_quality_value(String quality, double* out_quality_value) @private
{
	if (quality.len == 0 || quality.len > 5)
	{
		return false;
	}
	char first = quality[0];
	if (first != '0' && first != '1')
	{
		return false;
	}
	if (quality.len > 1)
	{
		if (quality[1] != '.')
		{
			return false;
		}
		foreach (ch : quality[2..])
		{
			if (first == '1')
			{
				if (ch != '0')
				{
					return false;
				}
			}
			else if (!ch.is_digit())
			{
				return false;
			}
		}
	}
	if (quality == "0.")
	{
		*out_quality_value = 0.0;
		return true;
	}
	if (try parsed = quality.to_double())
	{
		*out_quality_value = parsed;
		return true;
	}
	return false;
}

fn bool check_if_the_accepted_encoding_wants_brotli(String accepted_encoding) @private
{
	return check_if_the_accepted_encoding_wants_the_coding(accepted_encoding, RESPONSE_ENCODING_BROTLI_TEXT);
}

fn bool check_if_the_accepted_encoding_wants_the_coding(String accepted_encoding, String wanted_coding) @private
{
	if (accepted_encoding.len == 0)
	{
		return false;
	}
	bool has_wanted_quality       = false;
	double wanted_quality_value   = 0.0;
	bool has_wildcard_quality     = false;
	double wildcard_quality_value = 0.0;
	foreach (String coding : accepted_encoding.split(tmem, ","))
	{
		String trimmed_coding = coding.trim_charset(RESPONSE_OWS_SET);
		if (trimmed_coding.len == 0)
		{
			continue;
		}
		String[] parameters   = trimmed_coding.split(tmem, ";");
		String coding_name     = parameters[0].trim_charset(RESPONSE_OWS_SET);
		bool is_wanted_coding   = coding_name.compare_to_ignore_case(wanted_coding) == 0;
		bool is_wildcard_coding = coding_name == "*";
		bool has_quality       = false;
		double quality_value   = 1.0;
		foreach (int parameter_index, String parameter : parameters)
		{
			if (parameter_index == 0 || has_quality)
			{
				continue;
			}
			String trimmed_parameter = parameter.trim_charset(RESPONSE_OWS_SET);
			sz equals_index;
			if (try idx = trimmed_parameter.index_of_char('='))
			{
				equals_index = idx;
			}
			else
			{
				continue;
			}
			String quality_key = trimmed_parameter[:equals_index].trim_charset(RESPONSE_OWS_SET);
			if (quality_key.compare_to_ignore_case("q") != 0)
			{
				continue;
			}
			String quality_parameter   = trimmed_parameter[equals_index + 1..].trim_charset(RESPONSE_OWS_SET);
			double parsed_quality_value = 0.0;
			if (read_the_quality_value(quality_parameter, &parsed_quality_value))
			{
				quality_value = parsed_quality_value;
				has_quality = true;
			}
			else
			{
				quality_value = 0.0;
				has_quality = true;
			}
		}
		if (is_wanted_coding)
		{
			has_wanted_quality = true;
			wanted_quality_value = max(quality_value, wanted_quality_value);
		}
		else if (is_wildcard_coding)
		{
			has_wildcard_quality = true;
			wildcard_quality_value = max(quality_value, wildcard_quality_value);
		}
	}
	if (has_wanted_quality)
	{
		return wanted_quality_value > 0.0;
	}
	return has_wildcard_quality && wildcard_quality_value > 0.0;
}

fn bool check_if_the_brotli_copy_answers_the_caller(CachedBody* cached_body, String accepted_encoding) @private
{
	return cached_body != null && cached_body.brotli.len > 0 && check_if_the_accepted_encoding_wants_brotli(accepted_encoding);
}

fn String get_the_accepted_encoding(Request* request)
{
	if (request == null)
	{
		return "";
	}
	return get_the_header(request, RESPONSE_HEADER_ACCEPT_ENCODING);
}

fn bool check_if_the_request_accepts_brotli(Request* request)
{
	if (request == null)
	{
		return false;
	}
	return check_if_the_accepted_encoding_wants_brotli(get_the_accepted_encoding(request));
}

fn String? get_the_body_for_the_encoding(CachedBody* cached_body, String accepted_encoding)
{
	if (cached_body == null || cached_body.raw.len == 0)
	{
		return RESPONSE_BODY_ABSENT~;
	}
	String chosen_body = cached_body.raw;
	if (check_if_the_brotli_copy_answers_the_caller(cached_body, accepted_encoding))
	{
		chosen_body = cached_body.brotli;
	}
	if (chosen_body.len == 0)
	{
		return RESPONSE_BODY_ABSENT~;
	}
	return chosen_body.tcopy();
}

fn void write_the_negotiated_body_to_the_response(Request* request, HttpResponse* response)
{
	if (request == null || response == null)
	{
		return;
	}
	CachedBody* cached_body = response.cached_body;
	if (cached_body == null)
	{
		return;
	}
	String accepted_encoding = get_the_accepted_encoding(request);
	if (check_if_the_brotli_copy_answers_the_caller(cached_body, accepted_encoding))
	{
		response.borrowed_body_bytes.set(cached_body.brotli);
		write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_ENCODING, RESPONSE_ENCODING_BROTLI_TEXT);
		return;
	}
	if (cached_body.raw.len > 0)
	{
		response.borrowed_body_bytes.set(cached_body.raw);
	}
}


fn int find_the_response_header_index(HttpResponse* response, String header_name) @private
{
	foreach (int header_index, &header_pair : response.header_pairs.array_view())
	{
		if (header_pair.name.compare_to_ignore_case(header_name) == 0
			&& check_if_the_header_is_writable(header_pair.name, header_pair.header_value))
		{
			return header_index;
		}
	}
	return -1;
}

fn void stamp_the_security_headers_onto_the_head(DString* head_buffer, HttpResponse* response, bool is_development) @private
{
	if (!is_development && find_the_response_header_index(response, RESPONSE_HEADER_STRICT_TRANSPORT_SECURITY) < 0)
	{
		head_buffer.append(RESPONSE_LINE_STRICT_TRANSPORT_SECURITY);
	}
	foreach (header : SecurityHeader::values)
	{
		if (find_the_response_header_index(response, header.name()) >= 0)
		{
			continue;
		}
		head_buffer.append(header.line());
	}
}

fn String get_the_prebuilt_status_line(int status) @private
{
	foreach (entry : PrebuiltStatusLine::values)
	{
		if (entry.status_code() == status)
		{
			return entry.status_line();
		}
	}
	return "";
}

fn int get_the_sendable_status(int status) @private
{
	if (status < 100 || status > 599)
	{
		return 500;
	}
	return status;
}

fn void build_the_response_head_into_the_buffer(
	DString* head_buffer,
	HttpResponse* response,
	sz body_byte_count,
	bool is_development
) @private
{
	if (response == null || head_buffer == null)
	{
		return;
	}
	int status = get_the_sendable_status(response.status);
	String prebuilt_status_line = get_the_prebuilt_status_line(status);
	if (prebuilt_status_line.len > 0)
	{
		head_buffer.append(prebuilt_status_line);
	}
	else
	{
		head_buffer.append(RESPONSE_STATUS_LINE_UNKNOWN_PREFIX_TEXT);
		head_buffer.appendf("%d", status);
		head_buffer.append(RESPONSE_STATUS_LINE_UNKNOWN_SUFFIX_TEXT);
	}
	foreach (&header_pair : response.header_pairs.array_view())
	{
		if (!check_if_the_header_is_writable(header_pair.name, header_pair.header_value))
		{
			io::eprintn("a response header carried a control byte or an invalid name — the header is skipped");
			continue;
		}
		if (check_if_the_header_is_framing(header_pair.name))
		{
			continue;
		}
		head_buffer.append(header_pair.name);
		head_buffer.append(": ");
		head_buffer.append(header_pair.header_value);
		head_buffer.append("\r\n");
	}
	stamp_the_security_headers_onto_the_head(head_buffer, response, is_development);
	head_buffer.append(RESPONSE_HEADER_CONTENT_LENGTH_PREFIX_TEXT);
	head_buffer.appendf("%d", body_byte_count);
	head_buffer.append(RESPONSE_HEADER_LINE_END_TEXT);
}

fn String build_the_response_head(HttpResponse* response, sz body_byte_count, bool is_development)
{
	DString head_buffer = dstring::temp();
	build_the_response_head_into_the_buffer(&head_buffer, response, body_byte_count, is_development);
	return head_buffer.str_view();
}

fn bool send_the_head_and_body_to_the_socket(TcpSocket* socket, char[] head_bytes, char[] body_bytes) @private
{
	return send_the_head_and_body_to_the_socket_before(
		socket,
		head_bytes,
		body_bytes,
		clock::now() + RESPONSE_SEND_TOTAL_DEADLINE
	);
}

fn bool send_the_head_and_body_to_the_socket_before(
	TcpSocket* socket,
	char[] head_bytes,
	char[] body_bytes,
	Clock send_deadline
) @private
{
	sz sent_head_byte_count = 0;
	sz sent_body_byte_count = 0;
	while (sent_head_byte_count < head_bytes.len || sent_body_byte_count < body_bytes.len)
	{
		if (clock::now() >= send_deadline)
		{
			return false;
		}
		iptr sent_byte_count_now;
		if (sent_head_byte_count < head_bytes.len && sent_body_byte_count == 0 && body_bytes.len > 0)
		{
			$if env::WIN32:
				sent_byte_count_now = (iptr)libc::send(
					socket.sock,
					head_bytes.ptr + sent_head_byte_count,
					(usz)(head_bytes.len - sent_head_byte_count),
					RESPONSE_SEND_FLAGS
				);
			$else
				SendBlock[2] blocks;
				blocks[0].block_base = head_bytes.ptr + sent_head_byte_count;
				blocks[0].block_byte_count = head_bytes.len - sent_head_byte_count;
				blocks[1].block_base = body_bytes.ptr + sent_body_byte_count;
				blocks[1].block_byte_count = body_bytes.len - sent_body_byte_count;
				sent_byte_count_now = (iptr)writev((CInt)socket.sock, (SendBlock*)&blocks, 2);
			$endif
		}
		else if (sent_head_byte_count < head_bytes.len)
		{
			sent_byte_count_now = (iptr)libc::send(
				socket.sock,
				head_bytes.ptr + sent_head_byte_count,
				(usz)(head_bytes.len - sent_head_byte_count),
				RESPONSE_SEND_FLAGS
			);
		}
		else
		{
			sent_byte_count_now = (iptr)libc::send(
				socket.sock,
				body_bytes.ptr + sent_body_byte_count,
				(usz)(body_bytes.len - sent_body_byte_count),
				RESPONSE_SEND_FLAGS
			);
		}
		if (sent_byte_count_now > 0)
		{
			sz sent_total_byte_count = (sz)sent_byte_count_now;
			if (sent_head_byte_count < head_bytes.len)
			{
				sz head_chunk_byte_count = min(head_bytes.len - sent_head_byte_count, sent_total_byte_count);
				sent_head_byte_count = sent_head_byte_count + head_chunk_byte_count;
				sent_total_byte_count = sent_total_byte_count - head_chunk_byte_count;
			}
			sent_body_byte_count = sent_body_byte_count + sent_total_byte_count;
			continue;
		}
		if (sent_byte_count_now < 0 && libc::errno() == EINTR)
		{
			continue;
		}
		return false;
	}
	return true;
}

fn bool send_the_response_to_the_client_with_head_buffer(
	HttpResponse* response,
	TcpSocket* socket,
	bool is_development,
	DString* head_buffer
)
{
	if (response == null || head_buffer == null)
	{
		return false;
	}
	if (socket == null)
	{
		release_the_cached_body_of_the_response(response);
		return false;
	}
	if (response.has_unwritable_header)
	{
		head_buffer.clear();
		head_buffer.append(RESPONSE_REFUSAL_HEAD_TEXT);
		bool refusal_was_sent = send_the_head_and_body_to_the_socket(socket, head_buffer.str_view(), (char[])"");
		release_the_cached_body_of_the_response(response);
		return refusal_was_sent;
	}

	char[] body_bytes = response.body_buffer.str_view();
	sz body_byte_count = body_bytes.len;
	if (try borrowed = response.borrowed_body_bytes.get() && body_byte_count > 0)
	{
		body_bytes = borrowed;
		body_byte_count = body_bytes.len;
	}

	head_buffer.clear();
	build_the_response_head_into_the_buffer(head_buffer, response, body_byte_count, is_development);

	bool was_sent = send_the_head_and_body_to_the_socket(socket, head_buffer.str_view(), body_bytes);
	release_the_cached_body_of_the_response(response);
	return was_sent;
}

fn bool send_the_response_to_the_client(HttpResponse* response, TcpSocket* socket, bool is_development)
{
	if (response == null || socket == null)
	{
		return false;
	}
	DString one_shot_head_buffer = dstring::temp();
	return send_the_response_to_the_client_with_head_buffer(response, socket, is_development, &one_shot_head_buffer);
}

fn void respond_with_the_rendered_body(HttpResponse* response, char[] raw_bytes, CachedBody* cached_body)
{
	if (response == null || raw_bytes.len == 0)
	{
		return;
	}
	response.status = HTTP_STATUS_OK;
	response.body_buffer.clear();
	response.borrowed_body_bytes.reset();
	if (cached_body == null)
	{
		response.body_buffer.append_bytes(raw_bytes);
	}
	else
	{
		response.body_buffer.append_bytes(raw_bytes[:1]);
	}
	write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, RESPONSE_CONTENT_TYPE_JSON_TEXT);
	write_the_header_to_the_response(response, RESPONSE_HEADER_VARY, RESPONSE_VARY_ACCEPT_ENCODING);
	response.cached_body = cached_body;
}

excuse { RESPONSE_BODY_ABSENT, }