module foundation::http;


import std::io;
import std::collections::list;
import std::core::ascii;
import std::core::dstring;
import std::core::mem;
import std::core::string;
import std::net::tcp;
import libc;
import moka;
import json_c3;


const String HTTP_REQUEST_NUMBER_HEADER = "x-request-id";

const String RESPONSE_KEY_ERROR_MESSAGE       = "error_message";
const String RESPONSE_KEY_RESULT              = "result";
const String RESPONSE_KEY_HAS_MORE            = "has_more";
const String RESPONSE_KEY_COUNT_TOTAL         = "count_total";
const String RESPONSE_KEY_SAVE_CHANGES_RESULT = "save_changes_result";
const String RESPONSE_KEY_TYPE                = "type";
const String RESPONSE_KEY_PERSONAL_DOCUMENT   = "personal_document";
const String RESPONSE_KEY_MOBILE_PHONE        = "mobile_phone";
const String RESPONSE_KEY_LANDLINE_PHONE      = "landline_phone";
const String RESPONSE_KEY_OCCUPATION_ID       = "occupation_id";
const String RESPONSE_KEY_QUALITY_SCORE       = "quality_score";
const String RESPONSE_KEY_QUALITY_GRADE       = "quality_grade";
const String RESPONSE_KEY_SENDER_FIRST_NAME   = "sender_first_name";
const String RESPONSE_KEY_RECEIVER_FIRST_NAME = "receiver_first_name";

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

const String RESPONSE_KEY_ADVERTISER_ID       = "advertiser_id";
const String RESPONSE_KEY_HOUSE_NUMBER        = "house_number";
const String RESPONSE_KEY_NEIGHBORHOOD        = "neighborhood";
const String RESPONSE_KEY_LISTING_TYPE        = "listing_type";
const String RESPONSE_KEY_LISTING_TITLE       = "listing_title";
const String RESPONSE_KEY_PERIOD_PRICE        = "period_price";
const String RESPONSE_KEY_PERIOD_DESCRIPTION  = "period_description";
const String RESPONSE_KEY_HOURLY_PRICE        = "hourly_price";
const String RESPONSE_KEY_DAILY_PRICE         = "daily_price";
const String RESPONSE_KEY_WEEKLY_PRICE        = "weekly_price";
const String RESPONSE_KEY_MONTHLY_PRICE       = "monthly_price";
const String RESPONSE_KEY_YEARLY_PRICE        = "yearly_price";
const String RESPONSE_KEY_PRICES_JSONB        = "prices_jsonb";
const String RESPONSE_KEY_AVAILABILITY_JSONB  = "availability_jsonb";
const String RESPONSE_KEY_PARENT_LISTING_ID   = "parent_listing_id";
const String RESPONSE_KEY_DEACTIVATION_REASON = "deactivation_reason";
const String RESPONSE_KEY_PHOTO_REVISIT       = "photo_revisit";
const String RESPONSE_KEY_CONTACT_PHONE       = "contact_phone";
const String RESPONSE_KEY_CHECK_IN_DATE       = "check_in_date";
const String RESPONSE_KEY_CHECK_OUT_DATE      = "check_out_date";
const String RESPONSE_KEY_BOOKING_REQUEST     = "booking_request";
const String RESPONSE_KEY_MODEL_VERSION       = "model_version";
const String RESPONSE_KEY_PHOTO_QUALITY       = "photo_quality";
const String RESPONSE_KEY_RECEIVER_CLIENT_ID  = "receiver_client_id";
const String RESPONSE_KEY_PROVIDER_HIDDEN     = "provider_hidden";
const String RESPONSE_KEY_OWNER_MANAGED       = "owner_managed";
const String RESPONSE_KEY_LLM_DESCRIPTION     = "llm_description";
const String RESPONSE_KEY_DUPLICATE_OF        = "duplicate_of";
const String RESPONSE_KEY_SOURCE_RATING       = "source_rating";
const String RESPONSE_KEY_SOURCE_RATING_COUNT = "source_rating_count";
const String RESPONSE_KEY_PRICE_STATUS        = "price_status";
const String RESPONSE_KEY_BOOKINGS_TOTAL      = "bookings_total";

const int HTTP_STATUS_PAYLOAD_TOO_LARGE = 413;


struct SendBlock
{
	void* block_base;
	sz block_byte_count;
}

extern fn CInt writev(CInt socket_descriptor, SendBlock* blocks, CInt block_count) @cname("writev");

const CInt RESPONSE_SEND_FLAGS = env::LINUX ??? 0x4000 : 0;


const int RESPONSE_MAXIMUM_HEADER_COUNT = 64;

const long RESPONSE_SEND_TOTAL_DEADLINE_MILLISECONDS = 60 * 1000;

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

struct HttpResponse
{
	int status;
	List{HeaderPair} header_pairs;
	DString body_buffer;
	char[]* borrowed_body_bytes;
	char[] borrowed_bytes_storage;
	CachedBody* cached_body;
	CachedBodyReleaseFn release_the_cached_body;
	bool has_unwritable_header;
}

fn HttpResponse* create_the_response()
{
	HttpResponse* response = mem::tnew(HttpResponse);
	response.status = 0;
	response.header_pairs.init(tmem);
	response.body_buffer = dstring::new(tmem);
	response.borrowed_body_bytes = null;
	response.borrowed_bytes_storage = (char[])"";
	response.cached_body = null;
	response.release_the_cached_body = null;
	response.has_unwritable_header = false;
	return response;
}

fn void write_the_borrowed_json_to_the_response(HttpResponse* response, int status, String json_body, String content_type)
{
	response.status = status;
	response.borrowed_bytes_storage = json_body;
	response.borrowed_body_bytes = &response.borrowed_bytes_storage;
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
	response.borrowed_body_bytes = null;
	response.cached_body = null;
	response.release_the_cached_body = null;
}

fn char[] read_the_body_bytes_of_the_response(HttpResponse* response)
{
	if (response == null)
	{
		return (char[])"";
	}
	char[] body_bytes = response.body_buffer.str_view();
	if (response.borrowed_body_bytes != null && body_bytes.len > 0)
	{
		body_bytes = *response.borrowed_body_bytes;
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
	response.borrowed_body_bytes = null;
}


fn bool check_if_the_header_text_is_writable(String text) @private
{
	return !text.contains("\r") && !text.contains("\n");
}

fn void latch_the_unwritable_header_refusal(HttpResponse* response) @private
{
	if (!response.has_unwritable_header)
	{
		io::eprintn("a response header carried CR, LF, or NUL — the response is refused");
		response.has_unwritable_header = true;
	}
}

fn void write_the_header_to_the_response(HttpResponse* response, String name, String value)
{
	if (response == null)
	{
		return;
	}
	if (!check_if_the_header_text_is_writable(name) || !check_if_the_header_text_is_writable(value))
	{
		latch_the_unwritable_header_refusal(response);
		return;
	}
	if (response.header_pairs.len() >= RESPONSE_MAXIMUM_HEADER_COUNT)
	{
		return;
	}
	response.header_pairs.push({ .name = name.copy(tmem), .header_value = value.copy(tmem) });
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
	response.borrowed_body_bytes = null;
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

fn void write_the_ok_envelope(HttpResponse* response, String result_json)
{
	response.status = HTTP_STATUS_OK;
	response.borrowed_body_bytes = null;
	response.body_buffer.clear();
	response.body_buffer.append("{\"error_message\":null,\"result\":");
	if (result_json.len > 0)
	{
		response.body_buffer.append(result_json);
	}
	else
	{
		response.body_buffer.append("null");
	}
	response.body_buffer.appendf(",\"has_more\":false,\"count_total\":0,\"save_changes_result\":1,\"type\":\"\"}");
	write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_TYPE, RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT);
}

macro void @write_the_ok_json(HttpResponse* response, #value)
{
	write_the_ok_envelope(response, json_c3::to_json{$Typefrom($Typeof(#value))}(&#value));
}

fn String to_json(Value* value)<Value>
{
	return json_c3::to_json{Value}(value);
}

fn Value? from_json(String json_text)<Value>
{
	return json_c3::from_json{Value}(json_text);
}

fn String? without_json_keys(String json_text, String[] removed_key_texts)
{
	return json_c3::without_keys_in_json(json_text, removed_key_texts);
}

fn void write_the_plain_json_to_the_response(HttpResponse* response, int status, String json_body)
{
	write_the_typed_json_body_to_the_response(response, status, json_body, RESPONSE_CONTENT_TYPE_PLAIN_JSON_TEXT);
}

fn String create_the_ok_envelope(String result_json)
{
	return create_the_envelope_with_markers(result_json, false, 0, 1) ?? "";
}


enum ErrorKind : int
{
	INVALID,
	UNAUTHORIZED,
	FORBIDDEN,
	NOT_FOUND,
	CONFLICT,
	INTERNAL,
	SERVICE_UNAVAILABLE,
}

struct ErrorModel
{
	ErrorKind kind;
	String message;
	String* detail;
}

const String RESPONSE_MESSAGE_INTERNAL_ERROR_TEXT = "An error occurred.";

fn int get_the_status_number_of_the_error(ErrorModel* error) @private
{
	if (error == null)
	{
		return 500;
	}
	switch (error.kind)
	{
		case ErrorKind.INVALID: return 400;
		case ErrorKind.UNAUTHORIZED: return 401;
		case ErrorKind.FORBIDDEN: return 403;
		case ErrorKind.NOT_FOUND: return 404;
		case ErrorKind.CONFLICT: return 409;
		case ErrorKind.INTERNAL: return 500;
		default: return 503;
	}
}

fn ErrorModel build_the_error_value(ErrorKind kind, String message, String* detail) @private
{
	ErrorModel error = { kind, message, detail };
	return error;
}

fn ErrorModel build_the_copied_error(ErrorKind kind, String reason) @private
{
	return build_the_error_value(kind, reason, null);
}

fn void write_error_to_the_response(HttpResponse* response, ErrorModel* error)
{
	if (response == null || error == null)
	{
		return;
	}
	response.status = get_the_status_number_of_the_error(error);
	clear_the_body_of_the_response(response);
	if (response.status == 401)
	{
		return;
	}
	response.body_buffer.append(render_the_error_envelope(error.message));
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
		null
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
	String* detail_slot = @tclone(reason);
	ErrorModel internal_error = build_the_error_value(ErrorKind.INTERNAL, RESPONSE_MESSAGE_INTERNAL_ERROR_TEXT, detail_slot);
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
	ErrorModel unauthorized_error = build_the_error_value(ErrorKind.UNAUTHORIZED, "", null);
	write_error_to_the_response(response, &unauthorized_error);
}


fn bool read_the_quality_value(String quality, double* out_quality_value) @private
{
	if (quality.len == 0)
	{
		return false;
	}
	sz byte_index        = 0;
	double quality_value = 0.0;
	bool saw_digit       = false;
	while (byte_index < quality.len && ascii::is_digit(quality[byte_index]))
	{
		quality_value = quality_value * 10.0 + (double)(quality[byte_index] - '0');
		saw_digit = true;
		byte_index = byte_index + 1;
	}
	if (byte_index < quality.len && quality[byte_index] == '.')
	{
		byte_index = byte_index + 1;
		double fraction_scale = 0.1;
		while (byte_index < quality.len && ascii::is_digit(quality[byte_index]))
		{
			quality_value = quality_value + (double)(quality[byte_index] - '0') * fraction_scale;
			fraction_scale = fraction_scale / 10.0;
			saw_digit = true;
			byte_index = byte_index + 1;
		}
	}
	if (!saw_digit || byte_index != quality.len)
	{
		return false;
	}
	*out_quality_value = quality_value;
	return true;
}

fn bool check_if_the_accepted_encoding_wants_brotli(String accepted_encoding) @private
{
	if (accepted_encoding.len == 0)
	{
		return false;
	}
	bool has_brotli_quality       = false;
	double brotli_quality_value   = 0.0;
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
		bool is_brotli_coding   = coding_name.compare_to_ignore_case(RESPONSE_ENCODING_BROTLI_TEXT) == 0;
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
			if (quality_key.len != 1 || (quality_key[0] != 'q' && quality_key[0] != 'Q'))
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
		}
		if (is_brotli_coding)
		{
			has_brotli_quality = true;
			if (quality_value > brotli_quality_value)
			{
				brotli_quality_value = quality_value;
			}
		}
		else if (is_wildcard_coding)
		{
			has_wildcard_quality = true;
			if (quality_value > wildcard_quality_value)
			{
				wildcard_quality_value = quality_value;
			}
		}
	}
	if (has_brotli_quality)
	{
		return brotli_quality_value > 0.0;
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
	bool wants_brotli  = check_if_the_brotli_copy_answers_the_caller(cached_body, accepted_encoding);
	String chosen_body = wants_brotli ? cached_body.brotli : cached_body.raw;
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
		response.borrowed_body_bytes = &cached_body.brotli;
		write_the_header_to_the_response(response, RESPONSE_HEADER_CONTENT_ENCODING, RESPONSE_ENCODING_BROTLI_TEXT);
		return;
	}
	if (cached_body.raw.len > 0)
	{
		response.borrowed_body_bytes = &cached_body.raw;
	}
}


fn int find_the_response_header_index(HttpResponse* response, String header_name) @private
{
	foreach (int header_index, &header_pair : response.header_pairs.array_view())
	{
		if (header_pair.name.compare_to_ignore_case(header_name) == 0)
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
	String prebuilt_status_line = get_the_prebuilt_status_line(response.status);
	if (prebuilt_status_line.len > 0)
	{
		head_buffer.append(prebuilt_status_line);
	}
	else
	{
		head_buffer.append(RESPONSE_STATUS_LINE_UNKNOWN_PREFIX_TEXT);
		head_buffer.appendf("%d", response.status);
		head_buffer.append(RESPONSE_STATUS_LINE_UNKNOWN_SUFFIX_TEXT);
	}
	foreach (&header_pair : response.header_pairs.array_view())
	{
		if (!check_if_the_header_text_is_writable(header_pair.name) || !check_if_the_header_text_is_writable(header_pair.header_value))
		{
			io::eprintn("a response header carried CR, LF, or NUL — the header is skipped");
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
		get_the_monotonic_milliseconds() + RESPONSE_SEND_TOTAL_DEADLINE_MILLISECONDS
	);
}

fn bool send_the_head_and_body_to_the_socket_before(
	TcpSocket* socket,
	char[] head_bytes,
	char[] body_bytes,
	long send_deadline_milliseconds
) @private
{
	sz sent_head_byte_count = 0;
	sz sent_body_byte_count = 0;
	while (sent_head_byte_count < head_bytes.len || sent_body_byte_count < body_bytes.len)
	{
		if (get_the_monotonic_milliseconds() >= send_deadline_milliseconds)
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
				sz head_chunk_byte_count = head_bytes.len - sent_head_byte_count;
				if (sent_total_byte_count < head_chunk_byte_count)
				{
					head_chunk_byte_count = sent_total_byte_count;
				}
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
	if (response.borrowed_body_bytes != null && body_byte_count > 0)
	{
		body_bytes = *response.borrowed_body_bytes;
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
	response.borrowed_body_bytes = null;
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