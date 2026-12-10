module foundation::http;


import std::atomic;
import std::core::ascii;
import std::core::dstring;
import std::core::string;
import std::crypto::entropy;
import std::encoding::hex;


const String MIDDLEWARE_ALLOW_METHODS_TEXT = "GET,POST,PUT,PATCH,DELETE,OPTIONS,QUERY";
const String MIDDLEWARE_ALLOW_HEADERS_TEXT = "content-type,authorization,accept,x-session-token";
const String MIDDLEWARE_EXPOSE_HEADERS_TEXT = "retry-after,x-request-id,x-session-token";

const String MIDDLEWARE_ACCESS_CONTROL_MAX_AGE_TEXT = "86400";


alias CorsHeaderWriteFn = fn void(HttpResponse* response, String name, String value);
alias CorsStatusWriteFn = fn void(HttpResponse* response, int status);
alias CorsStatusReadFn = fn bool(HttpResponse* response);
alias CorsBodyClearFn = fn void(HttpResponse* response);

struct CorsResponseSeam
{
    CorsHeaderWriteFn write_the_header;
    CorsStatusWriteFn write_the_status;
    CorsStatusReadFn carries_a_status;
    CorsBodyClearFn clear_the_body;
}

alias AccessLogSinkFn = fn void(String line);


const sz MIDDLEWARE_REQUEST_NUMBER_BYTE_COUNT = 16;
const sz MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT = 8;

char[MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT] the_request_identity_boot_prefix_bytes;
Atomic{bool} the_request_identity_boot_prefix_was_fetched = { .data = false };
Atomic{ulong} the_request_identity_sequence = { .data = 0 };

fn bool check_if_the_request_is_a_preflight(Request* request)
{
    if (request == null)
    {
        return false;
    }
    if (request.method != "OPTIONS")
    {
        return false;
    }
    return get_the_header(request, "access-control-request-method").len > 0;
}

fn String create_the_request_id()
{
    bool boot_prefix_witness = false;
    if (the_request_identity_boot_prefix_was_fetched.compare_exchange(&boot_prefix_witness, true))
    {
        char[MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT] seed_bytes;
        if (try entropy::fill(&seed_bytes))
        {
            for (int byte_index = 0; byte_index <= MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT - 1; byte_index = byte_index + 1)
            {
                the_request_identity_boot_prefix_bytes[byte_index] = (char)seed_bytes[byte_index];
            }
        }
        else
        {
            the_request_identity_boot_prefix_was_fetched.store(false);
        }
    }
    ulong request_sequence = the_request_identity_sequence.add(1) + 1;

    char[MIDDLEWARE_REQUEST_NUMBER_BYTE_COUNT] identity_bytes;
    for (int byte_index = 0; byte_index <= MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT - 1; byte_index = byte_index + 1)
    {
        identity_bytes[byte_index] = (char)the_request_identity_boot_prefix_bytes[byte_index];
    }
    for (int byte_index = 0; byte_index <= 7; byte_index = byte_index + 1)
    {
        identity_bytes[MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT + byte_index] = (char)((request_sequence >> (56 - byte_index * 8)) & 0xff);
    }
    return hex::tencode(identity_bytes[..]);
}


fn String write_the_log_safe(String text, sz maximum_byte_count) @private
{
    String bounded = text.len > maximum_byte_count ? text[:maximum_byte_count] : text;
    DString safe_builder = dstring::temp();
    foreach (text_byte : bounded)
    {
        char current_byte = (char)text_byte;
        safe_builder.appendf("%c", current_byte.is_cntrl() ? '_' : text_byte);
    }
    return safe_builder.str_view();
}

fn String compose_the_access_log_line(String request_identity, Request* request, int status, long duration_milliseconds) @private
{
    String identity = request_identity.len > 0 ? request_identity : "-";
    String method_safe = write_the_log_safe(request != null ? request.method : "-", 63);
    String path_safe = write_the_log_safe(request != null ? request.target_path : "-", 511);
    return string::tformat("access request_id=%s method=%s path=%s status=%d duration_ms=%d", identity, method_safe, path_safe, status, duration_milliseconds);
}

fn void write_the_access_log_line(String request_identity, Request* request, int status, long duration_milliseconds, AccessLogSinkFn write_the_information_line)
{
    if (write_the_information_line == null)
    {
        return;
    }
    write_the_information_line(compose_the_access_log_line(request_identity, request, status, duration_milliseconds));
}


fn bool check_if_the_text_is_one_of_thes(String text, String[] texts) @private
{
    return array::contains(texts, text);
}

fn bool check_if_the_origin_is_allowed(String origin, String[] allowed_origins)
{
    return check_if_the_text_is_one_of_thes(origin, allowed_origins);
}

fn void write_the_cors_headers_to_the_response(Request* request, HttpResponse* response, String[] allowed_origins, CorsResponseSeam seam)
{
    if (request == null || response == null)
    {
        return;
    }
    if (seam.write_the_header == null || seam.write_the_status == null || seam.carries_a_status == null || seam.clear_the_body == null)
    {
        return;
    }
    String origin = get_the_header(request, "origin");
    bool preflight = check_if_the_request_is_a_preflight(request);
    bool allowed = origin.len > 0 && check_if_the_origin_is_allowed(origin, allowed_origins);
    if (!preflight)
    {
        seam.write_the_header(response, "access-control-allow-credentials", "true");
        seam.write_the_header(response, "access-control-expose-headers", MIDDLEWARE_EXPOSE_HEADERS_TEXT);
        if (allowed)
        {
            seam.write_the_header(response, "access-control-allow-origin", origin);
        }
        return;
    }
    if (!allowed)
    {
        seam.clear_the_body(response);
        if (!seam.carries_a_status(response))
        {
            seam.write_the_status(response, 403);
        }
        seam.write_the_header(response, "vary", "Origin");
        return;
    }
    if (!seam.carries_a_status(response))
    {
        seam.write_the_status(response, 200);
    }
    seam.write_the_header(response, "access-control-allow-credentials", "true");
    seam.write_the_header(response, "access-control-allow-methods", MIDDLEWARE_ALLOW_METHODS_TEXT);
    seam.write_the_header(response, "access-control-allow-headers", MIDDLEWARE_ALLOW_HEADERS_TEXT);
    seam.write_the_header(response, "access-control-allow-origin", origin);
    seam.write_the_header(response, "access-control-max-age", MIDDLEWARE_ACCESS_CONTROL_MAX_AGE_TEXT);
}
