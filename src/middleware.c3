module foundation::http;


import std::atomic;
import std::collections::list;
import std::core::ascii;
import std::core::bitorder;
import std::core::dstring;
import std::core::mem;
import std::core::string;
import std::crypto::entropy;
import std::encoding::hex;
import std::math;
import std::time;


const String MIDDLEWARE_ALLOW_METHODS_TEXT = "GET,POST,PUT,PATCH,DELETE,OPTIONS,QUERY";
const String CORS_DEFAULT_ALLOW_HEADERS_TEXT = "content-type,authorization,accept";
const String CORS_DEFAULT_EXPOSE_HEADERS_TEXT = "retry-after,x-request-id";

const String MIDDLEWARE_ACCESS_CONTROL_MAX_AGE_TEXT = "86400";


struct CorsPolicy
{
    List{String} allowed_origins;
    String allow_headers;
    String expose_headers;
    bool allow_credentials;
}

fn void CorsPolicy.allow_origin(&self, String origin)
{
    if (origin.len == 0)
    {
        return;
    }
    if (!self.allowed_origins.is_initialized())
    {
        self.allowed_origins.init(mem);
    }
    self.allowed_origins.push(origin);
}

fn void CorsPolicy.free(&self)
{
    if (self.allowed_origins.is_initialized())
    {
        self.allowed_origins.free();
    }
}

fn String CorsPolicy.get_the_allow_headers(&self)
{
    if (self.allow_headers.len == 0)
    {
        return CORS_DEFAULT_ALLOW_HEADERS_TEXT;
    }
    return self.allow_headers;
}

fn String CorsPolicy.get_the_expose_headers(&self)
{
    if (self.expose_headers.len == 0)
    {
        return CORS_DEFAULT_EXPOSE_HEADERS_TEXT;
    }
    return self.expose_headers;
}

fn bool CorsPolicy.allows_the_origin(&self, String origin)
{
    if (origin.len == 0 || !self.allowed_origins.is_initialized())
    {
        return false;
    }
    return check_if_the_origin_is_allowed(origin, self.allowed_origins.array_view());
}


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

fn String create_the_request_id(Allocator allocator)
{
    bool boot_prefix_witness = false;
    if (the_request_identity_boot_prefix_was_fetched.compare_exchange(&boot_prefix_witness, true))
    {
        char[MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT] seed_bytes;
        if (try entropy::fill(&seed_bytes))
        {
            mem::copy(&the_request_identity_boot_prefix_bytes, &seed_bytes, MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT);
        }
        else
        {
            the_request_identity_boot_prefix_was_fetched.store(false);
        }
    }
    ulong request_sequence = the_request_identity_sequence.add(1) + 1;

    char[MIDDLEWARE_REQUEST_NUMBER_BYTE_COUNT] identity_bytes;
    mem::copy(&identity_bytes, &the_request_identity_boot_prefix_bytes, MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT);
    bitorder::store_be(&identity_bytes[MIDDLEWARE_REQUEST_BOOT_PREFIX_BYTE_COUNT], request_sequence);
    return hex::encode(allocator, identity_bytes[..]);
}


fn String write_the_log_safe(Allocator allocator, String text, sz maximum_byte_count) @private
{
    String bounded = text[:math::min(text.len, maximum_byte_count)];
    char[] safe_bytes = (char[])bounded.copy(allocator);
    foreach (&safe_byte : safe_bytes)
    {
        if (safe_byte.is_cntrl())
        {
            *safe_byte = '_';
        }
    }
    return (String)safe_bytes;
}

fn String compose_the_access_log_line(Allocator allocator, String request_identity, Request* request, int status, NanoDuration duration) @private
{
    @pool()
    {
        String identity = "-";
        if (request_identity.len > 0)
        {
            identity = request_identity;
        }
        String method_safe = "-";
        String path_safe = "-";
        if (request != null)
        {
            method_safe = write_the_log_safe(tmem, request.method, 63);
            path_safe = write_the_log_safe(tmem, request.target_path, 511);
        }
        return string::format(allocator, "access request_id=%s method=%s path=%s status=%d duration_ms=%d", identity, method_safe, path_safe, status, duration.to_ms());
    };
}

fn void write_the_access_log_line(Allocator allocator, String request_identity, Request* request, int status, NanoDuration duration, AccessLogSinkFn write_the_information_line)
{
    if (write_the_information_line == null)
    {
        return;
    }
    write_the_information_line(compose_the_access_log_line(allocator, request_identity, request, status, duration));
}


fn bool check_if_the_origin_is_allowed(String origin, String[] allowed_origins)
{
    return array::contains(allowed_origins, origin);
}

fn void write_the_cors_headers_to_the_response(Request* request, HttpResponse* response, CorsPolicy* policy, CorsResponseSeam seam)
{
    if (request == null || response == null || policy == null)
    {
        return;
    }
    if (seam.write_the_header == null || seam.write_the_status == null || seam.carries_a_status == null || seam.clear_the_body == null)
    {
        return;
    }
    String origin = get_the_header(request, "origin");
    bool preflight = check_if_the_request_is_a_preflight(request);
    bool allowed = policy.allows_the_origin(origin);
    if (!preflight)
    {
        if (policy.allow_credentials)
        {
            seam.write_the_header(response, "access-control-allow-credentials", "true");
        }
        seam.write_the_header(response, "access-control-expose-headers", policy.get_the_expose_headers());
        if (allowed)
        {
            seam.write_the_header(response, "access-control-allow-origin", origin);
            seam.write_the_header(response, "vary", "Origin");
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
    if (policy.allow_credentials)
    {
        seam.write_the_header(response, "access-control-allow-credentials", "true");
    }
    seam.write_the_header(response, "access-control-allow-methods", MIDDLEWARE_ALLOW_METHODS_TEXT);
    seam.write_the_header(response, "access-control-allow-headers", policy.get_the_allow_headers());
    seam.write_the_header(response, "access-control-allow-origin", origin);
    seam.write_the_header(response, "access-control-max-age", MIDDLEWARE_ACCESS_CONTROL_MAX_AGE_TEXT);
    seam.write_the_header(response, "vary", "Origin");
}
