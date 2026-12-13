module foundation::http;

import std::collections::list;
import std::core::dstring;
import std::core::mem;
import std::io::file;
import std::net;
import std::net::tcp;
import std::os::env;
import std::time;
import moka;

struct ConfigProbeContext
{
	int call_count;
	long last_item_id;
}

struct ConfigSecondaryState
{
	String tag;
}

struct ConfigUnprovidedState
{
	int unused;
}

alias ConfigOpaqueCallback = fn int(int);

struct ConfigOpaqueService
{
	void* handle;
	ConfigOpaqueCallback callback;
}

fn int config_opaque_double(int value)
{
	return value * 2;
}

struct ConfigProbeItem
{
	long id;
	String label;
}

fn sz select_the_route_body_limit(Request* request)
{
	if (request.target_path == "/v1/uploads")
	{
		return 64;
	}
	if (request.target_path == "/v1/empty")
	{
		return -4;
	}
	return 8;
}

fn void config_item_handler(Request* request, HttpResponse* response)
{
	ConfigProbeContext* probe = state{ConfigProbeContext}(request);
	long item_id = 0;
	long* id_ptr = path{long*}(request, "number");
	if (id_ptr != null)
	{
		item_id = *id_ptr;
	}
	if (probe != null)
	{
		probe.call_count = probe.call_count + 1;
		probe.last_item_id = item_id;
	}
	ConfigSecondaryState* extra = state{ConfigSecondaryState}(request);
	String label = "widget";
	if (extra != null)
	{
		label = extra.tag;
	}
	ConfigProbeItem item = { .id = item_id, .label = label };
	@write_the_ok_json(response, item);
}

fn String build_the_post_probe(String path, sz payload_byte_count)
{
	DString request_text = dstring::temp();
	request_text.appendf("POST %s HTTP/1.1\r\nHost: example.com\r\nContent-Length: %d\r\n\r\n", path, (long)payload_byte_count);
	for (sz index = 0; index < payload_byte_count; index = index + 1)
	{
		request_text.append_char('a');
	}
	return request_text.str_view();
}

fn Request* read_the_configured_probe(
	ServerConfiguration* configuration,
	String raw_request,
	RequestRefusalKind* out_refusal_kind
)
{
	CannedRequestBytes canned = { .bytes = raw_request };
	RequestReader* reader = create_the_request_reader(&canned, &serve_the_canned_request_bytes, null);
	defer dispose_the_request_reader(reader);
	Request* request = read_the_configured_request(reader, configuration) ?? null;
	if (out_refusal_kind != null)
	{
		*out_refusal_kind = reader.last_refusal_kind;
	}
	return request;
}

fn void configuredBodyLimitsEnforceDefaultMaximumAndPerRequestClamp() @test
{
	@pool()
	{
		ServerConfiguration default_cfg = {};
		BodyByteLimits default_limits = resolve_the_body_byte_limits(&default_cfg);
		assert(default_limits.default_byte_count == 1024 * 1024, "zero default resolves to 1 MiB");
		assert(default_limits.maximum_byte_count == 1024 * 1024, "zero maximum equals default");
		assert(get_the_reader_body_byte_limit(&default_cfg) == 1024 * 1024, "reader limit defaults to 1 MiB");

		RequestRefusalKind refusal = RequestRefusalKind.NONE;
		String at_default = build_the_post_probe("/v1/items", 1024 * 1024);
		assert(read_the_configured_probe(&default_cfg, at_default, &refusal) != null, "1 MiB body fits default limit");
		assert(refusal == RequestRefusalKind.NONE, "no refusal at 1 MiB");

		String over_default = "POST /v1/items HTTP/1.1\r\nHost: example.com\r\nContent-Length: 1048577\r\n\r\n";
		assert(read_the_configured_probe(&default_cfg, over_default, &refusal) == null, "1 MiB + 1 refuses");
		assert(refusal == RequestRefusalKind.BODY_TOO_LARGE, "refusal kind is BODY_TOO_LARGE");

		ServerConfiguration equal_max_cfg = { .default_body_byte_limit = 6 };
		BodyByteLimits equal_max_limits = resolve_the_body_byte_limits(&equal_max_cfg);
		assert(equal_max_limits.default_byte_count == 6, "custom default holds");
		assert(equal_max_limits.maximum_byte_count == 6, "zero maximum equals custom default");
		assert(read_the_configured_probe(&equal_max_cfg, build_the_post_probe("/v1/items", 6), &refusal) != null, "6 bytes fit custom default");
		assert(read_the_configured_probe(&equal_max_cfg, build_the_post_probe("/v1/items", 7), &refusal) == null, "7 bytes exceed custom default");
		assert(refusal == RequestRefusalKind.BODY_TOO_LARGE, "7 bytes fail with BODY_TOO_LARGE");

		ServerConfiguration no_fn_cfg = { .default_body_byte_limit = 6, .maximum_body_byte_limit = 16 };
		assert(get_the_reader_body_byte_limit(&no_fn_cfg) == 6, "without body_limit_fn, reader uses default");
		assert(read_the_configured_probe(&no_fn_cfg, build_the_post_probe("/v1/items", 7), &refusal) == null, "without body_limit_fn, 7 bytes exceed default 6");

		ServerConfiguration inverted_cfg = { .default_body_byte_limit = 20, .maximum_body_byte_limit = 10 };
		assert(get_the_reader_body_byte_limit(&inverted_cfg) == 10, "default above maximum clamps to maximum");
		assert(read_the_configured_probe(&inverted_cfg, build_the_post_probe("/v1/items", 10), &refusal) != null, "10 bytes fit clamped default");
		assert(read_the_configured_probe(&inverted_cfg, build_the_post_probe("/v1/items", 11), &refusal) == null, "11 bytes exceed clamped default");

		ServerConfiguration fn_cfg = {
			.default_body_byte_limit = 6,
			.maximum_body_byte_limit = 12,
			.body_limit_fn = &select_the_route_body_limit,
		};
		assert(get_the_reader_body_byte_limit(&fn_cfg) == 12, "with body_limit_fn, reader ceiling uses maximum");
		assert(read_the_configured_probe(&fn_cfg, build_the_post_probe("/v1/items", 8), &refusal) != null, "per-request limit 8 admits 8 bytes");
		assert(read_the_configured_probe(&fn_cfg, build_the_post_probe("/v1/items", 9), &refusal) == null, "per-request limit 8 refuses 9 bytes");
		assert(read_the_configured_probe(&fn_cfg, build_the_post_probe("/v1/uploads", 12), &refusal) != null, "64 clamped to maximum 12 admits 12 bytes");
		assert(read_the_configured_probe(&fn_cfg, build_the_post_probe("/v1/uploads", 13), &refusal) == null, "64 clamped to maximum 12 refuses 13 bytes");
		assert(refusal == RequestRefusalKind.BODY_TOO_LARGE, "clamped upload ceiling refuses as BODY_TOO_LARGE");
		assert(read_the_configured_probe(&fn_cfg, build_the_post_probe("/v1/empty", 0), &refusal) != null, "negative limit clamps to 0 and admits empty body");
		assert(read_the_configured_probe(&fn_cfg, build_the_post_probe("/v1/empty", 1), &refusal) == null, "negative limit clamps to 0 and refuses 1 byte");

		ServerConfiguration fn_zero_max_cfg = {
			.default_body_byte_limit = 8,
			.body_limit_fn = &select_the_route_body_limit,
		};
		assert(get_the_reader_body_byte_limit(&fn_zero_max_cfg) == 8, "zero maximum equals default even with body_limit_fn");
		assert(read_the_configured_probe(&fn_zero_max_cfg, build_the_post_probe("/v1/uploads", 8), &refusal) != null, "64 clamped to default-derived maximum 8 admits 8 bytes");
		assert(read_the_configured_probe(&fn_zero_max_cfg, build_the_post_probe("/v1/uploads", 9), &refusal) == null, "64 clamped to default-derived maximum 8 refuses 9 bytes");
	};
}

fn HttpResponse* dispatch_one_probe_request(
	Server* server,
	String method,
	String target,
	String origin,
	bool preflight
)
{
	Request* request = mem::tnew(Request);
	*request = { .method = method, .http_version = HttpVersion.HTTP_1_1, .arena = tmem };
	request.query = { .request = request };
	assert(parse_the_request_target(request, target), "probe target parses");
	HeaderPair[2] headers;
	sz header_count = 0;
	if (origin.len > 0)
	{
		headers[header_count] = { .name = "origin", .header_value = origin };
		header_count = header_count + 1;
	}
	if (preflight)
	{
		headers[header_count] = { .name = "access-control-request-method", .header_value = "GET" };
		header_count = header_count + 1;
	}
	request.header_pairs = headers[:header_count];
	HttpResponse* response = create_the_response();
	route_the_request(server, request, response, "198.51.100.42");
	return response;
}

fn void staticUrlPrefixRoutingContextCorsAndNeutralErrorsWorkTogether() @test
{
	@pool()
	{
		String probe_path = "build/probe_static_route.png";
		File? probe_file = file::open(probe_path, "wb");
		assert(@ok(probe_file), "the static probe file opens");
		(void)probe_file.write((char[])"pngbytes");
		(void)probe_file.close();
		defer (void)file::delete(probe_path);

		Router* router = create_the_router();
		defer dispose_the_router(router);
		RateLimiter* rate_limiter = create_the_rate_limiter(1, false);
		defer dispose_the_rate_limiter(rate_limiter);

		assert(register_on_the_router(router, "GET", "/v1/items/{number}", &config_item_handler, null), "item route registers");
		assert(register_on_the_router(router, "GET", "/v1/limited", &config_item_handler, rate_limiter), "limited route registers");

		ConfigProbeContext context = {};
		router.provide(&context);
		Server no_static_server = {
			.configuration = {},
			.router = router,
		};

		HttpResponse* no_static_miss = dispatch_one_probe_request(&no_static_server, "GET", "/assets/v1/probe_static_route.png", "https://example.com", false);
		assert(no_static_miss.status == 404, "without static_files, static path falls through to router 404");
		assert((String)read_the_body_bytes_of_the_response(no_static_miss) == "{\"error\":\"route not found.\"}", "route miss uses neutral error body");
		assert(get_the_response_header_for_the_test(no_static_miss, "content-type") == "application/json", "route miss error is application/json");
		assert(get_the_response_header_for_the_test(no_static_miss, "access-control-allow-origin") == "", "default CorsPolicy denies cross-origin");
		assert(get_the_response_header_for_the_test(no_static_miss, "access-control-allow-credentials") == "", "default CorsPolicy omits allow-credentials");
		assert(get_the_response_header_for_the_test(no_static_miss, "access-control-expose-headers") == "retry-after,x-request-id", "default CorsPolicy expose headers");
		dispose_the_response(no_static_miss);

		HttpResponse* default_preflight = dispatch_one_probe_request(&no_static_server, "OPTIONS", "/v1/items/42", "https://example.com", true);
		assert(default_preflight.status == 403, "default CorsPolicy refuses preflight with 403");
		assert(read_the_body_bytes_of_the_response(default_preflight).len == 0, "refused preflight body is empty");
		assert(get_the_response_header_for_the_test(default_preflight, "vary") == "Origin", "refused preflight sets vary Origin");
		dispose_the_response(default_preflight);

		StaticFiles* sf = create_the_static_files("/assets/v1/", "build") ?? null;
		assert(sf != null, "custom static url_prefix constructs");
		defer dispose_the_static_files(sf);

		Server server = {
			.configuration = {
				.static_files = sf,
			},
			.router = router,
		};
		server.configuration.cors.allow_origin("https://example.com");
		defer server.configuration.cors.free();

		HttpResponse* static_hit = dispatch_one_probe_request(&server, "GET", "/assets/v1/probe_static_route.png", "", false);
		assert(static_hit.status == 200, "configured url_prefix serves static file");
		assert((String)read_the_body_bytes_of_the_response(static_hit) == "pngbytes", "static file bytes match");
		assert(get_the_response_header_for_the_test(static_hit, "content-type") == "image/png", "static file content type matches");
		dispose_the_response(static_hit);

		HttpResponse* static_method_denied = dispatch_one_probe_request(&server, "POST", "/assets/v1/probe_static_route.png", "", false);
		assert(static_method_denied.status == 405, "POST to static prefix returns 405");
		assert(get_the_response_header_for_the_test(static_method_denied, "allow") == "GET,HEAD", "static 405 advertises GET,HEAD");
		dispose_the_response(static_method_denied);

		HttpResponse* static_miss = dispatch_one_probe_request(&server, "GET", "/assets/v1/missing.png", "", false);
		assert(static_miss.status == 404, "missing static file returns 404");
		assert((String)read_the_body_bytes_of_the_response(static_miss) == "{\"error\":\"file not found.\"}", "missing static file returns neutral error body");
		dispose_the_response(static_miss);

		HttpResponse* other_prefix = dispatch_one_probe_request(&server, "GET", "/static/probe_static_route.png", "", false);
		assert(other_prefix.status == 404, "non-matching static prefix falls through to router");
		assert((String)read_the_body_bytes_of_the_response(other_prefix) == "{\"error\":\"route not found.\"}", "non-matching prefix returns neutral route error");
		dispose_the_response(other_prefix);

		HttpResponse* item_ok = dispatch_one_probe_request(&server, "GET", "/v1/items/42", "https://example.com", false);
		assert(item_ok.status == 200, "route handler answers 200");
		assert(context.call_count == 1 && context.last_item_id == 42, "provided state was forwarded to the route handler");
		assert((String)read_the_body_bytes_of_the_response(item_ok) == "{\"id\":42,\"label\":\"widget\"}", "handler writes raw ok json");
		assert(get_the_response_header_for_the_test(item_ok, "access-control-allow-origin") == "https://example.com", "allowed origin echoes");
		assert(get_the_response_header_for_the_test(item_ok, "access-control-allow-credentials") == "", "default allow_credentials stays false");
		assert(get_the_response_header_for_the_test(item_ok, "access-control-expose-headers") == "retry-after,x-request-id", "default expose headers ride");
		assert(get_the_response_header_for_the_test(item_ok, "vary") == "Origin", "allowed origin varies on Origin");
		dispose_the_response(item_ok);

		HttpResponse* allowed_preflight = dispatch_one_probe_request(&server, "OPTIONS", "/v1/items/42", "https://example.com", true);
		assert(allowed_preflight.status == 200, "allowed preflight answers 200");
		assert(get_the_response_header_for_the_test(allowed_preflight, "access-control-allow-headers") == "content-type,authorization,accept", "default allow headers ride preflight");
		assert(get_the_response_header_for_the_test(allowed_preflight, "access-control-allow-origin") == "https://example.com", "allowed preflight echoes origin");
		assert(get_the_response_header_for_the_test(allowed_preflight, "access-control-allow-credentials") == "", "allowed preflight omits credentials by default");
		dispose_the_response(allowed_preflight);

		HttpResponse* rate_first = dispatch_one_probe_request(&server, "GET", "/v1/limited", "", false);
		assert(rate_first.status == 200, "first rate-limited request succeeds");
		dispose_the_response(rate_first);

		HttpResponse* rate_second = dispatch_one_probe_request(&server, "GET", "/v1/limited", "", false);
		assert(rate_second.status == 429, "second rate-limited request answers 429");
		assert((String)read_the_body_bytes_of_the_response(rate_second) == "{\"error\":\"Too many requests. Please wait a moment and try again.\"}", "rate limit refusal writes neutral error body");
		assert(get_the_response_header_for_the_test(rate_second, "content-type") == "application/json", "rate limit refusal content-type is application/json");
		assert(get_the_response_header_for_the_test(rate_second, "retry-after").len > 0, "rate limit refusal sets retry-after");
		dispose_the_response(rate_second);

		assert(register_on_the_router(router, "GET", "/v1/methods", &config_item_handler, null), "GET method route registers");
		assert(register_on_the_router(router, "QUERY", "/v1/methods", &config_item_handler, null), "QUERY method route registers");
		assert(register_on_the_router(router, "POST", "/v1/methods", &config_item_handler, null), "POST method route registers");
		HttpResponse* method_denied = dispatch_one_probe_request(&server, "DELETE", "/v1/methods", "", false);
		assert(method_denied.status == 405, "disallowed method answers 405");
		assert(get_the_response_header_for_the_test(method_denied, "allow") == "GET, HEAD, QUERY, POST", "allow header reflects registered methods uniformly with HEAD");
		dispose_the_response(method_denied);

		HttpResponse* bad_number = dispatch_one_probe_request(&server, "GET", "/v1/items/not-a-number", "", false);
		assert(bad_number.status == 400, "invalid {number} path parameter answers 400");
		String bad_number_body = (String)read_the_body_bytes_of_the_response(bad_number);
		assert(bad_number_body == "Invalid URL: cannot parse value at index 0 (`not-a-number`) as `long`", "400 path-number failure uses C3 long type wording");
		dispose_the_response(bad_number);
	};
}

fn void workerCountEnvironmentVariableOverridesConfiguration() @test
{
	@pool()
	{
		env::clear_var("HTTP_SERVER_WORKERS");
		ServerConfiguration default_cfg = {};
		assert(read_the_server_worker_count(&default_cfg) == WORKER_COUNT_DEFAULT, "unset env uses default worker count");

		ServerConfiguration configured_cfg = { .worker_count = 6 };
		assert(read_the_server_worker_count(&configured_cfg) == 6, "configured worker count overrides default");

		env::set_var("HTTP_SERVER_WORKERS", "12");
		assert(read_the_server_worker_count(&configured_cfg) == 12, "HTTP_SERVER_WORKERS overrides configured worker count");

		env::set_var("HTTP_SERVER_WORKERS", "99999");
		assert(read_the_server_worker_count(&configured_cfg) == SERVER_WORKER_THREAD_CEILING, "HTTP_SERVER_WORKERS clamps to thread ceiling");

		env::set_var("HTTP_SERVER_WORKERS", "not-a-number");
		assert(read_the_server_worker_count(&configured_cfg) == 6, "invalid HTTP_SERVER_WORKERS falls back to configured count");

		env::clear_var("HTTP_SERVER_WORKERS");
	};
}

fn String send_one_loopback_http_request(ushort port, String raw_request)
{
	TcpSocket? connected = tcp::connect("127.0.0.1", (int)port);
	assert(@ok(connected), "loopback connect succeeds");
	TcpSocket client = connected ?? {};
	if (catch connected)
	{
		return "";
	}
	defer (void)client.close();
	sz? written = client.write(raw_request);
	assert(@ok(written), "loopback write succeeds");
	if (catch written)
	{
		return "";
	}
	DString response_text = dstring::temp();
	char[4096] read_buf;
	while (true)
	{
		Poll[1] read_polls;
		read_polls[0].socket = client.sock;
		read_polls[0].events = PollSubscribe.ANY_READ;
		ulong? ready = net::poll(read_polls[..], 2000 * time::MS);
		if (catch ready)
		{
			break;
		}
		if (ready == 0)
		{
			break;
		}
		if (try n = client.read(read_buf[..]))
		{
			if (n == 0)
			{
				break;
			}
			response_text.append_bytes(read_buf[:n]);
		}
		else
		{
			break;
		}
	}
	return response_text.str_view();
}

fn void liveServerAppliesConfigurationOverTcp() @test
{
	@pool()
	{
		env::clear_var("HTTP_SERVER_WORKERS");
		String probe_path = "build/probe_tcp_static.png";
		File? probe_file = file::open(probe_path, "wb");
		assert(@ok(probe_file), "the tcp probe file opens");
		(void)probe_file.write((char[])"pngtcp");
		(void)probe_file.close();
		defer (void)file::delete(probe_path);

		StaticFiles* sf = create_the_static_files("/assets/", "build") ?? null;
		assert(sf != null, "static files build");
		defer dispose_the_static_files(sf);

		Router* router = create_the_router();
		defer dispose_the_router(router);
		assert(register_on_the_router(router, "GET", "/v1/items/{number}", &config_item_handler, null), "route registers");
		assert(register_on_the_router(router, "POST", "/v1/items/{number}", &config_item_handler, null), "post route registers");

		ConfigProbeContext context = {};
		ConfigSecondaryState secondary = { .tag = "widget" };
		router.provide(&context);
		router.provide(&secondary);
		ServerConfiguration config = {
			.bind = "127.0.0.1:0",
			.is_development = true,
			.worker_count = 2,
			.static_files = sf,
			.default_body_byte_limit = 8,
		};
		config.cors.allow_origin("https://example.com");
		defer config.cors.free();
		Server* server = start_the_server(&config, router);
		assert(server != null, "server starts");
		defer stop_the_server(server);

		ushort port = server.listen_socket.local_port() ?? 0;
		assert(port > 0, "server bound an ephemeral port");

		String ok_text = send_one_loopback_http_request(
			port,
			"GET /v1/items/7 HTTP/1.1\r\nHost: 127.0.0.1\r\nOrigin: https://example.com\r\nConnection: close\r\n\r\n"
		);
		assert(ok_text.starts_with("HTTP/1.1 200 OK\r\n"), "route returns 200");
		assert(ok_text.contains("access-control-allow-origin: https://example.com\r\n"), "allowed origin echoes over tcp");
		assert(!ok_text.contains("access-control-allow-credentials"), "default credentials stay absent");
		assert(ok_text.ends_with("\r\n\r\n{\"id\":7,\"label\":\"widget\"}"), "raw json body returns");
		assert(context.call_count == 1 && context.last_item_id == 7, "provided state received item 7 over tcp");

		String static_text = send_one_loopback_http_request(
			port,
			"GET /assets/probe_tcp_static.png HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n"
		);
		assert(static_text.starts_with("HTTP/1.1 200 OK\r\n"), "static route returns 200");
		assert(static_text.contains("content-type: image/png\r\n"), "static content type");
		assert(static_text.ends_with("\r\n\r\npngtcp"), "static file bytes arrive");

		String miss_text = send_one_loopback_http_request(
			port,
			"GET /v1/unknown HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n"
		);
		assert(miss_text.starts_with("HTTP/1.1 404 Not Found\r\n"), "missing route returns 404");
		assert(miss_text.ends_with("\r\n\r\n{\"error\":\"route not found.\"}"), "neutral 404 error body");

		String too_large_text = send_one_loopback_http_request(
			port,
			"POST /v1/items/7 HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 9\r\nConnection: close\r\n\r\n123456789"
		);
		assert(too_large_text.starts_with("HTTP/1.1 413 Payload Too Large\r\n"), "configured body limit returns 413");
	};
}

fn void routerTypedStateProvisionSupportsMultipleTypesReplacementAndNullSafety() @test
{
	@pool()
	{
		assert(state{ConfigProbeContext}(null) == null, "state on null request returns null");
		ConfigProbeContext ignored = {};
		provide_on_the_router(null, &ignored);

		Router* router = create_the_router();
		defer dispose_the_router(router);
		ConfigProbeContext* absent_ptr = null;
		router.provide(absent_ptr);

		ConfigProbeContext primary = { .call_count = 10, .last_item_id = 1 };
		ConfigProbeContext replacement = { .call_count = 20, .last_item_id = 2 };
		ConfigSecondaryState secondary = { .tag = "multi" };
		ConfigSecondaryState* secondary_heap = mem::new(ConfigSecondaryState, { .tag = "heap-tag" });
		defer mem::free(secondary_heap);

		router.provide(&primary);
		router.provide(&secondary);
		router.provide(&replacement);
		router.provide(secondary_heap);

		assert(router.provided_states.len() == 2, "providing same type replaces existing slot cleanly");
		assert(register_on_the_router(router, "GET", "/v1/state/{number}", &config_item_handler, null), "route registers");

		Request req = { .method = "GET", .http_version = HttpVersion.HTTP_1_1 };
		assert(parse_the_request_target(&req, "/v1/state/99"), "target parses");
		RouteMatch match;
		assert(find_the_route_for_the_request(router, &req, &match) != null, "route matches");

		ConfigProbeContext* got_primary = state{ConfigProbeContext}(&req);
		ConfigSecondaryState* got_secondary = state{ConfigSecondaryState}(&req);
		ConfigUnprovidedState* got_missing = state{ConfigUnprovidedState}(&req);
		assert(got_primary == &replacement, "latest provided primary state wins");
		assert(got_secondary == secondary_heap && got_secondary.tag == "heap-tag", "pointer variable provided directly yields matching T*");
		assert(got_missing == null, "unprovided type returns null");

		HttpResponse* resp = create_the_response();
		defer dispose_the_response(resp);
		config_item_handler(&req, resp);
		assert(replacement.call_count == 21 && replacement.last_item_id == 99, "handler mutated replaced state");
		assert((String)read_the_body_bytes_of_the_response(resp) == "{\"id\":99,\"label\":\"heap-tag\"}", "handler read secondary state");

		List{String} explicit_origins;
		explicit_origins.init(mem);
		explicit_origins.push("https://app.example");
		CorsPolicy list_policy = { .allowed_origins = explicit_origins };
		defer list_policy.free();
		assert(list_policy.allows_the_origin("https://app.example"), "CorsPolicy accepts direct List{String}");
		assert(!list_policy.allows_the_origin("https://other.example"), "CorsPolicy rejects unlisted origin");
	};
}

fn void routerStateSupportsNonJsonSerializableServices() @test
{
	@pool()
	{
		Router* router = create_the_router();
		defer dispose_the_router(router);

		CacheEngine* cache = moka::create_the_cache_engine(8, 60);
		defer moka::dispose_the_cache_engine(cache);

		int raw_marker = 42;
		ConfigOpaqueService service = {
			.handle = &raw_marker,
			.callback = &config_opaque_double,
		};

		router.provide(cache);
		router.provide(&service);
		assert(register_on_the_router(router, "GET", "/v1/opaque", &config_item_handler, null), "opaque route registers");

		Request req = { .method = "GET", .http_version = HttpVersion.HTTP_1_1 };
		assert(parse_the_request_target(&req, "/v1/opaque"), "target parses");
		RouteMatch match;
		assert(find_the_route_for_the_request(router, &req, &match) != null, "route matches");

		CacheEngine* got_cache = state{CacheEngine}(&req);
		ConfigOpaqueService* got_service = state{ConfigOpaqueService}(&req);
		assert(got_cache == cache, "state retrieves non-JSON moka CacheEngine pointer");
		assert(got_service == &service, "state retrieves struct with void* and function pointer");
		assert(got_service.handle == &raw_marker, "opaque void* field remains intact");
		assert(got_service.callback(21) == 42, "opaque function pointer field remains callable");
	};
}
