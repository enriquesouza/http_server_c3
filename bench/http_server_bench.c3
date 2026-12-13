module foundation::http;

import std::core::dstring;
import std::core::mem;
import std::core::string;
import std::net;
import std::net::tcp;
import std::time;

struct BenchHttpItemResponse
{
	long id;
	String title;
	bool active;
	double score;
}

struct BenchByteSource
{
	String bytes;
	sz offset;
}

ulong http_bench_sink @local;

Router* bench_router @local;
RateLimiter* bench_rate_limiter @local;
Request bench_route_request @local;
Request bench_rate_request @local;
HeaderPair[1] bench_rate_headers @local;
CorsPolicy bench_cors_policy @local;
String[1] bench_allowed_origins @local;
BenchHttpItemResponse bench_response_dto @local;
String sample_get_head_bytes @local;
String sample_chunked_post_bytes @local;

fn void bench_noop_handler(Request* request, HttpResponse* response, void* context)
{
	(void)request;
	(void)response;
	(void)context;
}

fn void bench_item_json_handler(Request* request, HttpResponse* response, void* context)
{
	(void)context;
	long* id_ptr = path{long*}(request, "number");
	long item_id = 0;
	if (id_ptr != null)
	{
		item_id = *id_ptr;
	}
	BenchHttpItemResponse body = {
		.id = item_id,
		.title = "Starter Item",
		.active = true,
		.score = 99.5,
	};
	@write_the_ok_json(response, body);
}

fn void bench_noop_rate_refusal(HttpResponse* response, String frozen_message, long retry_after_seconds)
{
	(void)response;
	(void)frozen_message;
	(void)retry_after_seconds;
}

fn sz? read_the_bench_source_bytes(void* source_context, char[] destination, Duration maximum_wait)
{
	(void)maximum_wait;
	BenchByteSource* src = (BenchByteSource*)source_context;
	if (src.offset >= src.bytes.len)
	{
		return 0;
	}
	sz remaining = src.bytes.len - src.offset;
	sz to_copy = remaining;
	if (destination.len < remaining)
	{
		to_copy = destination.len;
	}
	mem::copy(destination.ptr, src.bytes.ptr + src.offset, to_copy);
	src.offset += to_copy;
	return to_copy;
}

fn sz find_header_end(char[] buf) @local
{
	if (buf.len < 4)
	{
		return 0;
	}
	for (sz i = 0; i <= buf.len - 4; i++)
	{
		if (buf[i] == '\r' && buf[i + 1] == '\n' && buf[i + 2] == '\r' && buf[i + 3] == '\n')
		{
			return i + 4;
		}
	}
	return 0;
}

fn sz parse_content_length_from_head(String head) @local
{
	sz pos = 0;
	while (pos < head.len)
	{
		sz line_end = head.len;
		for (sz i = pos; i + 1 < head.len; i++)
		{
			if (head[i] == '\r' && head[i + 1] == '\n')
			{
				line_end = i;
				break;
			}
		}
		String line = head[pos:line_end - pos];
		if (line.len >= 15 && line[..14].compare_to_ignore_case("content-length:") == 0)
		{
			String val = line[15..].trim();
			if (try parsed = val.to_long())
			{
				if (parsed >= 0)
				{
					return (sz)parsed;
				}
			}
		}
		pos = line_end + 2;
	}
	return 0;
}

fn sz read_one_http_response(TcpSocket* sock, char[] buf) @local
{
	sz total = 0;
	sz head_end = 0;
	sz content_length = 0;
	while (total < buf.len)
	{
		sz? n = sock.read(buf[total..]);
		if (catch n)
		{
			return 0;
		}
		if (n == 0)
		{
			return total;
		}
		total += n;
		if (head_end == 0)
		{
			head_end = find_header_end(buf[:total]);
			if (head_end > 0)
			{
				content_length = parse_content_length_from_head((String)buf[:head_end]);
			}
		}
		if (head_end > 0 && total >= head_end + content_length)
		{
			return head_end + content_length;
		}
	}
	return total;
}

fn void setup_http_server_benchmarks() @init
{
	set_benchmark_module_warmup_iterations("foundation::http", 5);
	set_benchmark_module_max_iterations("foundation::http", 10000);
	set_benchmark_func_iterations("foundation::http::router_match_20_routes", 100000);
	set_benchmark_func_iterations("foundation::http::parse_http11_request_head", 50000);
	set_benchmark_func_iterations("foundation::http::parse_http11_chunked_1kb", 20000);
	set_benchmark_func_iterations("foundation::http::rate_limiter_allow_check", 50000);
	set_benchmark_func_iterations("foundation::http::response_write_ok_json", 50000);
	set_benchmark_func_iterations("foundation::http::loopback_http11_keepalive_100req", 20);

	bench_router = create_the_router();
	String[20] patterns = {
		"/v1/health",
		"/v1/metrics",
		"/v1/session",
		"/v1/users",
		"/v1/users/{number}",
		"/v1/users/{number}/sessions",
		"/v1/items",
		"/v1/items/{number}",
		"/v1/items/{number}/reviews",
		"/v1/orders",
		"/v1/orders/{number}",
		"/v1/orders/{number}/events",
		"/v1/catalog/categories",
		"/v1/catalog/tags/{tag}",
		"/v1/search/suggest",
		"/{tenant}/v1/items",
		"/{tenant}/v1/items/{number}",
		"/{tenant}/v1/items/{number}/detail",
		"/{tenant}/v1/orders/{number}/summary",
		"/{tenant}/v1/accounts/{slug}",
	};
	for (sz i = 0; i < patterns.len; i++)
	{
		(void)register_on_the_router(bench_router, "GET", patterns[i], &bench_noop_handler, null);
	}

	bench_route_request = {
		.method = "GET",
		.target_path = "/acme/v1/items/42/detail",
		.http_version = HttpVersion.HTTP_1_1,
	};

	bench_rate_limiter = create_the_rate_limiter(100000000, false);
	bench_rate_headers[0] = { .name = "origin", .header_value = "https://example.com" };
	bench_rate_request = {
		.method = "GET",
		.target_path = "/v1/items",
		.http_version = HttpVersion.HTTP_1_1,
		.header_pairs = bench_rate_headers[..],
	};

	bench_allowed_origins[0] = "https://example.com";
	bench_cors_policy = { .allowed_origins = bench_allowed_origins[..] };
	bench_response_dto = { .id = 42, .title = "Starter Item", .active = true, .score = 99.5 };

	sample_get_head_bytes = "GET /v1/items/42?expand=details&currency=USD HTTP/1.1\r\n"
		"Host: api.example.com\r\n"
		"User-Agent: BenchClient/1.0\r\n"
		"Accept: application/json\r\n"
		"Accept-Encoding: br, gzip\r\n"
		"Origin: https://example.com\r\n"
		"X-Request-Id: bench-req-0001\r\n"
		"Connection: keep-alive\r\n"
		"X-Forwarded-Proto: https\r\n\r\n";

	@pool()
	{
		DString chunked = dstring::temp();
		DString payload = dstring::temp();
		payload.append("{\"items\":[");
		for (int i = 0; payload.len() < 1024; i++)
		{
			if (i > 0)
			{
				payload.append(",");
			}
			payload.appendf("{\"id\":%d,\"title\":\"Bench Item %d\",\"price\":29.95,\"active\":true}", i + 1, i + 1);
		}
		payload.append("]}");
		chunked.append("POST /v1/items/batch HTTP/1.1\r\nHost: api.example.com\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n");
		chunked.appendf("%x\r\n%s\r\n0\r\n\r\n", payload.len(), payload.str_view());
		sample_chunked_post_bytes = chunked.str_view().copy(mem);
	};
}

fn void router_match_20_routes() @benchmark
{
	ulong acc = http_bench_sink;
	@pool()
	{
		Request req = bench_route_request;
		RouteMatch route_match = {};
		RouteHandler handler = find_the_route_for_the_request(bench_router, &req, &route_match);
		if (handler != null && route_match.path_number != null)
		{
			acc += (ulong)*route_match.path_number;
		}
	};
	@volatile_store(http_bench_sink, acc);
}

fn void parse_http11_request_head() @benchmark
{
	ulong acc = http_bench_sink;
	@pool()
	{
		BenchByteSource src = { .bytes = sample_get_head_bytes, .offset = 0 };
		RequestReader* reader = create_the_request_reader(&src, &read_the_bench_source_bytes, null);
		if (try req = read_the_request(reader, 1024 * 1024))
		{
			acc += (ulong)req.target_path.len + (ulong)req.header_pairs.len;
		}
		dispose_the_request_reader(reader);
	};
	@volatile_store(http_bench_sink, acc);
}

fn void parse_http11_chunked_1kb() @benchmark
{
	ulong acc = http_bench_sink;
	@pool()
	{
		BenchByteSource src = { .bytes = sample_chunked_post_bytes, .offset = 0 };
		RequestReader* reader = create_the_request_reader(&src, &read_the_bench_source_bytes, null);
		if (try req = read_the_request(reader, 1024 * 1024))
		{
			acc += (ulong)get_the_body(req).len + (ulong)req.target_path.len;
		}
		dispose_the_request_reader(reader);
	};
	@volatile_store(http_bench_sink, acc);
}

fn void rate_limiter_allow_check() @benchmark
{
	ulong acc = http_bench_sink;
	HttpResponse scratch_response = {};
	if (check_if_the_client_is_allowed_by_the_rate_limit(bench_rate_limiter, &bench_rate_request, "198.51.100.25", &scratch_response, &bench_noop_rate_refusal))
	{
		acc += 1;
	}
	@volatile_store(http_bench_sink, acc);
}

fn void response_write_ok_json() @benchmark
{
	ulong acc = http_bench_sink;
	@pool()
	{
		HttpResponse* response = create_the_response();
		@write_the_ok_json(response, bench_response_dto);
		write_the_cors_headers_to_the_response(&bench_rate_request, response, &bench_cors_policy, the_server_cors_seam);
		char[] body = read_the_body_bytes_of_the_response(response);
		String head = build_the_response_head(response, body.len, true);
		acc += (ulong)head.len + (ulong)body.len;
		dispose_the_response(response);
	};
	@volatile_store(http_bench_sink, acc);
}

fn void loopback_http11_keepalive_100req() @benchmark
{
	ulong acc = http_bench_sink;
	Router* loop_router = create_the_router();
	(void)register_on_the_router(loop_router, "GET", "/v1/items/{number}", &bench_item_json_handler, null);
	ServerConfiguration config = {
		.bind = "127.0.0.1:0",
		.is_development = true,
		.worker_count = 4,
		.access_log_enabled = false,
	};
	Server* server = start_the_server(&config, loop_router);
	ushort port = server.listen_socket.local_port()!!;
	TcpSocket client = tcp::connect("127.0.0.1", (int)port)!!;
	String raw_req = "GET /v1/items/42 HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: keep-alive\r\n\r\n";
	char[4096] recv_buf;

	@start_benchmark();
	for (int i = 0; i < 100; i++)
	{
		sz written = 0;
		while (written < raw_req.len)
		{
			written += client.write((char[])raw_req[written..])!!;
		}
		sz got = read_one_http_response(&client, recv_buf[..]);
		acc += (ulong)got;
	}
	@end_benchmark();

	(void)client.close();
	stop_the_server(server);
	dispose_the_router(loop_router);
	@volatile_store(http_bench_sink, acc);
}
