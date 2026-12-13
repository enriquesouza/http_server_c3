# http_server_c3

An HTTP/1.1 server library in C3 (`0.8.6`) with formal verification in Lean 4 (`proofs/HttpServerSpec`).

Provides strict request-head and chunked framing parsing, per-request arena allocation, parameterized routing, static file serving, CORS policy enforcement, sliding-window IP rate limiting, login-attempt throttling, content-encoding negotiation, and response-header injection protection.

## Quick Start

```c3
import foundation::http;

struct AppContext
{
	String greeting;
}

struct ItemResponse
{
	long id;
	String message;
}

fn void get_item(Request* request, HttpResponse* response, void* context)
{
	AppContext* app = (AppContext*)context;
	long* id_ptr = path{long*}(request, "number");
	if (id_ptr == null)
	{
		write_the_not_found_error_to_the_response(response, "item");
		return;
	}
	ItemResponse body = { .id = *id_ptr, .message = app.greeting };
	@write_the_ok_json(response, body);
}

fn void main()
{
	Router* router = create_the_router();
	defer dispose_the_router(router);
	register_on_the_router(router, "GET", "/v1/items/{number}", &get_item, null);

	StaticFiles* static_files = create_the_static_files("/static/", "./public") ?? null;
	defer dispose_the_static_files(static_files);

	AppContext app_context = { .greeting = "hello" };
	String[1] allowed_origins = { "https://example.com" };

	ServerConfiguration config = {
		.bind = "127.0.0.1:8080",
		.is_development = true,
		.worker_count = 8,
		.access_log_enabled = true,
		.handler_context = &app_context,
		.static_files = static_files,
		.default_body_byte_limit = 256 * 1024,
		.maximum_body_byte_limit = 4 * 1024 * 1024,
		.cors = {
			.allowed_origins = allowed_origins[..],
		},
	};

	Server* server = start_the_server(&config, router);
	if (server == null)
	{
		return;
	}
	wait_for_the_termination_signal();
	stop_the_server(server);
}
```

## Configuration (`ServerConfiguration`)

`ServerConfiguration` (`src/server.c3`) configures `start_the_server(ServerConfiguration* configuration, Router* router)`:

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `bind` | `String` | required | Listen address and port (for example `"127.0.0.1:8080"`, `":8080"`, or `"[::1]:8080"`). Must be non-empty. |
| `is_development` | `bool` | `false` | When `false`, stamps `strict-transport-security` automatically unless the handler already set it. Set `true` for local HTTP development. |
| `worker_count` | `int` | `24` | Number of worker threads (`< 1` falls back to `24`, clamped to `[1, 4096]`). Overridden by `HTTP_SERVER_WORKERS`. |
| `access_log_enabled` | `bool` | `false` | Emits one sanitized single-line access log record per request (`access request_id=... method=... path=... status=... duration_ms=...`) to stderr. |
| `handler_context` | `void*` | `null` | Opaque pointer passed as the third `context` argument to every `RouteHandler`. |
| `static_files` | `StaticFiles*` | `null` | Optional static file handler. Static serving is active only when non-null and the request path starts with its `url_prefix`. |
| `default_body_byte_limit` | `sz` | `0` (`1 MiB`) | Default request body size limit in bytes. `0` selects `1024 * 1024` (1 MiB). Clamped to `maximum_body_byte_limit` when both are non-zero. |
| `maximum_body_byte_limit` | `sz` | `0` (equals default) | Upper ceiling on request body size in bytes. `0` sets the maximum equal to the resolved default. |
| `body_limit_fn` | `BodyLimitFn` | `null` | Optional `fn sz(Request* request)` callback evaluated after parsing request headers. Its return value is clamped to `[0, maximum]`. |
| `cors` | `CorsPolicy` | closed | Cross-origin resource sharing policy applied to responses and preflight `OPTIONS` requests. |

### Body Size Limits

- When `body_limit_fn` is `null`, every request body is capped at the resolved `default_body_byte_limit` (1 MiB when `0`).
- When `body_limit_fn` is provided, the server uses `maximum_body_byte_limit` (or the default if `maximum_body_byte_limit == 0`) as the hard ceiling and clamps `body_limit_fn(request)` into `[0, ceiling]`.
- Bodies exceeding the limit fail before reading payload bytes with `413 Payload Too Large`.

## Handler Context & Routing

Route handlers use the signature:

```c3
alias RouteHandler = fn void(Request* request, HttpResponse* response, void* context);
```

When a route matches, the server invokes `handler_function(request, response, server.configuration.handler_context)`.

Routes are registered with `register_on_the_router(router, method, pattern, handler, rate_limiter)`. Named placeholders use `{name}` syntax (for example `"/v1/items/{id}"`). `{number}` segments parse strictly as signed 64-bit integers and return `400` on invalid integer syntax when matched. Routes with more literal segments take precedence over parameterized segments.

## Static Files (`url_prefix`)

Create a static handler with:

```c3
fn StaticFiles*? create_the_static_files(String url_prefix, String root)
```

- `url_prefix` must be non-empty and must both start and end with `'/'` (for example `"/static/"`, `"/assets/v1/"`, or `"/"`). Invalid prefixes fail with `STATIC_FILES_REFUSED`.
- `root` must remain non-empty after stripping trailing `'/'` characters (`"/"`, `"///"`, and `""` fail with `STATIC_FILES_REFUSED`).
- The server dispatches to static serving **only** when `configuration.static_files != null` and `request.target_path.starts_with(static_files.url_prefix)`.
- Only `GET` and `HEAD` are permitted under `url_prefix` (other methods receive `405` with `allow: GET,HEAD`).
- Path resolution rejects symlinks, leading-dot segments (`.` / `..` / dotfiles), `%`, `\`, control bytes, empty segments, and resolved paths whose length leaves fewer than 4 bytes under `1024` (preserving headroom for `.br` / `.gz` pre-compressed variants).
- Free with `dispose_the_static_files(static_files)`.

## CORS Policy (`CorsPolicy`)

`CorsPolicy` (`src/middleware.c3`) controls CORS headers:

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `allowed_origins` | `String[]` | empty (`{}`) | Exact allowed `Origin` values. Empty disables cross-origin access (preflight returns `403` with `vary: Origin`; normal responses omit `access-control-allow-origin`). |
| `allow_headers` | `String` | `""` (`"content-type,authorization,accept"`) | Value emitted for `access-control-allow-headers` on allowed preflights. |
| `expose_headers` | `String` | `""` (`"retry-after,x-request-id"`) | Value emitted for `access-control-expose-headers`. |
| `allow_credentials` | `bool` | `false` | When `true`, emits `access-control-allow-credentials: true`. |

## Environment Variables

- `HTTP_SERVER_WORKERS`: Integer `>= 1` overriding `ServerConfiguration.worker_count` (clamped to `[1, 4096]`).
- `HTTP_SERVER_TRUSTED_PROXIES`: Comma-separated list of IPv4/IPv6 addresses or CIDR blocks (up to `64` entries) trusted to supply `cf-connecting-ip` or `x-forwarded-for` when a `RateLimiter` has `trust_proxy = true` (or for `read_the_caller_address_of_the_request`). When unset/empty and `trust_proxy` is enabled, forwarded headers are accepted only from non-public peers (such as loopback or private networks) and never from public peers.

## JSON Responses & Neutral Error Body

- `@write_the_ok_json(response, value)` serializes `value` directly through `json_c3::to_json` with status `200` and `content-type: application/json`.
- Error writers (`write_error_to_the_response`, `write_the_invalid_error_to_the_response` 400, `write_the_forbidden_error_to_the_response` 403, `write_the_not_found_error_to_the_response` 404, `write_the_conflict_error_to_the_response` 409, `write_the_internal_error_to_the_response` 500, `write_the_service_unavailable_error_to_the_response` 503), unmatched routes (`404`: `{"error":"route not found."}`), missing static files (`404`: `{"error":"file not found."}`), and rate-limit refusals (`429`: `{"error":"Too many requests. Please wait a moment and try again."}`) render `ErrorBody` (`struct ErrorBody { String error; }`) through `json_c3` as `{"error":"<message>"}` with `content-type: application/json`.
- `write_the_unauthorized_error_to_the_response` (`401`) writes an empty body.
- `write_the_internal_error_to_the_response` (`500`) logs the detail string to stderr and emits `"An error occurred."` in the JSON body.

## Dependencies & Setup

Requires `c3c 0.8.x`, `json_c3.c3l` ([json_c3](https://github.com/enriquesouza/json_c3)), `moka_c3.c3l` ([moka_c3](https://github.com/enriquesouza/moka_c3)), and system `brotli` (linked via `moka_c3`):

- **macOS (Homebrew)**: `brew install brotli`
- **Ubuntu / Debian**: `sudo apt install libbrotli-dev`
- **Fedora / RHEL**: `sudo dnf install brotli-devel`

```bash
mkdir -p lib

git clone https://github.com/enriquesouza/json_c3 ../json_c3
(cd ../json_c3 && c3c build)
cp ../json_c3/build/json_c3.c3l lib/

git clone https://github.com/enriquesouza/moka_c3 ../moka_c3
(cd ../moka_c3 && c3c build)
cp ../moka_c3/build/moka_c3.c3l lib/
```

Note: on non-Apple-Silicon hosts, also check `linker-search-paths` in `moka_c3/project.json` when building your final executable against `brotlienc` / `brotlidec` (or provide system `-L` paths in your application's `project.json`).

## Supported Platforms

Supports **macOS** (`env::DARWIN`) and **Linux** (`env::LINUX`) using POSIX sockets, `poll`, and `writev`. Windows is not currently supported.

## Building, Testing, and Verification

```bash
c3c build
c3c test
c3c benchmark bench
```

Formal verification proofs and generated conformance vectors live in [`proofs/`](./proofs/README.md):

```bash
cd proofs && lake build && lake exe gen_vectors
```

## Benchmarks

Measured on Apple M3 Max (16 cores, macOS arm64), `c3c 0.8.6` (LLVM 23.1.2), `-O3` (`c3c benchmark bench --benchmark-csv-report`):

| Benchmark | Iterations | Avg Latency | StdDev | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `router_match_20_routes` | 100,000 | 32 ns | 19 ns | ~31.3M ops/s |
| `parse_http11_request_head` | 50,000 | 1.23 us | 532 ns | ~811k ops/s |
| `parse_http11_chunked_1kb` | 20,000 | 873 ns | 607 ns | ~1.15M ops/s |
| `rate_limiter_allow_check` | 50,000 | 46 ns | 50 ns | ~21.7M ops/s |
| `response_write_ok_json` | 50,000 | 1.36 us | 761 ns | ~735k ops/s |
| `loopback_http11_keepalive_100req` | 20 (x 100 req) | 8.35 ms / 100 req (~83.5 us/req) | 468.79 us | ~11,975 req/s |

*(Single-connection sequential HTTP/1.1 keep-alive loopback returning JSON `200 OK` over TCP.)*

## License

MIT — see [LICENSE](./LICENSE).

## Upgrading to 0.2.0

`0.2.0` removes application-specific coupling and makes `http_server_c3` a general-purpose HTTP library. Breaking changes from `0.1.x`:

1. **Removed `ApplicationState` and updated `start_the_server`**: `ApplicationState` was removed from `src/http_types.c3`. `start_the_server(ServerConfiguration* configuration, Router* router)` no longer takes an `ApplicationState*` argument. Move shared application dependencies into `ServerConfiguration.handler_context`, static files into `ServerConfiguration.static_files`, body limits into `default_body_byte_limit` / `maximum_body_byte_limit` / `body_limit_fn`, and CORS rules into `ServerConfiguration.cors`.
2. **`RouteHandler` signature**: `alias RouteHandler = fn void(Request* request, HttpResponse* response, void* context);` replaces `ApplicationState*` with `void* context`.
3. **Parameterized static files**: `create_the_static_files(String url_prefix, String root)` now takes both `url_prefix` (must start and end with `'/'`) and `root`, and returns `StaticFiles*?` (raising `STATIC_FILES_REFUSED` on invalid arguments). The hardcoded prefix constant and fixed route prefix were removed; static serving runs only when `configuration.static_files` is set.
4. **`CorsPolicy` configuration**: `write_the_cors_headers_to_the_response` now takes `CorsPolicy*` instead of `String[] allowed_origins`. Default `allow_headers` is `"content-type,authorization,accept"`, default `expose_headers` is `"retry-after,x-request-id"`, and `allow_credentials` defaults to `false`.
5. **Generic router parameters**: removed special-cased parameter name handling in `src/router.c3`; all `{name}` segments (aside from `{number}`) behave uniformly as generic path parameters.
6. **Configured body limits and reader callbacks**: removed hardcoded path-based body size tables and fixed limit constants; use `ServerConfiguration` (`default_body_byte_limit`, `maximum_body_byte_limit`, `body_limit_fn`) and `read_the_configured_request`. `ByteSourceFn` / `ByteSinkFn` now use `Duration` timeouts and C3 optionals (`sz?`) with `REQUEST_SOURCE_TIMED_OUT` / `REQUEST_SOURCE_FAILED` / `REQUEST_SINK_FAILED`.
7. **Neutral JSON and error contract**: removed the envelope wrapper module (`buffered_response.c3`), `write_the_ok_envelope`, `create_the_ok_envelope`, and envelope list-page builders in `pagination.c3` (leaving `keep_the_result_limit_within_range` with `Maybe{long}` and `check_if_there_are_more_results`). `@write_the_ok_json(response, value)` now serializes `value` directly, and error writers produce `{"error":"<message>"}` via `json_c3` (`401` keeps an empty body).
8. **Allocator and `Duration` API updates**: `create_the_request_id(Allocator)` and `write_the_access_log_line(Allocator, ..., NanoDuration, ...)` accept explicit `Allocator` and `NanoDuration` parameters. `HttpResponse.borrowed_body_bytes` and `ErrorModel.detail` use `Maybe{T}`.
9. **Environment variable names**: renamed the worker-count and trusted-proxy environment variables to `HTTP_SERVER_WORKERS` and `HTTP_SERVER_TRUSTED_PROXIES`.
10. **Dependency cleanup**: removed unused `sql_c3`, `pq`, and `sqlite3` dependencies and linker flags from `project.json`.
