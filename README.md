# http_server_c3

A hardened HTTP/1.1 server library for [C3](https://c3-lang.org) (`0.8.x`) with per-request arena allocation, strict framing validation, parameterized routing, static file serving, CORS policy enforcement, sliding-window IP rate limiting, login throttling, Brotli content negotiation, and Lean 4 formal proofs ([`proofs/`](./proofs/README.md)).

- **Per-request arena**: Worker threads lend a single request-scoped arena (`request.arena`) cleared automatically when the request completes.
- **Strict HTTP/1.1 framing**: Rejects malformed request targets, header injection, ambiguous `Content-Length`/`Transfer-Encoding`, and oversized bodies before reading payload bytes.
- **Dependency injection (`0.3.x`)**: Compose services behind C3 `interface` ports in `main()`, register them with `router.provide(&product_service)` / `router.provide(&auth_service)`, and retrieve them cleanly inside handlers via `http::state{T}(request)` — zero `void*`, zero casts, 2-argument handlers.
- **Idiomatic `List{String}` CORS & flexible config**: Use `config.cors.allow_origin("https://example.com")` (backed by `List{String}`), plus configurable body limits, static URL prefixes, and JSON via `json_c3`.
- **Supported platforms**: **macOS** (`env::DARWIN`) and **Linux** (`env::LINUX`) using POSIX sockets, `poll`, and `writev` (Windows is not supported).

---

## Download & Install

### 1. System Dependency (`brotli`)

`http_server_c3` uses `moka_c3` for pre-compressed cached bodies and ephemeral Brotli compression:

- **macOS (Homebrew)**: `brew install brotli`
- **Ubuntu / Debian**: `sudo apt install libbrotli-dev`
- **Fedora / RHEL**: `sudo dnf install brotli-devel`

### 2. Option A — Add to your C3 project (prebuilt `.c3l` packages)

Download [`http_server_c3.c3l`](https://github.com/enriquesouza/http_server_c3/releases/download/v0.3.1/http_server_c3.c3l), [`json_c3.c3l`](https://github.com/enriquesouza/json_c3/releases/download/v0.1.0/json_c3.c3l), and [`moka_c3.c3l`](https://github.com/enriquesouza/moka_c3/releases/download/v0.1.0/moka_c3.c3l) into your project's `lib/` folder:

```bash
mkdir -p lib
curl -fSL https://github.com/enriquesouza/http_server_c3/releases/download/v0.3.1/http_server_c3.c3l -o lib/http_server_c3.c3l
curl -fSL https://github.com/enriquesouza/json_c3/releases/download/v0.1.0/json_c3.c3l -o lib/json_c3.c3l
curl -fSL https://github.com/enriquesouza/moka_c3/releases/download/v0.1.0/moka_c3.c3l -o lib/moka_c3.c3l
```

Register the libraries and Brotli linkage in your `project.json`:

```json
{
  "dependency-search-paths": [ "lib" ],
  "dependencies": [ "http_server_c3", "json_c3", "moka_c3" ],
  "linked-libraries": [ "brotlienc", "brotlidec" ],
  "linker-search-paths": [ "/opt/homebrew/opt/brotli/lib" ],
  "link-args": [ "-Wl,-rpath,/opt/homebrew/opt/brotli/lib" ]
}
```

> On macOS Intel use `/usr/local/opt/brotli/lib`. On Linux, Brotli is normally in standard system library directories so `linker-search-paths` and `link-args` can be omitted.

### 2. Option B — Build from source

```bash
git clone https://github.com/enriquesouza/http_server_c3
cd http_server_c3
mkdir -p lib

curl -fSL https://github.com/enriquesouza/json_c3/releases/download/v0.1.0/json_c3.c3l -o lib/json_c3.c3l
curl -fSL https://github.com/enriquesouza/moka_c3/releases/download/v0.1.0/moka_c3.c3l -o lib/moka_c3.c3l

c3c build
c3c test
c3c benchmark bench
```

---

## Quick Start

A typical service layers handlers -> domain service -> repository `interface` -> adapter, assembling concrete dependencies once at startup (`main`) and injecting each service into the router with `router.provide(...)`:

```c3
module shop_api;

import std::collections::list;
import std::thread;
import foundation::http;

struct Product
{
	long id;
	String name;
	long price_cents;
}

excuse PRODUCT_NOT_FOUND;

// 1. Port: storage contract used by ProductService (no SQL or HTTP details here)
interface ProductRepository
{
	fn Product? find_by_id(Allocator arena, long id);
	fn Product? create(Allocator arena, String name, long price_cents);
	fn List{Product}? list(Allocator arena, long limit);
}

// 2. Service: depends only on the interface
struct ProductService
{
	ProductRepository repo;
}

fn Product? ProductService.get(&self, Allocator arena, long id)
{
	return self.repo.find_by_id(arena, id);
}

fn Product? ProductService.create(&self, Allocator arena, String name, long price_cents)
{
	return self.repo.create(arena, name, price_cents);
}

fn List{Product}? ProductService.list(&self, Allocator arena, long limit)
{
	return self.repo.list(arena, limit);
}

// 3. Adapter: thread-safe in-memory repository (swap for SqlProductRepository in Example 2)
struct InMemoryProductRepository (ProductRepository)
{
	Mutex lock;
	List{Product} rows;
	long next_id;
}

fn void InMemoryProductRepository.init(&self)
{
	(void)self.lock.init();
	self.rows.init(mem);
	self.next_id = 1;
}

fn void InMemoryProductRepository.free(&self)
{
	foreach (row : self.rows.array_view())
	{
		row.name.free(mem);
	}
	self.rows.free();
	self.lock.destroy();
}

fn Product? InMemoryProductRepository.find_by_id(&self, Allocator arena, long id) @dynamic
{
	self.lock.lock();
	defer self.lock.unlock();
	foreach (row : self.rows.array_view())
	{
		if (row.id == id)
		{
			return {
				.id = row.id,
				.name = row.name.copy(arena),
				.price_cents = row.price_cents,
			};
		}
	}
	return PRODUCT_NOT_FOUND~;
}

fn Product? InMemoryProductRepository.create(&self, Allocator arena, String name, long price_cents) @dynamic
{
	self.lock.lock();
	defer self.lock.unlock();
	Product stored = {
		.id = self.next_id,
		.name = name.copy(mem),
		.price_cents = price_cents,
	};
	self.next_id = self.next_id + 1;
	self.rows.push(stored);
	return {
		.id = stored.id,
		.name = stored.name.copy(arena),
		.price_cents = stored.price_cents,
	};
}

fn List{Product}? InMemoryProductRepository.list(&self, Allocator arena, long limit) @dynamic
{
	self.lock.lock();
	defer self.lock.unlock();
	List{Product} out;
	out.init(arena);
	foreach (row : self.rows.array_view())
	{
		if ((long)out.len() >= limit)
		{
			break;
		}
		out.push({
			.id = row.id,
			.name = row.name.copy(arena),
			.price_cents = row.price_cents,
		});
	}
	return out;
}

// 4. Handler: resolves the service from request, passes request.arena down, writes JSON
fn void get_product(Request* request, HttpResponse* response)
{
	ProductService* products = http::state{ProductService}(request);
	long* id_ptr = http::path{long*}(request, "number");
	if (products == null || id_ptr == null)
	{
		http::write_the_not_found_error_to_the_response(response, "product");
		return;
	}
	if (try product = products.get(request.arena, *id_ptr))
	{
		http::@write_the_ok_json(response, product);
		return;
	}
	http::write_the_not_found_error_to_the_response(response, "product");
}

// 5. Composition root: assemble repository -> service -> router -> server
fn void main()
{
	InMemoryProductRepository repo;
	repo.init();
	defer repo.free();
	(void)repo.create(tmem, "Mechanical Keyboard", 14900);

	ProductService product_service = { .repo = &repo };

	Router* router = http::create_the_router();
	defer http::dispose_the_router(router);
	router.provide(&product_service);
	http::register_on_the_router(router, "GET", "/v1/products/{number}", &get_product, null);

	StaticFiles* static_files = http::create_the_static_files("/static/", "./public") ?? null;
	defer http::dispose_the_static_files(static_files);

	ServerConfiguration config = {
		.bind = "127.0.0.1:8080",
		.is_development = true,
		.worker_count = 8,
		.access_log_enabled = true,
		.static_files = static_files,
		.default_body_byte_limit = 256 * 1024,
		.maximum_body_byte_limit = 4 * 1024 * 1024,
	};
	config.cors.allow_origin("https://app.example.com");
	defer config.cors.free();

	Server* server = http::start_the_server(&config, router);
	if (server == null)
	{
		return;
	}
	http::wait_for_the_termination_signal();
	http::stop_the_server(server);
}
```

---

## Implementation Examples

### 1. CRUD Handlers, JSON Validation & Paginated Lists (`POST /v1/products`, `GET /v1/products`)

Handlers extract `ProductService*` via `http::state{ProductService}(request)`, bind JSON request payloads via `http::@read_the_json_body`, read typed query parameters via `http::query{T}`, and return `List{Product}` responses allocated directly in `request.arena`:

```c3
import json_c3;

struct CreateProductInput
{
	String name;
	long price_cents;
}

struct ProductListResponse
{
	List{Product} items;
}

fn void create_product(Request* request, HttpResponse* response)
{
	ProductService* products = http::state{ProductService}(request);
	if (products == null)
	{
		http::write_the_internal_error_to_the_response(response, "product service missing");
		return;
	}

	CreateProductInput input;
	http::@read_the_json_body(request, response, input);

	if (input.name.len == 0 || input.price_cents <= 0)
	{
		http::write_the_invalid_error_to_the_response(response, "name and positive price_cents are required.");
		return;
	}

	Product? created = products.create(request.arena, input.name, input.price_cents);
	if (catch created)
	{
		http::write_the_internal_error_to_the_response(response, "failed to store product");
		return;
	}

	http::write_json_to_the_response(response, 201, json_c3::to_json{Product}(&created));
}

fn void list_products(Request* request, HttpResponse* response)
{
	ProductService* products = http::state{ProductService}(request);
	if (products == null)
	{
		http::write_the_internal_error_to_the_response(response, "product service missing");
		return;
	}

	long limit = http::query{long}(request, "limit") ?? 20;
	if (limit < 1 || limit > 100)
	{
		limit = 20;
	}

	List{Product}? rows = products.list(request.arena, limit);
	if (catch rows)
	{
		http::write_the_internal_error_to_the_response(response, "failed to list products");
		return;
	}

	ProductListResponse page = { .items = rows };
	http::@write_the_ok_json(response, page);
}
```

### 2. Swapping in a Real Database Repository (`sql_c3` PostgreSQL / SQLite)

Because `ProductService` and the HTTP handlers depend only on `ProductRepository`, switching from in-memory storage to [`sql_c3`](https://github.com/enriquesouza/sql_c3) touches only a new repository adapter and `main()`:

```c3
import sql;
import std::time;

struct SqlProductRepository (ProductRepository)
{
	sql::Pool* pool;
}

fn Product? SqlProductRepository.find_by_id(&self, Allocator arena, long id) @dynamic
{
	if (try row = sql::pool_query_row_in{Product}(
		arena,
		self.pool,
		"SELECT id, name, price_cents FROM products WHERE id = $1",
		id
	))
	{
		return row;
	}
	return PRODUCT_NOT_FOUND~;
}

fn Product? SqlProductRepository.create(&self, Allocator arena, String name, long price_cents) @dynamic
{
	return sql::pool_query_row_in{Product}(
		arena,
		self.pool,
		"INSERT INTO products (name, price_cents) VALUES ($1, $2) RETURNING id, name, price_cents",
		name,
		price_cents
	);
}

fn List{Product}? SqlProductRepository.list(&self, Allocator arena, long limit) @dynamic
{
	return sql::pool_query_rows_in{Product}(
		arena,
		self.pool,
		"SELECT id, name, price_cents FROM products ORDER BY id ASC LIMIT $1",
		limit
	);
}

// In main(), replace InMemoryProductRepository with SqlProductRepository:
// (Use `?` placeholders when connecting to SQLite or MySQL.)
fn void configure_sql_dependencies(Router* router, String postgres_url)
{
	sql::Pool*? made = sql::create_pool_with_wait("postgres", postgres_url, 16, 1000 * time::MS, 30 * time::SEC);
	if (catch made)
	{
		return;
	}
	sql::Pool* pool = made;

	SqlProductRepository* repo = mem::new(SqlProductRepository, { .pool = pool });
	ProductService* product_service = mem::new(ProductService, { .repo = repo });
	router.provide(product_service);
}
```

### 3. Multiple Injected Services: Auth Service, Rate Limiting & Login Throttling (`POST /v1/login`)

Register multiple services on the same `Router`. Here an `AuthService` is injected alongside `ProductService`, combined with per-route IP rate limiting, brute-force login throttling, and per-route request body caps:

```c3
struct LoginRequest
{
	String email;
	String password;
}

struct LoginResponse
{
	String access_token;
}

excuse INVALID_CREDENTIALS;

// Plug in auth_c3 (Argon2/PBKDF2 verification + signed tokens) behind this interface.
interface Authenticator
{
	fn String? sign_in(Allocator arena, String email, String password);
}

struct AuthService
{
	Authenticator authenticator;
}

fn void handle_login(Request* request, HttpResponse* response)
{
	AuthService* auth = http::state{AuthService}(request);
	if (auth == null)
	{
		http::write_the_internal_error_to_the_response(response, "auth service missing");
		return;
	}

	LoginRequest input;
	http::@read_the_json_body(request, response, input);

	if (input.email.len == 0 || input.password.len == 0)
	{
		http::write_the_invalid_error_to_the_response(response, "email and password are required.");
		return;
	}

	String caller_ip = http::read_the_caller_address_of_the_request(request);
	long retry_after_seconds = 0;
	if (http::check_if_the_login_is_throttled(caller_ip, input.email, &retry_after_seconds))
	{
		http::write_the_header_to_the_response(response, "retry-after", string::tformat("%d", retry_after_seconds));
		http::write_json_to_the_response(response, 429, `{"error":"Too many login attempts. Please try again later."}`);
		return;
	}

	if (try token = auth.authenticator.sign_in(request.arena, input.email, input.password))
	{
		http::clear_the_login_failures(caller_ip, input.email);
		LoginResponse ok = { .access_token = token };
		http::@write_the_ok_json(response, ok);
		return;
	}

	http::save_the_login_failure(caller_ip, input.email);
	http::write_the_unauthorized_error_to_the_response(response);
}

fn sz select_body_limit(Request* request)
{
	if (request.target_path.starts_with("/v1/uploads"))
	{
		return 8 * 1024 * 1024;
	}
	return 128 * 1024;
}

fn void configure_auth_routes(Router* router, ServerConfiguration* config, AuthService* auth_service)
{
	(void)http::start_the_login_throttle_table();
	router.provide(auth_service);

	RateLimiter* auth_limiter = http::create_the_rate_limiter(30, false);
	http::register_on_the_router(router, "POST", "/v1/login", &handle_login, auth_limiter);

	config.default_body_byte_limit = 128 * 1024;
	config.maximum_body_byte_limit = 8 * 1024 * 1024;
	config.body_limit_fn = &select_body_limit;
}
```

### 4. Read-Through Cached Service with `moka_c3` (`CatalogService` + `GET /v1/catalog`)

Wrap `ProductRepository` and `CacheEngine*` in a dedicated `CatalogService`. On a cache miss, `moka` invokes the fill callback once (coalescing concurrent misses); on hits, `http_server_c3` streams pre-compressed `.brotli` bytes automatically when the client sends `Accept-Encoding: br`:

```c3
import moka;

struct CatalogService
{
	ProductRepository repo;
	CacheEngine* cache;
}

fn String render_catalog_json(void* ctx)
{
	CatalogService* catalog = (CatalogService*)ctx;
	if (catalog == null)
	{
		return "";
	}
	List{Product}? items = catalog.repo.list(tmem, 50);
	if (catch items)
	{
		return "";
	}
	ProductListResponse payload = { .items = items };
	return json_c3::to_json{ProductListResponse}(&payload);
}

fn void setup_cached_routes(Router* router, CatalogService* catalog_service)
{
	router.provide(catalog_service);
	http::register_on_the_router(router, "GET", "/v1/catalog", &get_cached_catalog, null);
}

fn void get_cached_catalog(Request* request, HttpResponse* response)
{
	CatalogService* catalog = http::state{CatalogService}(request);
	if (catalog == null || catalog.cache == null)
	{
		http::write_the_internal_error_to_the_response(response, "catalog cache unavailable");
		return;
	}
	CachedBody* body = moka::get_or_fill_the_cache(catalog.cache, "catalog:v1", &render_catalog_json, catalog);
	if (body == null)
	{
		http::write_the_internal_error_to_the_response(response, "cache fill failed");
		return;
	}
	http::respond_with_the_rendered_body(response, body.raw, body);
	response.release_the_cached_body = &moka::release_the_cache_body;
}
```

### 5. Unit-Testing Handlers with Swapped DI (Zero Database, Zero Sockets)

Because dependencies travel through `router.provide(...)` and `ProductRepository`, handler tests can inject `InMemoryProductRepository` and execute handlers directly without PostgreSQL or TCP sockets:

```c3
fn void get_product_returns_json_from_injected_service() @test
{
	@pool()
	{
		InMemoryProductRepository repo;
		repo.init();
		defer repo.free();
		(void)repo.create(tmem, "Ergonomic Mouse", 7900);

		ProductService products = { .repo = &repo };

		Router* router = http::create_the_router();
		defer http::dispose_the_router(router);
		router.provide(&products);
		assert(http::register_on_the_router(router, "GET", "/v1/products/{number}", &get_product, null));

		Request req = { .method = "GET", .http_version = HttpVersion.HTTP_1_1, .arena = tmem };
		assert(http::parse_the_request_target(&req, "/v1/products/1"));
		RouteMatch match;
		assert(http::find_the_route_for_the_request(router, &req, &match) != null);

		HttpResponse* resp = http::create_the_response();
		defer http::dispose_the_response(resp);
		get_product(&req, resp);

		assert(resp.status == 200);
		assert((String)http::read_the_body_bytes_of_the_response(resp) == `{"id":1,"name":"Ergonomic Mouse","price_cents":7900}`);
	};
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
| `static_files` | `StaticFiles*` | `null` | Optional static file handler. Static serving is active only when non-null and the request path starts with its `url_prefix`. |
| `default_body_byte_limit` | `sz` | `0` (`1 MiB`) | Default request body size limit in bytes. `0` selects `1024 * 1024` (1 MiB). Clamped to `maximum_body_byte_limit` when both are non-zero. |
| `maximum_body_byte_limit` | `sz` | `0` (equals default) | Upper ceiling on request body size in bytes. `0` sets the maximum equal to the resolved default. |
| `body_limit_fn` | `BodyLimitFn` | `null` | Optional `fn sz(Request* request)` callback evaluated after parsing request headers. Its return value is clamped to `[0, maximum]`. |
| `cors` | `CorsPolicy` | closed | Cross-origin resource sharing policy applied to responses and preflight `OPTIONS` requests. |

### Body Size Limits

- When `body_limit_fn` is `null`, every request body is capped at the resolved `default_body_byte_limit` (1 MiB when `0`).
- When `body_limit_fn` is provided, the server uses `maximum_body_byte_limit` (or the default if `maximum_body_byte_limit == 0`) as the hard ceiling and clamps `body_limit_fn(request)` into `[0, ceiling]`.
- Bodies exceeding the limit fail before reading payload bytes with `413 Payload Too Large`.

## Routing & Dependency Injection

Route handlers take two arguments:

```c3
alias RouteHandler = fn void(Request* request, HttpResponse* response);
```

Compose your services behind C3 `interface` ports in `main()`, attach each service once with `router.provide(&service)` (or `http::provide_on_the_router(router, &service)`), and resolve it safely inside any handler via `http::state{Service}(request)` (returns `Service*`, or `null` if not provided):

- **Multiple services**: Register distinct service types independently on the same `Router` (for example `&product_service`, `&auth_service`, `&catalog_service`). Structs containing C3 `interface`s, `sql::Pool*`, `moka::CacheEngine*`, `Mutex`, or function pointers work natively.
- **Adapter replacement & testing**: Calling `router.provide(...)` again with an already-registered type replaces the previous entry cleanly — useful for swapping real database repositories with in-memory fakes in unit tests.
- **Route patterns**: Register routes with `http::register_on_the_router(router, method, pattern, handler, rate_limiter)`. Named placeholders use `{name}` syntax (for example `"/v1/products/{number}"`). `{number}` segments parse strictly as signed 64-bit integers and return `400` on invalid integer syntax when matched. Routes with more literal segments take precedence over parameterized segments.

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

`CorsPolicy` (`src/middleware.c3`) controls CORS headers and backs `allowed_origins` with a `List{String}`. Use `policy.allow_origin("https://example.com")` (or populate `policy.allowed_origins` directly) and call `policy.free()` when done:

| Field | Type | Default | Description |
| --- | --- | --- | --- |
| `allowed_origins` | `List{String}` | empty | Exact allowed `Origin` values. Empty disables cross-origin access (preflight returns `403` with `vary: Origin`; normal responses omit `access-control-allow-origin`). |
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

## Formal Verification

643 public (848 total) Lean 4 theorems and **7,896 conformance vectors** covering HTTP tokens, target parsing, route matching, static path traversal safety, Content-Encoding negotiation, CIDR/proxy resolution, sliding rate windows, and request/response head framing live in [`proofs/`](./proofs/README.md):

```bash
cd proofs && lake build && lake exe gen_vectors
```

## Benchmarks

Measured on Apple M3 Max (16 cores, macOS arm64), `c3c 0.8.6` (LLVM 23.1.2), `-O3` (`c3c benchmark bench --benchmark-csv-report`):

| Benchmark | Iterations | Avg Latency | StdDev | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `router_match_20_routes` | 100,000 | 32 ns | 63 ns | ~31.3M ops/s |
| `parse_http11_request_head` | 50,000 | 1.21 us | 465 ns | ~824k ops/s |
| `parse_http11_chunked_1kb` | 20,000 | 815 ns | 363 ns | ~1.23M ops/s |
| `rate_limiter_allow_check` | 50,000 | 39 ns | 12 ns | ~25.6M ops/s |
| `response_write_ok_json` | 50,000 | 1.32 us | 2.01 us | ~758k ops/s |
| `loopback_http11_keepalive_100req` | 20 (x 100 req) | 6.93 ms / 100 req (~69.3 us/req) | 1.08 ms | ~14,422 req/s |

*(Single-connection sequential HTTP/1.1 keep-alive loopback returning JSON `200 OK` over TCP.)*

## License

MIT — see [LICENSE](./LICENSE).

## Upgrading to 0.3.0

`0.3.0` removes `void*` handler plumbing and raw fixed-array slices in favor of idiomatic C3 typed dependency injection and `List{String}`:

1. **2-argument `RouteHandler` & typed `router.provide(...)`**: `RouteHandler` is now `fn void(Request* request, HttpResponse* response)`. `ServerConfiguration.handler_context` was removed. Register dependencies with `router.provide(&state)` (supports multiple types on the same router) and read them with `MyState* st = http::state{MyState}(request);`.
2. **`List{String}` in `CorsPolicy`**: `CorsPolicy.allowed_origins` changed from `String[]` to `List{String}`. Use `config.cors.allow_origin("https://example.com")` (or assign a `List{String}`) and call `config.cors.free()` on shutdown.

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
