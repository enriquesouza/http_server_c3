module foundation::http;

import std::core::mem;

fn void probe_handler(Request* request, HttpResponse* response, void* context)
{
	(void)request;
	(void)response;
	(void)context;
}

fn void registersAndMatchesTheRoute() @test
{
	@pool()
	{
		Router* router = create_the_router();
		defer dispose_the_router(router);
		assert(register_on_the_router(router, "GET", "/{tenant}/v1/items/{number}/detail", &probe_handler, null), "the route registers");
		Request* request = mem::tnew(Request);
		*request = { .method = "GET", .http_version = HttpVersion.HTTP_1_1 };
		assert(parse_the_request_target(request, "/acme/v1/items/42/detail"), "the target parses");
		RouteMatch match;
		assert(find_the_route_for_the_request(router, request, &match) != null, "the route matches");
		assert(path{String}(request, "tenant") == "acme", "the tenant route value answers");
		long* number = path{long*}(request, "number");
		assert(number != null && *number == 42, "the number route value parses");
		assert(path{String}(request, "missing") == "", "an absent route value answers empty");
	};
}

fn void theQueryCollectionAnswersPresenceAndNumbers() @test
{
	@pool()
	{
		Request* request = mem::tnew(Request);
		*request = { .method = "GET", .http_version = HttpVersion.HTTP_1_1 };
		request.query = { .request = request };
		request.query_string = "x=-10.5&limit=5";
		assert(request.query.contains("x"), "the present key answers");
		assert(!request.query.contains("y"), "the absent key refuses");
		assert((request.query["limit"].to_long() ?? -1) == 5, "the whole number parses");
		assert(path{String}(request, "missing") == "", "an absent route value answers empty");
	};
}

fn void theHeaderRefusalLatches() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		write_the_header_to_the_response(response, "x-test", "bad\r\nX-Injected: 1");
		assert(response.has_unwritable_header, "the injected value latches");
		write_the_header_to_the_response(response, "content-type", "application/json");
		assert(response.has_unwritable_header, "the latch survives later writes");
		assert(response.header_pairs.len() == 1, "the clean header itself is stored");
		dispose_the_response(response);
	};
}
