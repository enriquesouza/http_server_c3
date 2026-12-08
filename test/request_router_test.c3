module foundation::http;

import std::core::mem;

fn void the_router_probe_handler(Request* request, HttpResponse* response, ApplicationState* application_state)
{
	(void)request;
	(void)response;
	(void)application_state;
}

fn Request* match_the_probe_target(Router* router, String target, RouteMatch* out_match)
{
	Request* request = mem::tnew(Request);
	*request = { .method = "GET", .http_version = "HTTP/1.1" };
	request.query = { .request = request };
	parse_the_request_target(request, target);
	find_the_route_for_the_request(router, request, out_match);
	return request;
}

fn void readsPathNumbersFromTheEnd() @test
{
	@pool()
	{
		Router* router = create_the_router();
		defer dispose_the_router(router);
		assert(register_on_the_router(router, "GET", "/{market}/api/listings/{number}", &the_router_probe_handler, null), "the tail-number route registers");
		assert(register_on_the_router(router, "GET", "/{market}/api/listings/{number}/availability", &the_router_probe_handler, null), "the inner-number route registers");

		RouteMatch match;
		Request* request = match_the_probe_target(router, "/br/api/listings/42", &match);
		assert(match.kind == RouteMatchKind.FOUND, "the tail route answers");
		long* number = path{long*}(request, "number");
		assert(number != null && *number == 42, "42 at the tail");
		assert(path{String}(request, "market") == "br", "the head segment rides its own slot");

		request = match_the_probe_target(router, "/br/api/listings/abc", &match);
		assert(match.kind == RouteMatchKind.FOUND, "a non-numeric tail still answers the route");
		assert(path{long*}(request, "number") == null, "the non-numeric tail refuses the number slot");

		request = match_the_probe_target(router, "/br/api/listings/-3", &match);
		number = path{long*}(request, "number");
		assert(number != null && *number == -3, "-3 parses (the signed int64 grammar)");

		request = match_the_probe_target(router, "/br/api/listings/", &match);
		assert(match.kind == RouteMatchKind.NOT_FOUND, "the trailing empty segment refuses");
		assert(path{long*}(request, "number") == null, "the refused match carries no number");

		request = match_the_probe_target(router, "/br/api/listings", &match);
		assert(match.kind == RouteMatchKind.NOT_FOUND, "the short path refuses");
		assert(path{long*}(request, "number") == null, "the refused short path carries no number");

		request = match_the_probe_target(router, "/br/api/listings/7/availability", &match);
		assert(match.kind == RouteMatchKind.FOUND, "the inner route answers");
		number = path{long*}(request, "number");
		assert(number != null && *number == 7, "7 one further in");
	};
}

fn void readsPathSegmentTexts() @test
{
	@pool()
	{
		Router* router = create_the_router();
		defer dispose_the_router(router);
		assert(register_on_the_router(router, "GET", "/{market}/api/listings/{name}", &the_router_probe_handler, null), "the text-slot route registers");
		assert(register_on_the_router(router, "GET", "/{market}/api/listings/{number}/depth", &the_router_probe_handler, null), "the depth route registers");

		RouteMatch match;
		Request* request = match_the_probe_target(router, "/br/api/listings/foto%20um.jpg", &match);
		assert(match.kind == RouteMatchKind.FOUND, "the tail segment answers");
		String segment_text = path{String}(request, "name");
		assert(segment_text.len == "foto%20um.jpg".len, "the byte count rides the slot");
		assert(segment_text.starts_with("foto"), "the raw percent-encoded name");

		request = match_the_probe_target(router, "/br/api/listings/42/depth", &match);
		assert(match.kind == RouteMatchKind.FOUND, "the depth route answers");
		segment_text = path{String}(request, "number");
		assert(segment_text.len == 2, "two bytes");
		assert(segment_text.starts_with("42"), "the 42 segment");

		request = match_the_probe_target(router, "/br/api/listings", &match);
		assert(match.kind == RouteMatchKind.NOT_FOUND, "past the head refuses");
		assert(path{String}(request, "name") == "", "the refused match answers empty");
	};
}

fn void readsNumbersOffTheRequest() @test
{
	@pool()
	{
		Router* router = create_the_router();
		defer dispose_the_router(router);
		assert(register_on_the_router(router, "GET", "/br/api/subscriptions/{number}", &the_router_probe_handler, null), "the subscription route registers");

		RouteMatch match;
		Request* request = match_the_probe_target(router, "/br/api/subscriptions/9", &match);
		assert(match.kind == RouteMatchKind.FOUND, "the subscription route answers");
		long* number = path{long*}(request, "number");
		assert(number != null && *number == 9, "the number slot lands 9");
		assert(path{String}(request, "absent") == "" && path{long*}(request, "absent") == null, "a name that is no slot answers absent");

		request = match_the_probe_target(router, "/br/api/subscriptions", &match);
		assert(match.kind == RouteMatchKind.NOT_FOUND, "past the head refuses");
		assert(path{long*}(request, "number") == null, "the refused path carries no number");
	};
}

fn void fill_the_query_request(Request* request, String query_string)
{
	request.method = "GET";
	request.target_path = "/br/api/listings/nearby";
	request.query_string = query_string;
	request.http_version = "HTTP/1.1";
	request.query = { .request = request };
}

fn void extractsSimpleValues() @test
{
	@pool()
	{
		Request request;
		fill_the_query_request(&request, "lat=-16.87&lng=-46.12&limit=5");

		assert(request.query.contains("limit"), "limit found");
		assert(request.query["limit"] == "5", "limit is 5");
		assert(request.query.contains("lat"), "lat found");
		assert(request.query["lat"] == "-16.87", "lat is -16.87");
		assert(request.query.contains("lng"), "lng found");
		assert(request.query["lng"] == "-46.12", "lng is -46.12");
		assert(!request.query.contains("absent"), "absent stays absent");
		assert(request.query["absent"] == "", "the absent value answers empty");
	};
}

fn void decodesPercentEscapesAndPlus() @test
{
	@pool()
	{
		Request request;
		fill_the_query_request(&request, "title=Sala%20Comercial+a+b&city=S%C3%A3o+Paulo");

		assert(request.query.contains("title"), "title found");
		assert(request.query["title"] == "Sala Comercial a b", "%20 and + both decode as spaces");
		assert(request.query.contains("city"), "city found");
		assert(request.query["city"] == "São Paulo", "%C3%A3 decodes to the UTF-8 ã");
	};
}

fn void parsesWholeNumbersStrictly() @test
{
	@pool()
	{
		Request good_request;
		fill_the_query_request(&good_request, "limit=5");
		long? good_number = query{long}(&good_request, "limit");
		assert(@ok(good_number) && good_number!! == 5, "5 parses");

		Request garbage_request;
		fill_the_query_request(&garbage_request, "limit=5x");
		long? garbage_number = query{long}(&garbage_request, "limit");
		assert(!@ok(garbage_number), "5x refuses (the strict whole-number grammar)");

		Request empty_value_request;
		fill_the_query_request(&empty_value_request, "limit=");
		long? empty_number = query{long}(&empty_value_request, "limit");
		assert(!@ok(empty_number), "the empty value refuses");

		Request absent_request;
		fill_the_query_request(&absent_request, "lat=-16.87");
		long? absent_number = query{long}(&absent_request, "limit");
		assert(!@ok(absent_number), "an absent parameter answers absent, leaving the caller's default");

		Request text_request;
		fill_the_query_request(&text_request, "limit=5");
		assert(query{String}(&text_request, "limit")!! == "5", "the raw text rides through the String door");
	};
}

fn void decodesOncePerRequest() @test
{
	@pool()
	{
		Request request;
		fill_the_query_request(&request, "lat=-16.87&lng=-46.12&limit=12&filters=a%2Cb&periods=x&sort=quality&page=1");

		assert(!request.decoded_query_pairs_are_ready, "the memo starts cold");
		assert(request.decoded_query_pairs.len == 0, "the memo starts empty");

		assert(request.query.contains("lat"), "lat found");
		assert(request.decoded_query_pairs_are_ready, "the memo warms on the first read");
		assert(request.decoded_query_pairs.len == 7, "seven pairs decoded");

		DecodedQueryPair[] stable_pair_list = request.decoded_query_pairs;

		assert(request.query["lng"] == "-46.12", "lng is -46.12");
		assert(request.query["limit"] == "12", "limit is 12");
		assert(request.query["filters"] == "a,b", "%2C decodes to the comma");
		assert(request.query["periods"] == "x", "periods is x");
		assert(request.query["sort"] == "quality", "sort is quality");
		assert(request.query["page"] == "1", "page is 1");

		assert(request.decoded_query_pairs_are_ready, "the memo stays warm");
		assert(request.decoded_query_pairs.ptr == stable_pair_list.ptr, "the pointer survived all seven reads");
		assert(request.decoded_query_pairs.len == stable_pair_list.len, "the length survived all seven reads");

		Request duplicate_request;
		fill_the_query_request(&duplicate_request, "lat=-16.87&lat=-99.99");
		assert(duplicate_query_probe(&duplicate_request), "the duplicated key reads the FIRST value");

		Request empty_request;
		fill_the_query_request(&empty_request, "");
		assert(!empty_request.query.contains("lat"), "the empty query answers absent");
		assert(empty_request.decoded_query_pairs_are_ready, "the empty query warms the memo too");
		assert(empty_request.decoded_query_pairs.len == 0, "the empty query decodes zero pairs");
	};
}

fn bool duplicate_query_probe(Request* request)
{
	return request.query["lat"] == "-16.87";
}

fn void headersCleanPairIsStoredAndSerialized() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		write_the_header_to_the_response(response, "x-request-id", "24cd659627602306000000000000001a");
		assert(!response.has_unwritable_header, "the clean pair does not latch");
		assert(response.header_pairs.len() == 1, "one header stored");
		String head_text = build_the_response_head(response, 0, true);
		assert(head_text.contains("x-request-id: 24cd659627602306000000000000001a\r\n"), "serialized byte for byte");
		dispose_the_response(response);
	};
}

fn void headersInjectedNameOrValueIsRefused() @test
{
	@pool()
	{
		String[3] injection_sample_texts = { "evil\r\nX-Injected: 1", "evil\nX-Injected: 1", "evil\rX-Injected: 1" };
		foreach (injection_sample_text : injection_sample_texts)
		{
			HttpResponse* response = create_the_response();
			write_the_header_to_the_response(response, "x-test", injection_sample_text);
			assert(response.has_unwritable_header, "the injected value latches");
			assert(response.header_pairs.len() == 0, "nothing stored");
			dispose_the_response(response);

			response = create_the_response();
			write_the_header_to_the_response(response, injection_sample_text, "value");
			assert(response.has_unwritable_header, "the injected name latches");
			assert(response.header_pairs.len() == 0, "nothing stored");
			dispose_the_response(response);
		}
	};
}

fn void headersRefusalLatchesAgainstLaterWrites() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		write_the_header_to_the_response(response, "x-test", "bad\r\nX-Injected: 1");
		assert(response.has_unwritable_header, "the refusal latches");
		write_the_header_to_the_response(response, "content-type", "application/json");
		assert(response.has_unwritable_header, "the latch survives later writes");
		assert(response.header_pairs.len() == 1, "the clean header itself is stored");
		dispose_the_response(response);
	};
}

fn void headersCleanValuesTheServerWritesAreNotRefused() @test
{
	@pool()
	{
		String[6] clean_value_texts = {
			"auth=abc.def.ghi; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure",
			"GET, POST, PUT, PATCH, DELETE, OPTIONS, QUERY",
			"default-src 'none'; frame-ancestors 'none'; base-uri 'none'",
			"public, max-age=31536000, immutable",
			"attachments; filename=\"relatorio-financeiro.csv\"",
			"42",
		};
		foreach (clean_value_text : clean_value_texts)
		{
			HttpResponse* response = create_the_response();
			write_the_header_to_the_response(response, "x-clean", clean_value_text);
			assert(!response.has_unwritable_header, "no false positive");
			assert(response.header_pairs.len() == 1, "the clean value is stored");
			dispose_the_response(response);
		}
	};
}
