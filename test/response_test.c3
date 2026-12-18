module foundation::http;

fn void buildsAndDisposesOneResponse() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		assert(response != null, "the response builds");
		assert(response.status == 0, "the status starts zeroed");
		assert(response.header_pairs.len() == 0, "the header list starts empty");
		dispose_the_response(response);
		dispose_the_response(response);
		dispose_the_response(null);
	};
}

fn void writesTheNeutralErrorResponses() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();

		write_the_invalid_error_to_the_response(response, "the request is wrong");
		assert(response.status == 400, "the invalid refusal answers 400");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"error\":\"the request is wrong\"}", "the invalid message rides the neutral json error body");

		response.status = 0;
		write_the_conflict_error_to_the_response(response, "the item already exists");
		assert(response.status == 409, "the conflict refusal answers 409");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"error\":\"the item already exists\"}", "the conflict message rides the neutral json error body");

		response.status = 0;
		write_the_forbidden_error_to_the_response(response, "Access denied.");
		assert(response.status == 403, "the forbidden refusal answers 403");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"error\":\"Access denied.\"}", "the forbidden reason rides the neutral json error body");

		response.status = 0;
		write_the_not_found_error_to_the_response(response, "Item");
		assert(response.status == 404, "the not-found refusal answers 404");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"error\":\"Item not found.\"}", "the entity name rides the neutral json error body");

		response.status = 0;
		write_the_internal_error_to_the_response(response, "the story failed");
		assert(response.status == 500, "the internal refusal answers 500");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"error\":\"An error occurred.\"}", "the public message only, no detail leak");

		response.status = 0;
		write_the_service_unavailable_error_to_the_response(response, "Try again shortly.");
		assert(response.status == 503, "the unavailable refusal answers 503");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"error\":\"Try again shortly.\"}", "the unavailable message rides the neutral json error body");

		response.status = 0;
		write_the_unauthorized_error_to_the_response(response);
		assert(response.status == 401, "the unauthorized refusal answers 401");
		assert(read_the_body_bytes_of_the_response(response).len == 0, "the 401 refusal carries no body");
		dispose_the_response(response);
	};
}

fn String render_the_configured_error_for_the_test(String message)
{
    return message;
}

fn void theConfiguredErrorRendererIsUsed() @test
{
    @pool()
    {
        HttpResponse* response = create_the_response();
        response.error_renderer = &render_the_configured_error_for_the_test;
        write_the_invalid_error_to_the_response(response, "configured message");
        assert(response.status == 400, "the configured renderer keeps the status");
        assert(((String)read_the_body_bytes_of_the_response(response)) == "configured message", "the configured renderer replaces the neutral body");
        dispose_the_response(response);
    };
}

fn void writesPlainAndRawJsonBodies() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();

		write_the_plain_json_to_the_response(response, 201, "{\"id\":7}");
		assert(response.status == 201, "the status rides");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"id\":7}", "the body lands byte for byte");
		assert(response.header_pairs.array_view()[0].header_value == "application/json", "the plain-json content type carries no charset");
		assert(response.header_pairs.len() == 1, "no vary header rides the plain-json write");

		response.status = 0;
		write_json_to_the_response(response, 200, "{\"id\":7}");
		assert(response.status == 200, "the status rides");
		assert(((String)read_the_body_bytes_of_the_response(response)) == "{\"id\":7}", "the same bytes ride the json_bytes type");
		assert(response.header_pairs.len() == 3, "the json_bytes write stamps content type and vary");
		assert(response.header_pairs.array_view()[2].header_value == "Accept-Encoding", "the vary names accept-encoding");
		dispose_the_response(response);
	};
}

fn void latchesUnwritableHeaders() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();

		write_the_header_to_the_response(response, "x-good", "fine");
		write_the_header_to_the_response(response, "x-bad", "one\r\nSet-Cookie: hostile");
		assert(response.has_unwritable_header, "the injected value latches");

		HttpResponse* clean_response = create_the_response();
		write_the_header_to_the_response(clean_response, "cache-control", "private, no-store");
		assert(!clean_response.has_unwritable_header, "the clean pair keeps the flag down");
		dispose_the_response(response);
		dispose_the_response(clean_response);
	};
}
