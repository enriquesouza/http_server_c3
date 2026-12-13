module http_server;

// response_test.c3 — the regression suite for response building and header validation.
//
// Status + content type + body bytes in one call, with sticky-refusal
// guarding against CR/LF/NUL injection on headers.
//
// Each case opens an ambient @pool() so response buffers and header copies
// are released when the test scope exits.

fn void buildsAndDisposesOneResponse() @test
{
    @pool()
    {
        HttpResponse* response = createTheResponse();
        assert(response != null, "the response builds");
        assert(response.statusNumber == 0, "the status starts zeroed");
        assert(response.headerPairs.len() == 0, "the header list starts empty");

        // Disposing twice is the null-safe law of the disposer.
        disposeTheResponse(response);
        disposeTheResponse(response);
        disposeTheResponse(null);
    };
}

fn void writesTheNeutralErrorResponses() @test
{
    @pool()
    {
        HttpResponse* response = createTheResponse();

        // Each error response answers its status with the neutral JSON body
        // {"error":"<message>"}.
        writeTheInvalidErrorToTheResponse(response, "the request is wrong");
        assert(response.statusNumber == 400, "the invalid refusal answers 400");
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"error\":\"the request is wrong\"}", "the message rides the body");

        response.statusNumber = 0;
        writeTheConflictErrorToTheResponse(response, "the item already exists");
        assert(response.statusNumber == 409, "the conflict refusal answers 409");
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"error\":\"the item already exists\"}", "the message rides the body");

        response.statusNumber = 0;
        writeTheForbiddenErrorToTheResponse(response, "Access denied.");
        assert(response.statusNumber == 403, "the forbidden refusal answers 403");
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"error\":\"Access denied.\"}", "the reason rides the body");

        response.statusNumber = 0;
        writeTheNotFoundErrorToTheResponse(response, "Item");
        assert(response.statusNumber == 404, "the not-found refusal answers 404");
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"error\":\"Item not found.\"}", "the entity name rides the body");

        response.statusNumber = 0;
        writeTheInternalErrorToTheResponse(response, "the story failed");
        assert(response.statusNumber == 500, "the internal refusal answers 500");
        // The reason rides the LOG (writeTheInternalErrorToTheResponse logs
        // it), never the response — the body carries the public message
        // "An error occurred." so internal detail never leaks.
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"error\":\"An error occurred.\"}", "the public message only, no detail leak");

        // The unauthorized refusal is the BODYLESS 401.
        response.statusNumber = 0;
        writeTheUnauthorizedErrorToTheResponse(response);
        assert(response.statusNumber == 401, "the unauthorized refusal answers 401");
        assert(readTheBodyBytesOfTheResponse(response).len == 0, "the 401 refusal carries no body");
        disposeTheResponse(response);
    };
}

fn void writesPlainAndRawJsonBodies() @test
{
    @pool()
    {
        HttpResponse* response = createTheResponse();

        // The plain-json writer: the body bytes land whole, the status rides.
        // The writers COPY the input text into the request pool, so the
        // caller's text stays untouched across both writes (the earlier
        // dispose-then-reuse was a use-after-free ASan caught — the pool
        // reshape closes that class: there is no dispose of caller bytes).
        writeThePlainJsonToTheResponse(response, 201, "{\"id\":7}");
        assert(response.statusNumber == 201, "the status rides");
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"id\":7}", "the body lands byte for byte");
        // Plain JSON uses "application/json" with no charset suffix and no Vary header.
        assert(response.headerPairs.array_view()[0].headerValueText == "application/json", "the plain-json content type carries no charset");
        assert(response.headerPairs.len() == 1, "no vary header rides the plain-json write");

        // The raw-json writer: the same bytes ride the application/json;
        // charset=utf-8 content type plus the vary header (the cached-body
        // splice path).
        response.statusNumber = 0;
        writeJsonToTheResponse(response, 200, "{\"id\":7}");
        assert(response.statusNumber == 200, "the status rides");
        assert(((String)readTheBodyBytesOfTheResponse(response)) == "{\"id\":7}", "the same bytes ride the json_bytes type");
        assert(response.headerPairs.len() == 3, "the json_bytes write stamps content type and vary");
        assert(response.headerPairs.array_view()[2].headerValueText == "Accept-Encoding", "the vary names accept-encoding");
        disposeTheResponse(response);
    };
}

fn void latchesUnwritableHeaders() @test
{
    @pool()
    {
        HttpResponse* response = createTheResponse();

        // A header value carrying CR/LF answers the sticky refusal: the send
        // forces the 500 and writes no body (fail closed).
        writeTheHeaderToTheResponse(response, "X-Good", "fine");
        writeTheHeaderToTheResponse(response, "X-Bad", "one\r\nSet-Cookie: hostile");
        assert(response.hasUnwritableHeaderFlag, "the injected value latches");

        // A clean response keeps the flag down.
        HttpResponse* cleanResponse = createTheResponse();
        writeTheHeaderToTheResponse(cleanResponse, "Cache-Control", "private, no-store");
        assert(!cleanResponse.hasUnwritableHeaderFlag, "the clean pair keeps the flag down");
        disposeTheResponse(response);
        disposeTheResponse(cleanResponse);
    };
}
