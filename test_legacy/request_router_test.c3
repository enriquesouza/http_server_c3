module http_server;

// request_router_test.c3 — regression tests for request routing,
// query parameter parsing, and response header validation.


// --- router: path-number and path-segment helpers ----------------------------

fn void readsPathNumbersFromTheEnd() @test
{
    /* Tail-indexed path number lookup: 0 is the last segment, 1 is the
       second-to-last. */
    long numberValue = 0;
    assert(getTheNumberFromTheTargetPath("/acme/v1/items/42", 0, &numberValue), "42 at the tail");
    assert(numberValue == 42, "the tail number is 42");
    assert(!getTheNumberFromTheTargetPath("/acme/v1/items/42", 1, &numberValue), "items is no number");

    assert(getTheNumberFromTheTargetPath("/acme/v1/items/7/history", 1, &numberValue), "7 one further in");
    assert(numberValue == 7, "the inner number is 7");

    assert(!getTheNumberFromTheTargetPath("/acme/v1/items/abc", 0, &numberValue), "abc refuses");
    assert(getTheNumberFromTheTargetPath("/acme/v1/items/-3", 0, &numberValue), "-3 parses");
    assert(numberValue == -3, "the signed number is -3");
    assert(!getTheNumberFromTheTargetPath("/acme/v1/items/", 0, &numberValue), "the trailing empty segment refuses");
    assert(!getTheNumberFromTheTargetPath("/acme/v1/items", 0, &numberValue), "items is no number");

    assert(!getTheNumberFromTheTargetPath("/acme/v1/items/42", 5, &numberValue), "past the head refuses");
}

fn void readsPathSegmentTexts() @test
{
    /* Returns the tail segment slice and byte length without decoding. */
    String? segmentText = readThePathSegmentText("/v1/items/document%20one.txt", 0);
    assert(@ok(segmentText), "the tail segment answers");
    assert(segmentText!!.len == "document%20one.txt".len, "the byte count rides the slice");
    assert(segmentText!!.starts_with("doc"), "the raw percent-encoded name");

    segmentText = readThePathSegmentText("/v1/items/42/depth", 1);
    assert(@ok(segmentText), "the second-from-the-end answers");
    assert(segmentText!!.len == 2, "two bytes");
    assert(segmentText!!.starts_with("42"), "the 42 segment");

    segmentText = readThePathSegmentText("/v1/items", 9);
    assert(!@ok(segmentText), "past the head answers null");
}

fn void readsNumbersOffTheRequest() @test
{
    /* 0-based segment indexing from the start of the path. */
    Request request = { .methodText = "GET", .targetPath = "/acme/v1/orders/9", .httpVersionText = "HTTP/1.1" };
    assert(getTheNumberFromThePath(&request, 3) == 9, "the number at index 3");
    assert(getTheNumberFromThePath(&request, 1) == 0, "v1 is no number");

    request.targetPath = "/acme/v1/orders";
    assert(getTheNumberFromThePath(&request, 3) == 0, "past the head reads zero");
}

// --- query parameters --------------------------------------------------------

fn Request makeTheRequest(String queryStringText)
{
    Request request = { .methodText = "GET", .targetPath = "/v1/items/search", .queryStringText = queryStringText, .httpVersionText = "HTTP/1.1" };
    return request;
}

fn void extractsSimpleValues() @test
{
    @pool()
    {
        Request request = makeTheRequest("x=-10.5&y=20.25&limit=5");
        bool wasFound = false;

        String limitText = getTheQueryParameter(&request, "limit", &wasFound);
        assert(wasFound, "limit found");
        assert(limitText == "5", "limit is 5");

        String xText = getTheQueryParameter(&request, "x", &wasFound);
        assert(wasFound, "x found");
        assert(xText == "-10.5", "x is -10.5");

        String yText = getTheQueryParameter(&request, "y", &wasFound);
        assert(wasFound, "y found");
        assert(yText == "20.25", "y is 20.25");

        getTheQueryParameter(&request, "absent", &wasFound);
        assert(!wasFound, "absent stays absent");
    };
}

fn void decodesPercentEscapesAndPlus() @test
{
    @pool()
    {
        Request request = makeTheRequest("title=Corner%20Desk+a+b&city=Caf%C3%A9+Town");
        bool wasFound = false;

        String titleText = getTheQueryParameter(&request, "title", &wasFound);
        assert(wasFound, "title found");
        assert(titleText == "Corner Desk a b", "%20 and + both decode as spaces");

        String cityText = getTheQueryParameter(&request, "city", &wasFound);
        assert(wasFound, "city found");
        assert(cityText == "Café Town", "%C3%A9 decodes to the UTF-8 é");
    };
}

fn void parsesWholeNumbersStrictly() @test
{
    @pool()
    {
        long numberValue = 0;
        String refusalMessage;

        Request goodRequest = makeTheRequest("limit=5");
        assert(checkAndGetTheNumberParameter(&goodRequest, "limit", &numberValue, &refusalMessage), "5 parses");
        assert(numberValue == 5, "the number is 5");

        Request garbageRequest = makeTheRequest("limit=5x");
        assert(!checkAndGetTheNumberParameter(&garbageRequest, "limit", &numberValue, &refusalMessage), "5x refuses");
        assert(refusalMessage.len > 0, "strict-parse refusal is non-empty");

        Request emptyValueRequest = makeTheRequest("limit=");
        assert(!checkAndGetTheNumberParameter(&emptyValueRequest, "limit", &numberValue, &refusalMessage), "the empty value refuses");

        Request absentRequest = makeTheRequest("x=-10.5");
        assert(checkAndGetTheNumberParameter(&absentRequest, "limit", &numberValue, &refusalMessage), "an absent parameter passes");
    };
}

/* Memoization check: decoding runs once per Request across repeated
   parameter reads, keeping the decoded slice pointer and length stable. */
fn void decodesOncePerRequest() @test
{
    @pool()
    {
        Request request = makeTheRequest("a=-10.5&b=20.25&limit=12&tags=a%2Cb&mode=x&sort=asc&page=1");
        bool wasFound = false;

        assert(!request.decodedQueryPairsAreReady, "the memo starts cold");
        assert(request.decodedQueryPairs.len == 0, "the memo starts empty");

        getTheQueryParameter(&request, "a", &wasFound);
        assert(wasFound, "a found");
        assert(request.decodedQueryPairsAreReady, "the memo warms on the first read");
        assert(request.decodedQueryPairs.len == 7, "seven pairs decoded");

        DecodedQueryPair[] stablePairList = request.decodedQueryPairs;

        String previousValueText = getTheQueryParameter(&request, "b", &wasFound);
        assert(wasFound, "b found");
        assert(previousValueText == "20.25", "b is 20.25");
        assert(request.decodedQueryPairs.ptr == stablePairList.ptr, "the memo pointer is stable");
        assert(request.decodedQueryPairs.len == stablePairList.len, "the memo length is stable");

        previousValueText = getTheQueryParameter(&request, "limit", &wasFound);
        assert(wasFound, "limit found");
        assert(previousValueText == "12", "limit is 12");

        previousValueText = getTheQueryParameter(&request, "tags", &wasFound);
        assert(wasFound, "tags found");
        assert(previousValueText == "a,b", "%2C decodes to the comma");

        previousValueText = getTheQueryParameter(&request, "mode", &wasFound);
        assert(wasFound, "mode found");
        assert(previousValueText == "x", "mode is x");

        previousValueText = getTheQueryParameter(&request, "sort", &wasFound);
        assert(wasFound, "sort found");
        assert(previousValueText == "asc", "sort is asc");

        previousValueText = getTheQueryParameter(&request, "page", &wasFound);
        assert(wasFound, "page found");
        assert(previousValueText == "1", "page is 1");

        assert(request.decodedQueryPairsAreReady, "the memo stays warm");
        assert(request.decodedQueryPairs.ptr == stablePairList.ptr, "the pointer survived all seven reads");
        assert(request.decodedQueryPairs.len == stablePairList.len, "the length survived all seven reads");

        Request duplicateRequest = makeTheRequest("a=-10.5&a=-99.99");
        String firstValueText = getTheQueryParameter(&duplicateRequest, "a", &wasFound);
        assert(wasFound, "the duplicated key reads");
        assert(firstValueText == "-10.5", "the FIRST value wins");

        Request emptyRequest = makeTheRequest("");
        getTheQueryParameter(&emptyRequest, "a", &wasFound);
        assert(!wasFound, "the empty query answers absent");
        assert(emptyRequest.decodedQueryPairsAreReady, "the empty query warms the memo too");
        assert(emptyRequest.decodedQueryPairs.len == 0, "the empty query decodes zero pairs");
    };
}

// --- response header validation ----------------------------------------------

fn void headersCleanPairIsStoredAndSerialized() @test
{
    @pool()
    {
        HttpResponse* response = createTheResponse();
        writeTheHeaderToTheResponse(response, "x-request-id", "24cd659627602306000000000000001a");
        assert(!response.hasUnwritableHeaderFlag, "the clean pair does not latch");
        assert(response.headerPairs.len() == 1, "one header stored");
        String headText = buildTheResponseHeadText(response, 0, true);
        assert(headText.contains("x-request-id: 24cd659627602306000000000000001a\r\n"), "serialized byte for byte");
        disposeTheResponse(response);
    };
}

fn void headersInjectedNameOrValueIsRefused() @test
{
    @pool()
    {
        String[3] injectionSampleTexts = { "evil\r\nX-Injected: 1", "evil\nX-Injected: 1", "evil\rX-Injected: 1" };
        foreach (injectionSampleText : injectionSampleTexts)
        {
            HttpResponse* response = createTheResponse();
            writeTheHeaderToTheResponse(response, "x-test", injectionSampleText);
            assert(response.hasUnwritableHeaderFlag, "the injected value latches");
            assert(response.headerPairs.len() == 0, "nothing stored");
            disposeTheResponse(response);

            response = createTheResponse();
            writeTheHeaderToTheResponse(response, injectionSampleText, "value");
            assert(response.hasUnwritableHeaderFlag, "the injected name latches");
            assert(response.headerPairs.len() == 0, "nothing stored");
            disposeTheResponse(response);
        }
    };
}

fn void headersRefusalLatchesAgainstLaterWrites() @test
{
    @pool()
    {
        HttpResponse* response = createTheResponse();
        writeTheHeaderToTheResponse(response, "x-test", "bad\r\nX-Injected: 1");
        assert(response.hasUnwritableHeaderFlag, "the refusal latches");
        writeTheHeaderToTheResponse(response, "content-type", "application/json");
        assert(response.hasUnwritableHeaderFlag, "the latch survives later writes");
        assert(response.headerPairs.len() == 1, "the clean header itself is stored");
        disposeTheResponse(response);
    };
}

fn void headersCleanValuesTheServerWritesAreNotRefused() @test
{
    @pool()
    {
        // Synthetic clean header values across common formats.
        String[6] cleanValueTexts = {
            "session=token123; Path=/; HttpOnly; Secure",
            "GET, POST, PUT, PATCH, DELETE, OPTIONS",
            "default-src 'self'",
            "public, max-age=3600, immutable",
            "attachments; filename=\"report.csv\"",
            "42",
        };
        foreach (cleanValueText : cleanValueTexts)
        {
            HttpResponse* response = createTheResponse();
            writeTheHeaderToTheResponse(response, "x-clean", cleanValueText);
            assert(!response.hasUnwritableHeaderFlag, "no false positive");
            assert(response.headerPairs.len() == 1, "the clean value is stored");
            disposeTheResponse(response);
        }
    };
}
