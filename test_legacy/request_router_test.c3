module http_server;

// request_router_test.c3 — the regression suites of foundation::http's
// request+router half, merged: api_c/tests/test_router.c,
// test_query_parameters.c, test_extractor_rejections.c and test_headers.c
// (the munit harness traded for the C3 @test runners; every case kept).
//
// Rust ground truth per suite:
//   - router: the actix-router Path extraction (the {number} slots and the
//     tail match) and the from-the-END indexing the port froze (0 is the
//     last segment) — the offset law every listing-numbered route rides.
//   - query parameters: the axum Query extractor (serde_urlencoded
//     semantics); the value-offset bug this pins down shipped once ("limit=5"
//     extracted as "i") and it survived every unit suite because none
//     exercised this module. These tests build a Request by hand (the struct
//     is public) and drive the real parser.
//   - extractor rejections: the ONE home of the ntex extractor rejection
//     response shapes — every test pins exact body bytes, status, and the
//     content type.
//   - headers: the response header wire guard (the A4 response-splitting
//     class) around writeTheHeaderToTheResponse and buildTheResponseHead.
//
// PARKED-BLOCK STATE (the response wave's unblock pass): the four HEADER
// cases at the tail are ACTIVE — response.c3 landed every door they name and
// they run here (the head read rides buildTheResponseHeadText, the one
// reshape the block asked for). The four EXTRACTOR-REJECTION cases stay in
// their comment block on purpose: extractor_rejections_test.c3 (the
// rate/middleware/static wave) already carries them — same test names, the
// landed seam-aware signatures — so uncommenting them here would collide.


// --- router: the path-number and path-segment doors -------------------------

fn void readsPathNumbersFromTheEnd() @test
{
    /* The from-the-END law: 0 is the LAST segment, 1 the second-to-last.
       "/{market}/api/listings/{number}" reads the number at index 0; index 1
       is "listings" — a non-number, so it refuses. */
    long numberValue = 0;
    assert(getTheNumberFromTheTargetPath("/br/api/listings/42", 0, &numberValue), "42 at the tail");
    assert(numberValue == 42, "the tail number is 42");
    assert(!getTheNumberFromTheTargetPath("/br/api/listings/42", 1, &numberValue), "listings is no number");

    /* The bookings shape: the number sits one further in when a tail segment
       follows (".../listings/{number}/availability"). */
    assert(getTheNumberFromTheTargetPath("/br/api/listings/7/availability", 1, &numberValue), "7 one further in");
    assert(numberValue == 7, "the inner number is 7");

    /* A non-numeric segment refuses; a signed one parses (the door's int64
       grammar takes an optional sign — the axum Path<i64> shape). */
    assert(!getTheNumberFromTheTargetPath("/br/api/listings/abc", 0, &numberValue), "abc refuses");
    assert(getTheNumberFromTheTargetPath("/br/api/listings/-3", 0, &numberValue), "-3 parses");
    assert(numberValue == -3, "the signed number is -3");
    assert(!getTheNumberFromTheTargetPath("/br/api/listings/", 0, &numberValue), "the trailing empty segment refuses");
    assert(!getTheNumberFromTheTargetPath("/br/api/listings", 0, &numberValue), "listings is no number");

    /* An out-of-range index (past the path head) refuses. */
    assert(!getTheNumberFromTheTargetPath("/br/api/listings/42", 5, &numberValue), "past the head refuses");
}

fn void readsPathSegmentTexts() @test
{
    /* The segment-text door answers the whole segment and its byte count —
       the delete-by-file-name story rides it for the raw file name. (The C3
       door answers a String? — the slice length IS the byte count the C
       twin carried beside the pointer.) */
    String? segmentText = readThePathSegmentText("/br/api/listings/foto%20um.jpg", 0);
    assert(@ok(segmentText), "the tail segment answers");
    assert(segmentText!!.len == "foto%20um.jpg".len, "the byte count rides the slice");
    assert(segmentText!!.starts_with("foto"), "the raw percent-encoded name");

    /* The second-from-the-end read walks one segment in. */
    segmentText = readThePathSegmentText("/br/api/listings/42/depth", 1);
    assert(@ok(segmentText), "the second-from-the-end answers");
    assert(segmentText!!.len == 2, "two bytes");
    assert(segmentText!!.starts_with("42"), "the 42 segment");

    /* An out-of-range index answers null. */
    segmentText = readThePathSegmentText("/br/api/listings", 9);
    assert(!@ok(segmentText), "past the head answers null");
}

fn void readsNumbersOffTheRequest() @test
{
    /* The request-shaped door counts from the START (0-based): "/br/api/
       subscriptions/9" splits to [br, api, subscriptions, 9] — the number is
       at index 3, index 1 is "api" (a non-number → 0). */
    Request request = { .methodText = "GET", .targetPath = "/br/api/subscriptions/9", .httpVersionText = "HTTP/1.1" };
    assert(getTheNumberFromThePath(&request, 3) == 9, "the number at index 3");
    assert(getTheNumberFromThePath(&request, 1) == 0, "api is no number");

    request.targetPath = "/br/api/subscriptions";
    assert(getTheNumberFromThePath(&request, 3) == 0, "past the head reads zero");
}

// --- query parameters: the ONE query-parameter home --------------------------

fn Request makeTheRequest(String queryStringText)
{
    Request request = { .methodText = "GET", .targetPath = "/br/api/listings/nearby", .queryStringText = queryStringText, .httpVersionText = "HTTP/1.1" };
    return request;
}

fn void extractsSimpleValues() @test
{
    @pool()
    {
        Request request = makeTheRequest("lat=-16.87&lng=-46.12&limit=5");
        bool wasFound = false;

        String limitText = getTheQueryParameter(&request, "limit", &wasFound);
        assert(wasFound, "limit found");
        assert(limitText == "5", "limit is 5");

        String latitudeText = getTheQueryParameter(&request, "lat", &wasFound);
        assert(wasFound, "lat found");
        assert(latitudeText == "-16.87", "lat is -16.87");

        String longitudeText = getTheQueryParameter(&request, "lng", &wasFound);
        assert(wasFound, "lng found");
        assert(longitudeText == "-46.12", "lng is -46.12");

        getTheQueryParameter(&request, "absent", &wasFound);
        assert(!wasFound, "absent stays absent");
    };
}

fn void decodesPercentEscapesAndPlus() @test
{
    @pool()
    {
        Request request = makeTheRequest("title=Sala%20Comercial+a+b&city=S%C3%A3o+Paulo");
        bool wasFound = false;

        String titleText = getTheQueryParameter(&request, "title", &wasFound);
        assert(wasFound, "title found");
        assert(titleText == "Sala Comercial a b", "%20 and + both decode as spaces");

        String cityText = getTheQueryParameter(&request, "city", &wasFound);
        assert(wasFound, "city found");
        assert(cityText == "São Paulo", "%C3%A3 decodes to the UTF-8 ã");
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
        /* The C twin asserted the ErrorModel's 400 status here; the C3 door
           hands back the frozen message itself and the caller wraps it into
           the 400 envelope — so the byte-exact message is what this pins. */
        assert(refusalMessage == "The limit parameter must be a whole number.", "the frozen strict-parse refusal");

        Request emptyValueRequest = makeTheRequest("limit=");
        assert(!checkAndGetTheNumberParameter(&emptyValueRequest, "limit", &numberValue, &refusalMessage), "the empty value refuses");

        Request absentRequest = makeTheRequest("lat=-16.87");
        assert(checkAndGetTheNumberParameter(&absentRequest, "limit", &numberValue, &refusalMessage), "an absent parameter passes");
    };
}

/* Collapse-to-1 regression: the memoized decode decodes the whole query
   string ONCE per Request. Seven parameter reads of one request used to
   re-walk and re-decode the raw query string seven times — the
   second-biggest user-space cost of the nearby hot path. This test calls
   getTheQueryParameter 7 times on one Request and reads its internal memo
   fields after every call: the ready flag must already be true after the
   first call and the slice (pointer and length) must never change again. */
fn void decodesOncePerRequest() @test
{
    @pool()
    {
        Request request = makeTheRequest("lat=-16.87&lng=-46.12&limit=12&filters=a%2Cb&periods=x&sort=quality&page=1");
        bool wasFound = false;

        assert(!request.decodedQueryPairsAreReady, "the memo starts cold");
        assert(request.decodedQueryPairs.len == 0, "the memo starts empty");

        getTheQueryParameter(&request, "lat", &wasFound);
        assert(wasFound, "lat found");
        assert(request.decodedQueryPairsAreReady, "the memo warms on the first read");
        assert(request.decodedQueryPairs.len == 7, "seven pairs decoded");

        DecodedQueryPair[] stablePairList = request.decodedQueryPairs;

        String previousValueText = getTheQueryParameter(&request, "lng", &wasFound);
        assert(wasFound, "lng found");
        assert(previousValueText == "-46.12", "lng is -46.12");
        assert(request.decodedQueryPairs.ptr == stablePairList.ptr, "the memo pointer is stable");
        assert(request.decodedQueryPairs.len == stablePairList.len, "the memo length is stable");

        previousValueText = getTheQueryParameter(&request, "limit", &wasFound);
        assert(wasFound, "limit found");
        assert(previousValueText == "12", "limit is 12");

        previousValueText = getTheQueryParameter(&request, "filters", &wasFound);
        assert(wasFound, "filters found");
        assert(previousValueText == "a,b", "%2C decodes to the comma");

        previousValueText = getTheQueryParameter(&request, "periods", &wasFound);
        assert(wasFound, "periods found");
        assert(previousValueText == "x", "periods is x");

        previousValueText = getTheQueryParameter(&request, "sort", &wasFound);
        assert(wasFound, "sort found");
        assert(previousValueText == "quality", "sort is quality");

        previousValueText = getTheQueryParameter(&request, "page", &wasFound);
        assert(wasFound, "page found");
        assert(previousValueText == "1", "page is 1");

        /* After the 7 reads the memo is still the same slice — the decode
           ran exactly once. */
        assert(request.decodedQueryPairsAreReady, "the memo stays warm");
        assert(request.decodedQueryPairs.ptr == stablePairList.ptr, "the pointer survived all seven reads");
        assert(request.decodedQueryPairs.len == stablePairList.len, "the length survived all seven reads");

        /* First key wins, byte-exact: a duplicate first key must read the
           first value, proving the memo preserves first-match semantics. */
        Request duplicateRequest = makeTheRequest("lat=-16.87&lat=-99.99");
        String firstValueText = getTheQueryParameter(&duplicateRequest, "lat", &wasFound);
        assert(wasFound, "the duplicated key reads");
        assert(firstValueText == "-16.87", "the FIRST value wins");

        /* An empty query string also decodes once and answers absent. */
        Request emptyRequest = makeTheRequest("");
        getTheQueryParameter(&emptyRequest, "lat", &wasFound);
        assert(!wasFound, "the empty query answers absent");
        assert(emptyRequest.decodedQueryPairsAreReady, "the empty query warms the memo too");
        assert(emptyRequest.decodedQueryPairs.len == 0, "the empty query decodes zero pairs");
    };
}

/* --- COMMENT BLOCK: the extractor-rejection cases (test_extractor_rejections.c)
   ---------------------------------------------------------------------------
   Kept verbatim in case shape; the response wave (response.c3 +
   extractor_rejections.c3) uncomments them. They need the response doors
   (createTheResponse / disposeTheResponse, the response body bytes), the
   json reader door parseTheJsonDocument, and the three rejection writers.
   The C twin's Buffer byte reads reshape to whatever the response wave's
   storage is — every assert below is the CONTRACT, keep them byte-exact:

  fn void answersTheMissingFieldRejection() @test
  {
      @pool()
      {
          // A one-field body missing the only required key: the 400
          // text/plain names the field and pins the position to the
          // object's closing byte.
          HttpResponse* response = createTheResponse();
          String bodyText = "{\"title\":\"sala\"}";
          writeTheJsonBodyMissingFieldRejection(response, "price", bodyText[:bodyText.len]);
          assert(response.statusNumber == 400, "the missing field answers 400");
          String bodyTextResponse = (String)readTheBodyBytesOfTheResponse(response);
          assert(bodyTextResponse.contains("Json deserialize error: missing field `price`"), "the field is named");
          assert(bodyTextResponse.contains("at line 1 column"), "the position is pinned");
          disposeTheResponse(response);
      };
  }

  fn void namesTheFirstMissingFieldInOrder() @test
  {
      @pool()
      {
          // serde reports the FIRST missing field in declaration order: with
          // both keys absent, the walk answers the head of the required
          // list.
          HttpResponse* response = createTheResponse();
          JsonDocument* bodyDocument = parseTheJsonDocument("{\"a\":1}");
          assert(bodyDocument != null, "the body parses");
          String[3] requiredFieldTexts = { "check_in_date", "listing_id", "client_id" };
          assert(checkAndWriteTheFirstMissingBodyFieldRejection(bodyDocument, "{}", requiredFieldTexts[0..2], response), "the rejection writes");
          assert(((String)readTheBodyBytesOfTheResponse(response)).contains("missing field `check_in_date`"), "the first missing field in order");

          // A present-but-null key is NOT missing (serde leaves the type
          // question to the deserializer): the walk steps past it to the
          // next absent one.
          clearTheBodyOfTheResponse(response);
          JsonDocument* nullBodyDocument = parseTheJsonDocument("{\"check_in_date\":null}");
          assert(nullBodyDocument != null, "the null-body parses");
          assert(checkAndWriteTheFirstMissingBodyFieldRejection(nullBodyDocument, "{}", requiredFieldTexts[0..2], response), "the rejection writes");
          assert(((String)readTheBodyBytesOfTheResponse(response)).contains("missing field `listing_id`"), "null steps to the next absent");

          // Every required key present: nothing is written, false comes
          // back.
          clearTheBodyOfTheResponse(response);
          JsonDocument* fullBodyDocument = parseTheJsonDocument("{\"check_in_date\":1,\"listing_id\":2,\"client_id\":3}");
          assert(fullBodyDocument != null, "the full body parses");
          assert(!checkAndWriteTheFirstMissingBodyFieldRejection(fullBodyDocument, "{}", requiredFieldTexts[0..2], response), "nothing writes");
          disposeTheResponse(response);
      };
  }

  fn void answersTheQueryIntegerRejection() @test
  {
      @pool()
      {
          // The strict from_str grammar: an empty value, a lone sign, a
          // non-digit, and a blank-backed parameter each answer the core
          // ParseIntError 400 — the EMPTY value the door's own arm ("cannot
          // parse integer from empty string"), every present-but-non-digit
          // one "invalid digit found in string".
          HttpResponse* response = createTheResponse();
          String[5] refusedQueryTexts = { "limit=", "limit=+5x", "limit=abc", "limit=%20", "limit=--1" };
          String[5] refusedCoreTexts = { "cannot parse integer from empty string", "invalid digit found in string", "invalid digit found in string", "invalid digit found in string", "invalid digit found in string" };
          foreach (queryIndex, refusedQueryText : refusedQueryTexts)
          {
              Request request = { .methodText = "GET", .targetPath = "/br/api/admin/listings", .queryStringText = refusedQueryText, .httpVersionText = "HTTP/1.1" };
              long numberValue = 0;
              assert(checkAndWriteTheQueryIntegerParseRejection(&request, "limit", 1, 200, &numberValue, response), "the rejection writes");
              assert(response.statusNumber == 400, "the refusal answers 400");
              assert(((String)readTheBodyBytesOfTheResponse(response)).contains(refusedCoreTexts[queryIndex]), "the core ParseIntError text");
              clearTheBodyOfTheResponse(response);
          }

          // The saturation arms: a magnitude past int64 answers too-large /
          // too-small instead of wrapping into the window.
          Request overflowRequest = makeTheRequest("limit=99999999999999999999");
          long numberValue = 0;
          assert(checkAndWriteTheQueryIntegerParseRejection(&overflowRequest, "limit", 1, 200, &numberValue, response), "the overflow rejection writes");
          assert(response.statusNumber == 400, "the overflow answers 400");
          assert(((String)readTheBodyBytesOfTheResponse(response)).contains("number too large"), "the too-large arm");
          disposeTheResponse(response);
      };
  }

  fn void letsInWindowIntegersThrough() @test
  {
      @pool()
      {
          // An in-window value writes nothing, answers false, and lands the
          // number.
          HttpResponse* response = createTheResponse();
          Request request = makeTheRequest("limit=200");
          long numberValue = 0;
          assert(!checkAndWriteTheQueryIntegerParseRejection(&request, "limit", 1, 200, &numberValue, response), "nothing writes");
          assert(numberValue == 200, "the number lands");
          disposeTheResponse(response);
      };
  }
   --- END COMMENT BLOCK --------------------------------------------------- */

// --- the header wire-guard cases (test_headers.c) ----------------------------
// UNPARKED by the response wave: every door they name exists (the head read
// rides buildTheResponseHeadText, the one reshape the block asked for; the
// header list's count is the List's .len() method in this compiler). Every
// assert below is the CONTRACT, byte for byte.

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
        // One injected text per shape; the table keeps the three CR/LF
        // shapes the guard refuses. A bare NUL is not a sample: String is
        // NUL-terminated, so a text literal cannot carry one (the byte
        // ends it, and the bytes past it are never appended — truncation,
        // never injection), which the module comment records.
        String[3] injectionSampleTexts = { "evil\r\nX-Injected: 1", "evil\nX-Injected: 1", "evil\rX-Injected: 1" };
        foreach (injectionSampleText : injectionSampleTexts)
        {
            // the VALUE carries the injection
            HttpResponse* response = createTheResponse();
            writeTheHeaderToTheResponse(response, "x-test", injectionSampleText);
            assert(response.hasUnwritableHeaderFlag, "the injected value latches");
            assert(response.headerPairs.len() == 0, "nothing stored");
            disposeTheResponse(response);

            // the NAME carries the injection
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
        // a handler keeps building the response: a clean header must not
        // clear the refusal, and the clean header itself is stored
        // normally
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
        // the real shapes the server stamps: the frozen cookie line, the
        // long CORS echo, the security values, and a numeric retry-after
        String[6] cleanValueTexts = {
            "auth=abc.def.ghi; Path=/; HttpOnly; SameSite=Lax; Max-Age=604800; Secure",
            "GET, POST, PUT, PATCH, DELETE, OPTIONS, QUERY",
            "default-src 'none'; frame-ancestors 'none'; base-uri 'none'",
            "public, max-age=31536000, immutable",
            "attachments; filename=\"relatorio-financeiro.csv\"",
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
