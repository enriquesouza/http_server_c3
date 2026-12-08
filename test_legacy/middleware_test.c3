module http_server;

// middleware_test.c3 — the request identity, the access log, and the CORS
// layer suite. Ported from api_c/tests/test_headers.c (180 lines): the
// middleware/CORS slice of that suite lands here, driving the middleware
// doors through the RESPONSE SEAM (see middleware.c3) with a recording fake —
// no response.c3 door is touched. The response-guard cases of test_headers.c
// (the writeTheHeaderToTheResponse wire guard and the serialized head) stay
// parked in request_router_test.c3's comment block: they exercise the
// response wave's doors, not this file's, and the wave that owns them
// uncomments them there.
//
// What this suite pins that the C twin's suite covered by proxy: the exact
// CORS stamp names and values the server writes (the allow-methods list with
// the literal QUERY method, the allow-headers list with the session token,
// the expose list with retry-after and x-request-id — the byte contracts the
// fourth header case listed among the "clean values"), the preflight
// statuses, and the access log line's shape with its redaction.
//
// The identity cases are new pins for a reshaped door: the C twin filled a
// caller buffer; the C3 door answers one fresh temp-pool String, so the
// 32-lowercase-hex shape and the fresh-per-call property carry the contract.

import std::core::string;

// --- the recording seam ------------------------------------------------------

// Everything the CORS seam saw, in order: "name=value" pairs, the status the
// fake claimed to already carry, and the body-clear count. One preflight
// answer carries five stamps; the fixed block needs no allocator.
String[16] theRecordedCorsStampTexts;
int theRecordedCorsStampCount = 0;
int theRecordedStatusWriteForTheTest = 0;
int theCarriesAStatusAnswerForTheTest = 0; // 0 = the fake answers "no status yet"
int theClearBodyCountForTheTest = 0;
String theRecordedAccessLogLineForTheTest;

fn void recordTheCorsHeader(HttpResponse* response, String nameText, String valueText)
{
    if (theRecordedCorsStampCount < 16)
    {
        theRecordedCorsStampTexts[theRecordedCorsStampCount] = string::tformat("%s=%s", nameText, valueText);
        theRecordedCorsStampCount = theRecordedCorsStampCount + 1;
    }
}

fn void recordTheCorsStatus(HttpResponse* response, int statusNumber)
{
    theRecordedStatusWriteForTheTest = statusNumber;
}

fn bool answerTheCarriesAStatus(HttpResponse* response)
{
    return theCarriesAStatusAnswerForTheTest != 0;
}

fn void recordTheCorsBodyClear(HttpResponse* response)
{
    theClearBodyCountForTheTest = theClearBodyCountForTheTest + 1;
}

fn void recordTheAccessLogLine(String lineText)
{
    theRecordedAccessLogLineForTheTest = lineText;
}

fn CorsResponseSeam makeTheRecordingCorsSeam()
{
    CorsResponseSeam seam;
    seam.writeTheHeader = &recordTheCorsHeader;
    seam.writeTheStatus = &recordTheCorsStatus;
    seam.carriesAStatus = &answerTheCarriesAStatus;
    seam.clearTheBody = &recordTheCorsBodyClear;
    return seam;
}

fn void resetTheMiddlewareRecording()
{
    theRecordedCorsStampCount = 0;
    theRecordedStatusWriteForTheTest = 0;
    theCarriesAStatusAnswerForTheTest = 0;
    theClearBodyCountForTheTest = 0;
    theRecordedAccessLogLineForTheTest = "";
}

// Builds the request in the CALLER's frame: the header block is the
// caller's array (a slice into this helper's own stack would dangle the
// moment the helper returned, the same law the allowed-origin list hit).
fn void fillTheMiddlewareRequest(Request* request, HeaderPair[] headerPairBlock, String methodText, String originText, bool carriesThePreflightHeader)
{
    request.methodText = methodText;
    request.targetPath = "/br/api/listings";
    request.httpVersionText = "HTTP/1.1";
    sz headerCount = 0;
    if (originText.len > 0)
    {
        headerPairBlock[headerCount] = { .nameText = "origin", .headerValueText = originText };
        headerCount = headerCount + 1;
    }
    if (carriesThePreflightHeader)
    {
        headerPairBlock[headerCount] = { .nameText = "access-control-request-method", .headerValueText = "GET" };
        headerCount = headerCount + 1;
    }
    request.headerPairs = headerPairBlock[:headerCount];
}

fn String corsStamp(int stampIndex)
{
    return theRecordedCorsStampTexts[stampIndex];
}

// --- the request identity -------------------------------------------------------

fn bool checkIfTheTextIsThirtyTwoLowercaseHex(String text)
{
    if (text.len != 32)
    {
        return false;
    }
    foreach (textByte : text)
    {
        bool isDigit = textByte >= '0' && textByte <= '9';
        bool isLowerHex = textByte >= 'a' && textByte <= 'f';
        if (!isDigit && !isLowerHex)
        {
            return false;
        }
    }
    return true;
}

fn void theRequestIdIsFreshAndThirtyTwoLowercaseHex() @test
{
    @pool()
    {
        String firstIdentityText = createTheRequestId();
        assert(checkIfTheTextIsThirtyTwoLowercaseHex(firstIdentityText), "32 lowercase hex chars: 8 seed bytes + 8 sequence bytes");
        String secondIdentityText = createTheRequestId();
        assert(checkIfTheTextIsThirtyTwoLowercaseHex(secondIdentityText), "the shape holds on every call");
        assert(firstIdentityText != secondIdentityText, "fresh per response: the sequence rotates the id");
        // The sequence is the LOW half: the first byte of the id stays the
        // boot prefix across calls while the last bytes tick.
        assert(firstIdentityText[:2] == secondIdentityText[:2], "the high byte stays the boot prefix");
        assert(firstIdentityText[28..31] != secondIdentityText[28..31], "the low bytes tick with the sequence");
    };
}

// --- the preflight question -----------------------------------------------------

fn void thePreflightQuestionNeedsOptionsAndTheHeader() @test
{
    @pool()
    {
        HeaderPair[2] preflightHeaderPairs;
        Request preflightRequest;
        fillTheMiddlewareRequest(&preflightRequest, preflightHeaderPairs[..], "OPTIONS", "https://alugue.io", true);
        assert(checkIfTheRequestIsAPreflight(&preflightRequest), "OPTIONS with the request-method header is a preflight");

        HeaderPair[1] plainHeaderPairs;
        Request plainRequest;
        fillTheMiddlewareRequest(&plainRequest, plainHeaderPairs[..], "GET", "https://alugue.io", false);
        assert(!checkIfTheRequestIsAPreflight(&plainRequest), "GET is never a preflight");

        HeaderPair[1] bareHeaderPairs;
        Request bareOptionsRequest;
        fillTheMiddlewareRequest(&bareOptionsRequest, bareHeaderPairs[..], "OPTIONS", "", false);
        assert(!checkIfTheRequestIsAPreflight(&bareOptionsRequest), "OPTIONS without the header is no preflight");

        assert(!checkIfTheRequestIsAPreflight(null), "the null request is no preflight");
    };
}

// --- the CORS layer -------------------------------------------------------------

fn void theNormalAnswerStampsCredentialsAndExposeAlways() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        HttpResponse scratchResponse = {};
        CorsResponseSeam seam = makeTheRecordingCorsSeam();

        // The allowed origin: credentials, expose, and the origin echo.
        HeaderPair[1] requestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, requestHeaderPairs[..], "GET", "https://alugue.io", false);
        String[1] allowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&request, &scratchResponse, allowedOriginTexts[..], seam);
        assert(theRecordedCorsStampCount == 3, "three stamps on the allowed normal answer");
        assert(corsStamp(0) == "access-control-allow-credentials=true", "credentials on, byte for byte");
        assert(corsStamp(1) == "access-control-expose-headers=retry-after,x-request-id", "the expose list is the frozen pair");
        assert(corsStamp(2) == "access-control-allow-origin=https://alugue.io", "the allowed origin echoes");
        assert(theRecordedStatusWriteForTheTest == 0, "a normal answer writes no status");
        assert(theClearBodyCountForTheTest == 0, "a normal answer clears no body");
    };
}

fn void theNormalAnswerWithoutAnAllowedOriginStillStampsCredentials() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        HttpResponse scratchResponse = {};
        CorsResponseSeam seam = makeTheRecordingCorsSeam();

        // A disallowed origin: credentials and expose ride EVERY response,
        // the allow-origin stamp does not (the Rust middleware, branch for
        // branch) — and no Vary is written on a normal answer.
        HeaderPair[1] requestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, requestHeaderPairs[..], "GET", "https://evil.example", false);
        String[1] allowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&request, &scratchResponse, allowedOriginTexts[..], seam);
        assert(theRecordedCorsStampCount == 2, "two stamps on the disallowed normal answer");
        assert(corsStamp(0) == "access-control-allow-credentials=true", "credentials ride regardless");
        assert(corsStamp(1) == "access-control-expose-headers=retry-after,x-request-id", "the expose list rides regardless");

        resetTheMiddlewareRecording();
        HeaderPair[1] bareRequestHeaderPairs;
        Request bareRequest;
        fillTheMiddlewareRequest(&bareRequest, bareRequestHeaderPairs[..], "QUERY", "", false);
        String[1] bareAllowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&bareRequest, &scratchResponse, bareAllowedOriginTexts[..], seam);
        assert(theRecordedCorsStampCount == 2, "the QUERY answer without an origin stamps the same pair");
        assert(corsStamp(0) == "access-control-allow-credentials=true", "credentials ride the QUERY answer");
    };
}

fn void theAllowedPreflightAnswersTheEmpty200WithFiveStamps() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        HttpResponse scratchResponse = {};
        CorsResponseSeam seam = makeTheRecordingCorsSeam();

        HeaderPair[2] requestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, requestHeaderPairs[..], "OPTIONS", "https://alugue.io", true);
        String[1] allowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&request, &scratchResponse, allowedOriginTexts[..], seam);
        // The five CORS stamps, in the Rust middleware's own order.
        assert(theRecordedCorsStampCount == 5, "the five preflight stamps");
        assert(corsStamp(0) == "access-control-allow-credentials=true", "credentials first");
        assert(corsStamp(1) == "access-control-allow-methods=GET,POST,PUT,PATCH,DELETE,OPTIONS,QUERY", "the exact method list, QUERY included, no spaces");
        assert(corsStamp(2) == "access-control-allow-headers=content-type,authorization,accept,x-session-token", "the exact header list, session token included");
        assert(corsStamp(3) == "access-control-allow-origin=https://alugue.io", "the origin echo");
        assert(corsStamp(4) == "access-control-max-age=86400", "the day of seconds");
        assert(theRecordedStatusWriteForTheTest == 200, "the empty 200 preflight answer");
        assert(theClearBodyCountForTheTest == 0, "the allowed preflight clears nothing");
    };
}

fn void theAllowedPreflightKeepsAnAlreadyWrittenStatus() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        HttpResponse scratchResponse = {};
        CorsResponseSeam seam = makeTheRecordingCorsSeam();

        // A status a limiter already wrote keeps its status: the fake answers
        // "a status is present" and the 200 write never happens.
        theCarriesAStatusAnswerForTheTest = 1;
        HeaderPair[2] requestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, requestHeaderPairs[..], "OPTIONS", "https://alugue.io", true);
        String[1] allowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&request, &scratchResponse, allowedOriginTexts[..], seam);
        assert(theRecordedStatusWriteForTheTest == 0, "the metered preflight keeps its status");
        assert(theRecordedCorsStampCount == 5, "the five stamps still ride");
    };
}

fn void theRefusedPreflightIsTheBare403WithVaryOrigin() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        HttpResponse scratchResponse = {};
        CorsResponseSeam seam = makeTheRecordingCorsSeam();

        // An origin outside the allow-list: the bare 403, one Vary: Origin,
        // an empty body.
        HeaderPair[2] requestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, requestHeaderPairs[..], "OPTIONS", "https://evil.example", true);
        String[1] allowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&request, &scratchResponse, allowedOriginTexts[..], seam);
        assert(theClearBodyCountForTheTest == 1, "the refusal's empty body");
        assert(theRecordedStatusWriteForTheTest == 403, "the bare 403");
        assert(theRecordedCorsStampCount == 1, "one stamp only");
        assert(corsStamp(0) == "vary=Origin", "caches key on Origin");

        // The metered-preflight divergence: a status a limiter already wrote
        // keeps its status and body answer — but takes the Vary stamp.
        resetTheMiddlewareRecording();
        theCarriesAStatusAnswerForTheTest = 1;
        String[1] meteredAllowedOriginTexts = { "https://alugue.io" };
        writeTheCorsHeadersToTheResponse(&request, &scratchResponse, meteredAllowedOriginTexts[..], seam);
        assert(theRecordedStatusWriteForTheTest == 0, "the metered preflight keeps its 429");
        assert(theClearBodyCountForTheTest == 1, "the limiter's envelope stays the body answer");
        assert(theRecordedCorsStampCount == 1 && corsStamp(0) == "vary=Origin", "the Vary stamp still rides");
    };
}

// --- the access log -------------------------------------------------------------

fn void theAccessLogLineIsTheRegisteredShape() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        HeaderPair[1] requestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, requestHeaderPairs[..], "GET", "", false);
        writeTheAccessLogLine("24cd659627602306000000000000001a", &request, 200, 3, &recordTheAccessLogLine);
        assert(theRecordedAccessLogLineForTheTest == "access request_id=24cd659627602306000000000000001a method=GET path=/br/api/listings status=200 duration_ms=3", "the registered line, byte for byte");
    };
}

fn void theAccessLogRedactsTheAttackerFields() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        // The audit's B5 finding: a target with a literal LF must not forge
        // an extra log line. Every byte below 0x20 (and 0x7F) becomes '_'.
        Request forgedRequest = { .methodText = "GE\nT-fake status=999", .targetPath = "/br/api/listings\naccess request_id=forged", .httpVersionText = "HTTP/1.1" };
        writeTheAccessLogLine("id", &forgedRequest, 200, 0, &recordTheAccessLogLine);
        assert(theRecordedAccessLogLineForTheTest == "access request_id=id method=GE_T-fake status=999 path=/br/api/listings_access request_id=forged status=200 duration_ms=0", "the newline became an underscore, the line stayed one");
    };
}

fn void theAccessLogHandlesTheMissingPieces() @test
{
    @pool()
    {
        resetTheMiddlewareRecording();
        // A missing request and an empty identity read as dashes, status
        // zero (c3c 0.8.6 has no String null literal; the empty text IS the
        // absent identity, the getTheHeader convention).
        writeTheAccessLogLine("", null, 0, 7, &recordTheAccessLogLine);
        assert(theRecordedAccessLogLineForTheTest == "access request_id=- method=- path=- status=0 duration_ms=7", "the dashes stand in");
        // A null sink writes nothing (the level gate rides the sink).
        resetTheMiddlewareRecording();
        HeaderPair[1] sinkRequestHeaderPairs;
        Request request;
        fillTheMiddlewareRequest(&request, sinkRequestHeaderPairs[..], "GET", "", false);
        writeTheAccessLogLine("id", &request, 200, 0, null);
        assert(theRecordedAccessLogLineForTheTest == "", "the null sink drops the line");
    };
}

// --- the origin membership door --------------------------------------------------

fn void theOriginMembershipIsExact() @test
{
    String[2] allowedOriginTexts = { "https://alugue.io", "https://app.alugue.io" };
    assert(checkIfTheOriginIsAllowed("https://alugue.io", allowedOriginTexts[..]), "the listed origin");
    assert(checkIfTheOriginIsAllowed("https://app.alugue.io", allowedOriginTexts[..]), "the second listed origin");
    assert(!checkIfTheOriginIsAllowed("https://alugue.io.evil.example", allowedOriginTexts[..]), "a suffix forgery is not a member");
    assert(!checkIfTheOriginIsAllowed("https://alugue.io/", allowedOriginTexts[..]), "a trailing slash is not a member");
    assert(!checkIfTheOriginIsAllowed("", allowedOriginTexts[..]), "the empty origin is not a member");
}
