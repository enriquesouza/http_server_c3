module http_server;

// extractor_rejections_test.c3 — regression suite for extractor rejections.
//
// The writers ride the response seam (see extractor_rejections.c3) and
// the suite plugs a recording fake, asserting the same bytes, statuses, and
// content types as captured seam arguments. Every assert below is the
// CONTRACT, byte-exact.

import json_c3;
import std::collections::object;
import std::core::string;

// --- the recording seam ------------------------------------------------------

int theRecordedRejectionStatusForTheTest = 0;
String theRecordedRejectionTextForTheTest;
int theRecordedInvalidErrorCountForTheTest = 0;
String theRecordedInvalidErrorMessageForTheTest;

fn void recordTheRejectionText(HttpResponse* response, int statusNumber, String textText)
{
    theRecordedRejectionStatusForTheTest = statusNumber;
    theRecordedRejectionTextForTheTest = textText;
}

fn void recordTheInvalidError(HttpResponse* response, String frozenMessageText)
{
    theRecordedInvalidErrorCountForTheTest = theRecordedInvalidErrorCountForTheTest + 1;
    theRecordedInvalidErrorMessageForTheTest = frozenMessageText;
}

fn void resetTheExtractorRecording()
{
    theRecordedRejectionStatusForTheTest = 0;
    theRecordedRejectionTextForTheTest = "";
    theRecordedInvalidErrorCountForTheTest = 0;
    theRecordedInvalidErrorMessageForTheTest = "";
}

// --- the Json body rejection --------------------------------------------------

// A one-field body missing the only required key: the 400 text/plain names
// the field and pins the position to the object's closing byte.
fn void answersTheMissingFieldRejection() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};
        String bodyText = "{\"title\":\"item\"}";
        writeTheJsonBodyMissingFieldRejection(&scratchResponse, "price", bodyText, &recordTheRejectionText);
        assert(theRecordedRejectionStatusForTheTest == 400, "the missing field answers 400");
        // Byte 16 is the closing brace (1-based).
        assert(theRecordedRejectionTextForTheTest == "Json deserialize error: missing field `price` at line 1 column 16", "the field is named and the position is pinned");
    };
}

fn void theMissingFieldPositionSkipsTheTrailingBlanks() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};
        // The 1-based byte index of the LAST NON-BLANK byte: two trailing
        // blanks move the position off the text end.
        writeTheJsonBodyMissingFieldRejection(&scratchResponse, "kind", "  {}  ", &recordTheRejectionText);
        assert(theRecordedRejectionTextForTheTest == "Json deserialize error: missing field `kind` at line 1 column 4", "the position skips the trailing blanks");
        // An all-blank body has no position; zero keeps the text honest.
        resetTheExtractorRecording();
        writeTheJsonBodyMissingFieldRejection(&scratchResponse, "kind", "   ", &recordTheRejectionText);
        assert(theRecordedRejectionTextForTheTest == "Json deserialize error: missing field `kind` at line 1 column 0", "the blank body answers position zero");
    };
}

// Reports the FIRST missing field in declaration order: with both keys
// absent, the walk answers the head of the required list.
fn void namesTheFirstMissingFieldInOrder() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};
        String[3] requiredFieldTexts = { "code", "item_id", "owner_id" };

        Object*? bodyDocument = json_c3::parse_document("{\"a\":1}");
        assert(@ok(bodyDocument), "the body parses");
        assert(checkAndWriteTheFirstMissingBodyFieldRejection(bodyDocument!!, "{}", requiredFieldTexts[..], &scratchResponse, &recordTheRejectionText), "the rejection writes");
        assert(theRecordedRejectionTextForTheTest.contains("missing field `code`"), "the first missing field in order");

        // A present-but-null key is NOT missing (deserializer handles types):
        // the walk steps past it to the next absent one.
        resetTheExtractorRecording();
        Object*? nullBodyDocument = json_c3::parse_document("{\"code\":null}");
        assert(@ok(nullBodyDocument), "the null-body parses");
        assert(checkAndWriteTheFirstMissingBodyFieldRejection(nullBodyDocument!!, "{}", requiredFieldTexts[..], &scratchResponse, &recordTheRejectionText), "the rejection writes");
        assert(theRecordedRejectionTextForTheTest.contains("missing field `item_id`"), "null steps to the next absent");

        // Every required key present: nothing is written, false comes back.
        resetTheExtractorRecording();
        Object*? fullBodyDocument = json_c3::parse_document("{\"code\":1,\"item_id\":2,\"owner_id\":3}");
        assert(@ok(fullBodyDocument), "the full body parses");
        assert(!checkAndWriteTheFirstMissingBodyFieldRejection(fullBodyDocument!!, "{}", requiredFieldTexts[..], &scratchResponse, &recordTheRejectionText), "nothing writes");
        assert(theRecordedRejectionStatusForTheTest == 0, "no status rode the passing walk");
    };
}

// --- the query integer rejection ----------------------------------------------

// The strict from_str grammar: an empty value, a lone sign, a non-digit, and
// a blank-backed parameter each answer the core ParseIntError 400 — the EMPTY
// value the door's own arm ("cannot parse integer from empty string"), every
// present-but-non-digit one "invalid digit found in string".
fn void answersTheQueryIntegerRejection() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};
        String[5] refusedQueryTexts = { "limit=", "limit=+5x", "limit=abc", "limit=%20", "limit=--1" };
        String[5] refusedCoreTexts = { "cannot parse integer from empty string", "invalid digit found in string", "invalid digit found in string", "invalid digit found in string", "invalid digit found in string" };
        foreach (queryIndex, refusedQueryText : refusedQueryTexts)
        {
            Request request = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = refusedQueryText, .httpVersionText = "HTTP/1.1" };
            long numberValue = 0;
            assert(checkAndWriteTheQueryIntegerParseRejection(&request, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "the rejection writes");
            assert(theRecordedRejectionStatusForTheTest == 400, "the refusal answers 400");
            assert(theRecordedRejectionTextForTheTest.contains(refusedCoreTexts[queryIndex]), "the core integer parse error text");
            assert(theRecordedRejectionTextForTheTest.starts_with("Query deserialize error: "), "the query deserialize prefix, no field named");
            resetTheExtractorRecording();
        }

        // The saturation arms: a magnitude past int64 answers too-large /
        // too-small instead of wrapping into the window.
        Request overflowRequest = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "limit=99999999999999999999", .httpVersionText = "HTTP/1.1" };
        long numberValue = 0;
        assert(checkAndWriteTheQueryIntegerParseRejection(&overflowRequest, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "the overflow rejection writes");
        assert(theRecordedRejectionTextForTheTest.contains("number too large"), "the too-large arm");

        resetTheExtractorRecording();
        Request underflowRequest = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "limit=-99999999999999999999", .httpVersionText = "HTTP/1.1" };
        assert(checkAndWriteTheQueryIntegerParseRejection(&underflowRequest, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "the underflow rejection writes");
        assert(theRecordedRejectionTextForTheTest.contains("number too small"), "the too-small arm");

        // A lone sign is a digit failure, not an empty number.
        resetTheExtractorRecording();
        Request loneSignRequest = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "limit=+", .httpVersionText = "HTTP/1.1" };
        assert(checkAndWriteTheQueryIntegerParseRejection(&loneSignRequest, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "the lone sign refuses");
        assert(theRecordedRejectionTextForTheTest.contains("invalid digit found in string"), "the lone sign is a digit failure");

        // Out-of-window values that PARSED answer the rejection without
        // touching the out number.
        resetTheExtractorRecording();
        Request outOfWindowRequest = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "limit=500", .httpVersionText = "HTTP/1.1" };
        assert(checkAndWriteTheQueryIntegerParseRejection(&outOfWindowRequest, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "the out-of-window value refuses");
        assert(theRecordedRejectionTextForTheTest.contains("number too large"), "500 is digit-legal but past the caller's window");
    };
}

// An in-window value writes nothing, answers false, and lands the number —
// the negative bound included, INT64_MIN magnitude included.
fn void letsInWindowIntegersThrough() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};

        Request request = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "limit=200", .httpVersionText = "HTTP/1.1" };
        long numberValue = 0;
        assert(!checkAndWriteTheQueryIntegerParseRejection(&request, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "nothing writes");
        assert(numberValue == 200, "the number lands");
        assert(theRecordedRejectionStatusForTheTest == 0, "no status rode the passing value");

        Request negativeRequest = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "page=-3", .httpVersionText = "HTTP/1.1" };
        long negativeValue = 0;
        assert(!checkAndWriteTheQueryIntegerParseRejection(&negativeRequest, "page", -5, 5, &negativeValue, &scratchResponse, &recordTheRejectionText), "the negative in-window value passes");
        assert(negativeValue == -3, "the negative number lands");

        Request minimumRequest = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "page=-9223372036854775808", .httpVersionText = "HTTP/1.1" };
        long minimumValue = 0;
        assert(!checkAndWriteTheQueryIntegerParseRejection(&minimumRequest, "page", THE_INT64_MINIMUM, 5, &minimumValue, &scratchResponse, &recordTheRejectionText), "the INT64_MIN magnitude parses");
        assert(minimumValue == THE_INT64_MINIMUM, "the one magnitude without a positive twin lands whole");
    };
}

// An absent parameter answers false and leaves the caller's default.
fn void theAbsentParameterLeavesTheDefault() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};
        Request request = { .methodText = "GET", .targetPath = "/v1/items", .queryStringText = "sort=asc", .httpVersionText = "HTTP/1.1" };
        long numberValue = 77;
        assert(!checkAndWriteTheQueryIntegerParseRejection(&request, "limit", 1, 200, &numberValue, &scratchResponse, &recordTheRejectionText), "the absent parameter passes");
        assert(numberValue == 77, "the caller's default stands");
    };
}

// --- the body document door ----------------------------------------------------

fn void readTheBodyDocumentOrWritesItsRejection() @test
{
    @pool()
    {
        resetTheExtractorRecording();
        HttpResponse scratchResponse = {};

        // A body that parses comes back whole; nothing is written.
        Request goodRequest = { .methodText = "POST", .targetPath = "/v1/orders", .httpVersionText = "HTTP/1.1" };
        char[13] goodBodyBytes = { '{', '"', 'a', '"', ':', '1', ',', '"', 'b', '"', ':', '2', '}' };
        goodRequest.bodyBytes = goodBodyBytes[..];
        Object*? bodyDocument = readTheBodyDocumentOrWriteTheRejection(&goodRequest, &scratchResponse, &recordTheInvalidError);
        assert(@ok(bodyDocument), "the good body parses");
        assert(theRecordedInvalidErrorCountForTheTest == 0, "nothing writes on the good body");

        // A body that does not parse answers the 400 invalid error with
        // the standard parse error message, and null comes back.
        resetTheExtractorRecording();
        Request badRequest = { .methodText = "POST", .targetPath = "/v1/orders", .httpVersionText = "HTTP/1.1" };
        char[9] badBodyBytes = { '{', '"', 'a', '"', ':', '1', ',', '}', ' ' };
        badRequest.bodyBytes = badBodyBytes[..];
        Object*? failedDocument = readTheBodyDocumentOrWriteTheRejection(&badRequest, &scratchResponse, &recordTheInvalidError);
        assert(!@ok(failedDocument), "the bad body refuses");
        assert(theRecordedInvalidErrorCountForTheTest == 1, "the invalid error writes");
        assert(theRecordedInvalidErrorMessageForTheTest == EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT, "the body-parse message");
    };
}
