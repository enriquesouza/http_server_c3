module http_server;

// pagination_test.c3 — regression suite for the ONE pagination home. Port of
// api_c/tests/test_pagination.c (118 lines; the munit harness traded for the
// C3 @test runners, every case kept).
//
// The C twin tested the page writers through createTheResponse and read the
// envelope bytes back out of the response body. Here the writers ride the
// RESPONSE SEAM (see pagination.c3): the suite plugs a recording render and
// recording write doors and pins the DECISIONS the doors carry — the save
// marker each family passes, the has_more and count totals, the empty page's
// bare "[]", and the nil-envelope internal-error arm. The envelope BYTES
// themselves are buffered_response.c3's contract (the ONE render home), so
// the render's own output is not re-asserted here.

import std::core::string;

// --- the recording seam ------------------------------------------------------

// What the last seam calls carried; the suite reads these where the C twin
// read the response body bytes.
long theRecordedSaveChangesResultForTheTest = -1;
bool theRecordedHasMoreForTheTest = false;
long theRecordedCountTotalForTheTest = -1;
String theRecordedItemsJsonForTheTest = "";
int theRecordedWriteCountForTheTest = 0;
int theRecordedErrorCountForTheTest = 0;
String? theRecordedErrorReasonForTheTest;

fn String? recordTheEnvelopeRender(String itemsJsonText, bool thereAreMoreResults, long countTotal, long saveChangesResult)
{
    theRecordedItemsJsonForTheTest = itemsJsonText;
    theRecordedHasMoreForTheTest = thereAreMoreResults;
    theRecordedCountTotalForTheTest = countTotal;
    theRecordedSaveChangesResultForTheTest = saveChangesResult;
    // The render's answer echoes the save marker the C twin's real envelope
    // carries; the bytes themselves are buffered_response.c3's contract.
    return string::tformat("envelope:%d", (int)saveChangesResult);
}

fn void recordThePlainJsonWrite(HttpResponse* response, String envelopeText)
{
    theRecordedWriteCountForTheTest = theRecordedWriteCountForTheTest + 1;
}

fn void recordTheInternalError(HttpResponse* response, String frozenReasonText)
{
    theRecordedErrorCountForTheTest = theRecordedErrorCountForTheTest + 1;
    theRecordedErrorReasonForTheTest = frozenReasonText;
}

fn void resetThePaginationRecording()
{
    theRecordedSaveChangesResultForTheTest = -1;
    theRecordedHasMoreForTheTest = false;
    theRecordedCountTotalForTheTest = -1;
    theRecordedItemsJsonForTheTest = "";
    theRecordedWriteCountForTheTest = 0;
    theRecordedErrorCountForTheTest = 0;
    theRecordedErrorReasonForTheTest = "";
}

fn PaginationResponseSeam makeTheRecordingSeam()
{
    PaginationResponseSeam seam;
    seam.renderTheEnvelope = &recordTheEnvelopeRender;
    seam.writeThePlainJsonOk = &recordThePlainJsonWrite;
    seam.writeTheInternalError = &recordTheInternalError;
    return seam;
}

// --- the pure doors ------------------------------------------------------------

fn void keepsTheResultLimitWithinTheWindow() @test
{
    // Absent parameter falls to the default (the Option unwrap arm).
    assert(keepTheResultLimitWithinRange(0, 50, 200, false) == 50, "the absent parameter takes the default");
    assert(keepTheResultLimitWithinRange(70, 50, 200, false) == 50, "the absent parameter ignores the requested value");

    // A present in-window value rides as asked.
    assert(keepTheResultLimitWithinRange(10, 50, 200, true) == 10, "the in-window value rides");
    assert(keepTheResultLimitWithinRange(200, 50, 200, true) == 200, "the ceiling value rides");

    // A present over-window value clamps to the maximum; a negative one to
    // 1 — limits.rs clamp_limit clamps INTO [1, ceiling] (the ceiling never
    // drops below 1; zero answers one page, never an empty page).
    assert(keepTheResultLimitWithinRange(500, 50, 200, true) == 200, "the over-window value clamps to the maximum");
    assert(keepTheResultLimitWithinRange(-5, 50, 200, true) == 1, "the negative value clamps to one");
    // The shipped search numbers.
    assert(keepTheResultLimitWithinRange(0, PAGINATION_DEFAULT_PAGE_SIZE, PAGINATION_MAXIMUM_PAGE_SIZE, false) == 12, "the shipped default");
    assert(keepTheResultLimitWithinRange(99999, PAGINATION_DEFAULT_PAGE_SIZE, PAGINATION_MAXIMUM_PAGE_SIZE, true) == 300, "the shipped maximum");
    // A maximum below 1 answers 1 rather than panicking.
    assert(keepTheResultLimitWithinRange(10, 50, 0, true) == 1, "the flat ceiling still answers one page");
    assert(keepTheResultLimitWithinRange(10, 50, -7, true) == 1, "the negative ceiling still answers one page");
}

fn void answersHasMoreFromTheExtraRow() @test
{
    // The fetch takes limit+1 rows: more exist exactly when the fetch
    // answered more than the page carries.
    assert(!checkIfThereAreMoreResults(10, 10), "a full page is not more");
    assert(!checkIfThereAreMoreResults(5, 10), "a short page is not more");
    assert(!checkIfThereAreMoreResults(0, 10), "an empty page is not more");
    assert(checkIfThereAreMoreResults(11, 10), "the extra row is more");
    assert(checkIfThereAreMoreResults(101, 100), "the extra row is more at scale");
}

// --- the envelope doors through the seam ----------------------------------------

fn void theSearchListPageCarriesTheZeroSaveMarker() @test
{
    @pool()
    {
        resetThePaginationRecording();
        HttpResponse scratchResponse = {};
        PaginationResponseSeam seam = makeTheRecordingSeam();

        writeTheListPageToTheResponse(&scratchResponse, "[{\"id\":1}]", true, 42, seam);
        // The search page is the search shape: save_changes_result 0
        // (search.rs:231 spells it).
        assert(theRecordedSaveChangesResultForTheTest == 0, "the search envelope keeps the explicit zero");
        assert(theRecordedHasMoreForTheTest, "has_more rides the decision");
        assert(theRecordedCountTotalForTheTest == 42, "the count total is the page's window total");
        assert(theRecordedItemsJsonForTheTest == "[{\"id\":1}]", "the items text rides unchanged");
        assert(theRecordedWriteCountForTheTest == 1, "one ok write");
        assert(theRecordedErrorCountForTheTest == 0, "no internal error");
    };
}

fn void theAdministratorListPageCarriesTheOneSaveMarker() @test
{
    @pool()
    {
        resetThePaginationRecording();
        HttpResponse scratchResponse = {};
        PaginationResponseSeam seam = makeTheRecordingSeam();

        writeTheAdministratorListPageToTheResponse(&scratchResponse, "[{\"id\":2}]", false, 1, seam);
        // The administrator envelope derives from the ok constructor: every
        // admin family list page answers "saved".
        assert(theRecordedSaveChangesResultForTheTest == 1, "the administrator envelope answers saved");
        assert(!theRecordedHasMoreForTheTest, "has_more rides the decision");
        assert(theRecordedWriteCountForTheTest == 1, "one ok write");
    };
}

fn void theEmptyPageRendersTheBareArray() @test
{
    @pool()
    {
        resetThePaginationRecording();
        HttpResponse scratchResponse = {};
        PaginationResponseSeam seam = makeTheRecordingSeam();

        writeTheAdministratorEmptyListPageToTheResponse(&scratchResponse, seam);
        // The empty page is the administrator shape over the bare items
        // array: has_more false, count_total 0, save_changes_result 1 (the
        // Rust empty_page builds EnvelopeJson::list, not the search
        // envelope).
        assert(theRecordedSaveChangesResultForTheTest == 1, "the empty page is the administrator shape");
        assert(!theRecordedHasMoreForTheTest, "the empty page has no more");
        assert(theRecordedCountTotalForTheTest == 0, "the empty page counts nothing");
        assert(theRecordedItemsJsonForTheTest == "[]", "the bare empty array");
        assert(theRecordedWriteCountForTheTest == 1, "one ok write");
    };
}

fn void theAbsentItemsKeepTheNullResult() @test
{
    @pool()
    {
        resetThePaginationRecording();
        HttpResponse scratchResponse = {};
        PaginationResponseSeam seam = makeTheRecordingSeam();

        // The nil-or-empty guard the inline render carried: an absent page
        // rides as the empty text (c3c 0.8.6 rejects optional parameters, so
        // absent travels as ""), never as a mangled envelope — the C twin's
        // nil and empty both answered "result null".
        writeTheListPageToTheResponse(&scratchResponse, "", false, 0, seam);
        assert(theRecordedItemsJsonForTheTest == "", "absent items ride the empty text");
        assert(theRecordedWriteCountForTheTest == 1, "the envelope still writes");
    };
}

fn void theNullRenderAnswersTheInternalError() @test
{
    @pool()
    {
        resetThePaginationRecording();
        HttpResponse scratchResponse = {};
        PaginationResponseSeam brokenSeam;
        brokenSeam.renderTheEnvelope = null;
        brokenSeam.writeThePlainJsonOk = &recordThePlainJsonWrite;
        brokenSeam.writeTheInternalError = &recordTheInternalError;

        writeTheListPageToTheResponse(&scratchResponse, "[]", false, 0, brokenSeam);
        assert(theRecordedErrorCountForTheTest == 1, "the nil envelope answers the internal error");
        assert(@ok(theRecordedErrorReasonForTheTest) && theRecordedErrorReasonForTheTest!! == PAGINATION_INTERNAL_ERROR_REASON_TEXT, "the frozen internal-error reason");
        assert(theRecordedWriteCountForTheTest == 0, "no ok write rides the refusal");
    };
}
