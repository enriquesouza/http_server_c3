module http_server;

// pagination_test.c3 — regression suite for generic pagination helpers.

fn void keepsTheResultLimitWithinTheWindow() @test
{
    assert(keepTheResultLimitWithinRange(0, 50, 200, false) == 50, "the absent parameter takes the default");
    assert(keepTheResultLimitWithinRange(70, 50, 200, false) == 50, "the absent parameter ignores the requested value");

    assert(keepTheResultLimitWithinRange(10, 50, 200, true) == 10, "the in-window value rides");
    assert(keepTheResultLimitWithinRange(200, 50, 200, true) == 200, "the ceiling value rides");

    assert(keepTheResultLimitWithinRange(500, 50, 200, true) == 200, "the over-window value clamps to the maximum");
    assert(keepTheResultLimitWithinRange(-5, 50, 200, true) == 1, "the negative value clamps to one");
    assert(keepTheResultLimitWithinRange(0, 12, 300, false) == 12, "a caller default rides");
    assert(keepTheResultLimitWithinRange(99999, 12, 300, true) == 300, "a caller maximum clamps");
    assert(keepTheResultLimitWithinRange(10, 50, 0, true) == 1, "the flat ceiling still answers one page");
    assert(keepTheResultLimitWithinRange(10, 50, -7, true) == 1, "the negative ceiling still answers one page");
}

fn void answersHasMoreFromTheExtraRow() @test
{
    assert(!checkIfThereAreMoreResults(10, 10), "a full page is not more");
    assert(!checkIfThereAreMoreResults(5, 10), "a short page is not more");
    assert(!checkIfThereAreMoreResults(0, 10), "an empty page is not more");
    assert(checkIfThereAreMoreResults(11, 10), "the extra row is more");
    assert(checkIfThereAreMoreResults(101, 100), "the extra row is more at scale");
}
