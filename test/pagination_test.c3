module foundation::http;

import std::collections::maybe;

fn void keepsTheResultLimitWithinTheWindow() @test
{
	assert(keep_the_result_limit_within_range(maybe::EMPTY{long}, 50, 200) == 50, "the absent parameter takes the default");
	assert(keep_the_result_limit_within_range(maybe::EMPTY{long}, 50, 200) == 50, "the absent parameter ignores the requested value");
	assert(keep_the_result_limit_within_range(maybe::value{long}(10), 50, 200) == 10, "the in-window value rides");
	assert(keep_the_result_limit_within_range(maybe::value{long}(200), 50, 200) == 200, "the ceiling value rides");
	assert(keep_the_result_limit_within_range(maybe::value{long}(500), 50, 200) == 200, "the over-window value clamps to the maximum");
	assert(keep_the_result_limit_within_range(maybe::value{long}(-5), 50, 200) == 1, "the negative value clamps to one");
	assert(keep_the_result_limit_within_range(maybe::EMPTY{long}, 12, 300) == 12, "a caller default rides");
	assert(keep_the_result_limit_within_range(maybe::value{long}(99999), 12, 300) == 300, "a caller maximum clamps");
	assert(keep_the_result_limit_within_range(maybe::value{long}(10), 50, 0) == 1, "the flat ceiling still answers one page");
	assert(keep_the_result_limit_within_range(maybe::value{long}(10), 50, -7) == 1, "the negative ceiling still answers one page");
}

fn void answersHasMoreFromTheExtraRow() @test
{
	assert(!check_if_there_are_more_results(10, 10), "a full page is not more");
	assert(!check_if_there_are_more_results(5, 10), "a short page is not more");
	assert(!check_if_there_are_more_results(0, 10), "an empty page is not more");
	assert(check_if_there_are_more_results(11, 10), "the extra row is more");
	assert(check_if_there_are_more_results(101, 100), "the extra row is more at scale");
}
