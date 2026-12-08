module foundation::http;

import std::core::string;

long the_recorded_save_changes_result_for_the_test = -1;
bool the_recorded_has_more_for_the_test = false;
long the_recorded_count_total_for_the_test = -1;
String the_recorded_items_json_for_the_test = "";
int the_recorded_write_count_for_the_test = 0;
int the_recorded_error_count_for_the_test = 0;
String? the_recorded_error_reason_for_the_test;

fn String? record_the_envelope_render(String items_json, bool there_are_more_results, long count_total, long save_changes_result)
{
	the_recorded_items_json_for_the_test = items_json;
	the_recorded_has_more_for_the_test = there_are_more_results;
	the_recorded_count_total_for_the_test = count_total;
	the_recorded_save_changes_result_for_the_test = save_changes_result;
	return string::tformat("envelope:%d", (int)save_changes_result);
}

fn void record_the_plain_json_write(HttpResponse* response, String envelope)
{
	the_recorded_write_count_for_the_test = the_recorded_write_count_for_the_test + 1;
}

fn void record_the_pagination_internal_error(HttpResponse* response, String frozen_reason)
{
	the_recorded_error_count_for_the_test = the_recorded_error_count_for_the_test + 1;
	the_recorded_error_reason_for_the_test = frozen_reason;
}

fn void reset_the_pagination_recording()
{
	the_recorded_save_changes_result_for_the_test = -1;
	the_recorded_has_more_for_the_test = false;
	the_recorded_count_total_for_the_test = -1;
	the_recorded_items_json_for_the_test = "";
	the_recorded_write_count_for_the_test = 0;
	the_recorded_error_count_for_the_test = 0;
	the_recorded_error_reason_for_the_test = "";
}

fn PaginationResponseSeam make_the_recording_seam()
{
	PaginationResponseSeam seam;
	seam.render_the_envelope = &record_the_envelope_render;
	seam.write_the_plain_json_ok = &record_the_plain_json_write;
	seam.write_the_internal_error = &record_the_pagination_internal_error;
	return seam;
}

fn void keepsTheResultLimitWithinTheWindow() @test
{
	assert(keep_the_result_limit_within_range(0, 50, 200, false) == 50, "the absent parameter takes the default");
	assert(keep_the_result_limit_within_range(70, 50, 200, false) == 50, "the absent parameter ignores the requested value");
	assert(keep_the_result_limit_within_range(10, 50, 200, true) == 10, "the in-window value rides");
	assert(keep_the_result_limit_within_range(200, 50, 200, true) == 200, "the ceiling value rides");
	assert(keep_the_result_limit_within_range(500, 50, 200, true) == 200, "the over-window value clamps to the maximum");
	assert(keep_the_result_limit_within_range(-5, 50, 200, true) == 1, "the negative value clamps to one");
	assert(keep_the_result_limit_within_range(0, PAGINATION_DEFAULT_PAGE_SIZE, PAGINATION_MAXIMUM_PAGE_SIZE, false) == 12, "the shipped default");
	assert(keep_the_result_limit_within_range(99999, PAGINATION_DEFAULT_PAGE_SIZE, PAGINATION_MAXIMUM_PAGE_SIZE, true) == 300, "the shipped maximum");
	assert(keep_the_result_limit_within_range(10, 50, 0, true) == 1, "the flat ceiling still answers one page");
	assert(keep_the_result_limit_within_range(10, 50, -7, true) == 1, "the negative ceiling still answers one page");
}

fn void answersHasMoreFromTheExtraRow() @test
{
	assert(!check_if_there_are_more_results(10, 10), "a full page is not more");
	assert(!check_if_there_are_more_results(5, 10), "a short page is not more");
	assert(!check_if_there_are_more_results(0, 10), "an empty page is not more");
	assert(check_if_there_are_more_results(11, 10), "the extra row is more");
	assert(check_if_there_are_more_results(101, 100), "the extra row is more at scale");
}

fn void theSearchListPageCarriesTheZeroSaveMarker() @test
{
	@pool()
	{
		reset_the_pagination_recording();
		HttpResponse scratch_response = {};
		PaginationResponseSeam seam = make_the_recording_seam();
		write_the_list_page_to_the_response(&scratch_response, "[{\"id\":1}]", true, 42, seam);
		assert(the_recorded_save_changes_result_for_the_test == 0, "the search envelope keeps the explicit zero");
		assert(the_recorded_has_more_for_the_test, "has_more rides the decision");
		assert(the_recorded_count_total_for_the_test == 42, "the count total is the page's window total");
		assert(the_recorded_items_json_for_the_test == "[{\"id\":1}]", "the items text rides unchanged");
		assert(the_recorded_write_count_for_the_test == 1, "one ok write");
		assert(the_recorded_error_count_for_the_test == 0, "no internal error");
	};
}

fn void theAdministratorListPageCarriesTheOneSaveMarker() @test
{
	@pool()
	{
		reset_the_pagination_recording();
		HttpResponse scratch_response = {};
		PaginationResponseSeam seam = make_the_recording_seam();
		write_the_administrator_list_page_to_the_response(&scratch_response, "[{\"id\":2}]", false, 1, seam);
		assert(the_recorded_save_changes_result_for_the_test == 1, "the administrator envelope answers saved");
		assert(!the_recorded_has_more_for_the_test, "has_more rides the decision");
		assert(the_recorded_write_count_for_the_test == 1, "one ok write");
	};
}

fn void theEmptyPageRendersTheBareArray() @test
{
	@pool()
	{
		reset_the_pagination_recording();
		HttpResponse scratch_response = {};
		PaginationResponseSeam seam = make_the_recording_seam();
		write_the_administrator_empty_list_page_to_the_response(&scratch_response, seam);
		assert(the_recorded_save_changes_result_for_the_test == 1, "the empty page is the administrator shape");
		assert(!the_recorded_has_more_for_the_test, "the empty page has no more");
		assert(the_recorded_count_total_for_the_test == 0, "the empty page counts nothing");
		assert(the_recorded_items_json_for_the_test == "[]", "the bare empty array");
		assert(the_recorded_write_count_for_the_test == 1, "one ok write");
	};
}

fn void theAbsentItemsKeepTheNullResult() @test
{
	@pool()
	{
		reset_the_pagination_recording();
		HttpResponse scratch_response = {};
		PaginationResponseSeam seam = make_the_recording_seam();
		write_the_list_page_to_the_response(&scratch_response, "", false, 0, seam);
		assert(the_recorded_items_json_for_the_test == "", "absent items ride the empty text");
		assert(the_recorded_write_count_for_the_test == 1, "the envelope still writes");
	};
}

fn void theNullRenderAnswersTheInternalError() @test
{
	@pool()
	{
		reset_the_pagination_recording();
		HttpResponse scratch_response = {};
		PaginationResponseSeam broken_seam;
		broken_seam.render_the_envelope = null;
		broken_seam.write_the_plain_json_ok = &record_the_plain_json_write;
		broken_seam.write_the_internal_error = &record_the_pagination_internal_error;
		write_the_list_page_to_the_response(&scratch_response, "[]", false, 0, broken_seam);
		assert(the_recorded_error_count_for_the_test == 1, "the nil envelope answers the internal error");
		assert(@ok(the_recorded_error_reason_for_the_test) && the_recorded_error_reason_for_the_test!! == PAGINATION_INTERNAL_ERROR_REASON_TEXT, "the frozen internal-error reason");
		assert(the_recorded_write_count_for_the_test == 0, "no ok write rides the refusal");
	};
}
