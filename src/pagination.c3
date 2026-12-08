module foundation::http;


import std::math;

const long PAGINATION_DEFAULT_PAGE_SIZE = 12;
const long PAGINATION_MAXIMUM_PAGE_SIZE = 300;


alias ListEnvelopeRenderFn = fn String?(
	String items_json,
	bool there_are_more_results,
	long count_total,
	long save_changes_result
);
alias ListPageWriteFn = fn void(HttpResponse* response, String envelope);
alias ListPageErrorFn = fn void(HttpResponse* response, String frozen_reason);

struct PaginationResponseSeam
{
	ListEnvelopeRenderFn render_the_envelope;
	ListPageWriteFn write_the_plain_json_ok;
	ListPageErrorFn write_the_internal_error;
}

const String PAGINATION_INTERNAL_ERROR_REASON_TEXT = "An error occurred.";


fn long keep_the_result_limit_within_range(long requested_limit, long default_limit, long maximum_limit, bool has_requested_limit)
{
	long ceiling_limit = math::max(maximum_limit, 1L);
	long chosen_limit  = has_requested_limit ? requested_limit : default_limit;
	return math::clamp(chosen_limit, 1L, ceiling_limit);
}

fn bool check_if_there_are_more_results(long fetched_count, long limit)
{
	return fetched_count > limit;
}


fn String? create_the_list_envelope_with_save_marker(
	String items_json,
	bool there_are_more_results,
	long count_total,
	long save_changes_result,
	ListEnvelopeRenderFn render_the_envelope
) @private
{
	if (render_the_envelope == null)
	{
		return PAGINATION_ENVELOPE_REFUSED~;
	}
	String items_json_for_envelope = items_json.len > 0 ? items_json : "";
	return render_the_envelope(items_json_for_envelope, there_are_more_results, count_total, save_changes_result);
}

fn String? create_the_list_envelope(
	String items_json,
	bool there_are_more_results,
	long count_total,
	ListEnvelopeRenderFn render_the_envelope
)
{
	return create_the_list_envelope_with_save_marker(items_json, there_are_more_results, count_total, 0, render_the_envelope);
}

fn String? create_the_administrator_list_envelope(
	String items_json,
	bool there_are_more_results,
	long count_total,
	ListEnvelopeRenderFn render_the_envelope
)
{
	return create_the_list_envelope_with_save_marker(items_json, there_are_more_results, count_total, 1, render_the_envelope);
}

fn String create_the_list_envelope_or_empty(String items_json, bool there_are_more_results, long count_total)
{
	String? envelope_maybe = create_the_list_envelope(
		items_json,
		there_are_more_results,
		count_total,
		&create_the_envelope_with_markers
	);
	return @ok(envelope_maybe) ? envelope_maybe!! : "";
}

fn void write_the_rendered_envelope_to_the_response(
	HttpResponse* response,
	String envelope,
	PaginationResponseSeam seam
) @private
{
	if (seam.write_the_plain_json_ok != null)
	{
		seam.write_the_plain_json_ok(response, envelope);
	}
}

fn void write_the_pagination_internal_error(HttpResponse* response, PaginationResponseSeam seam) @private
{
	if (seam.write_the_internal_error != null)
	{
		seam.write_the_internal_error(response, PAGINATION_INTERNAL_ERROR_REASON_TEXT);
	}
}

fn void write_the_list_page_to_the_response(
	HttpResponse* response,
	String items_json,
	bool there_are_more_results,
	long count_total,
	PaginationResponseSeam seam
)
{
	String? envelope_option = create_the_list_envelope(items_json, there_are_more_results, count_total, seam.render_the_envelope);
	if (!@ok(envelope_option))
	{
		write_the_pagination_internal_error(response, seam);
		return;
	}
	write_the_rendered_envelope_to_the_response(response, envelope_option!!, seam);
}

fn void write_the_administrator_list_page_to_the_response(
	HttpResponse* response,
	String items_json,
	bool there_are_more_results,
	long count_total,
	PaginationResponseSeam seam
)
{
	String? envelope_option = create_the_administrator_list_envelope(
		items_json,
		there_are_more_results,
		count_total,
		seam.render_the_envelope
	);
	if (!@ok(envelope_option))
	{
		write_the_pagination_internal_error(response, seam);
		return;
	}
	write_the_rendered_envelope_to_the_response(response, envelope_option!!, seam);
}

fn void write_the_administrator_empty_list_page_to_the_response(HttpResponse* response, PaginationResponseSeam seam)
{
	String? envelope_option = create_the_administrator_list_envelope("[]", false, 0, seam.render_the_envelope);
	if (!@ok(envelope_option))
	{
		write_the_pagination_internal_error(response, seam);
		return;
	}
	write_the_rendered_envelope_to_the_response(response, envelope_option!!, seam);
}

excuse { PAGINATION_ENVELOPE_REFUSED, }