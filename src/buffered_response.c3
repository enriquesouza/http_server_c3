module foundation::http;


import json_c3;

struct Envelope
{
    String* error_message;
    String* result @tag("json_raw", true);
    bool has_more;
    long count_total;
    long save_changes_result;
    String type;
}

fn String render_the_envelope(Envelope* envelope)
{
    return json_c3::to_json{Envelope}(envelope);
}

fn String render_the_error_envelope(String message)
{
    Envelope envelope = { .error_message = &message, .has_more = false, .count_total = 0, .save_changes_result = 0, .type = "" };
    return render_the_envelope(&envelope);
}

fn String? create_the_envelope_with_markers(String result_json, bool there_are_more_results, long count_total, long save_changes_result)
{
    String* result_slot = result_json.len > 0 ? &result_json : null;
    Envelope envelope = { .result = result_slot, .has_more = there_are_more_results, .count_total = count_total, .save_changes_result = save_changes_result, .type = "" };
    return render_the_envelope(&envelope);
}