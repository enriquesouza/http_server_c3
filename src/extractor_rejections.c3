module foundation::http;

import std::core::string;
import json_c3;

const String EXTRACTOR_JSON_REJECTION_HEAD_TEXT = "Json deserialize error: ";
const String EXTRACTOR_PARSE_EMPTY_TEXT     = "cannot parse integer from empty string";
const String EXTRACTOR_PARSE_INVALID_TEXT   = "invalid digit found in string";
const String EXTRACTOR_PARSE_TOO_LARGE_TEXT = "number too large to fit in target type";
const String EXTRACTOR_PARSE_TOO_SMALL_TEXT = "number too small to fit in target type";
const String EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT = "The request body is not valid JSON.";

const sz EXTRACTOR_REJECTION_TEXT_CAPACITY = 256;

alias ExtractorRejectionWriteFn = fn void(HttpResponse* response, int status, String text);

fn void write_the_json_body_missing_field_rejection(
	HttpResponse* response,
	String field,
	String body_bytes,
	ExtractorRejectionWriteFn write_the_rejection
)
{
	if (response == null || field.len == 0)
	{
		return;
	}
	String rejection = string::tformat("%s%s", EXTRACTOR_JSON_REJECTION_HEAD_TEXT, json_c3::missing_field_error_text(field, body_bytes));
	if (rejection.len >= EXTRACTOR_REJECTION_TEXT_CAPACITY)
	{
		return;
	}
	if (write_the_rejection != null)
	{
		write_the_rejection(response, 400, rejection);
	}
}

fn bool check_the_body_field_is_present(HttpResponse* response, bool is_present, String field_name, String body_text)
{
	if (is_present)
	{
		return true;
	}
	write_the_json_body_missing_field_rejection(response, field_name, body_text, &write_text_to_the_response);
	return false;
}

fn bool check_and_write_the_first_missing_body_field_rejection(
	String body_bytes,
	String[] required_fields,
	HttpResponse* response,
	ExtractorRejectionWriteFn write_the_rejection
)
{
	String absent_field = "";
	if (!json_c3::find_the_first_absent_field_in_json(body_bytes, required_fields, &absent_field))
	{
		return false;
	}
	write_the_json_body_missing_field_rejection(response, absent_field, body_bytes, write_the_rejection);
	return true;
}

fn bool parse_the_query_integer(
	String parameter_value,
	long minimum_value,
	long maximum_value,
	long* out_number,
	String* out_parse_error
) @private
{
	if (parameter_value.len == 0)
	{
		*out_parse_error = EXTRACTOR_PARSE_EMPTY_TEXT;
		return false;
	}
	String digit_run = parameter_value;
	if (parameter_value[0] == '+' || parameter_value[0] == '-')
	{
		digit_run = parameter_value[1..];
	}
	bool is_digit_run_legal = digit_run.len != 0 && array::@all(digit_run, fn bool (char digit_byte, sz index) => digit_byte.is_digit());
	if (!is_digit_run_legal)
	{
		*out_parse_error = EXTRACTOR_PARSE_INVALID_TEXT;
		return false;
	}
	long? parsed_number = parameter_value.to_long();
	if (catch parsed_number)
	{
		*out_parse_error = EXTRACTOR_PARSE_TOO_LARGE_TEXT;
		if (parameter_value[0] == '-')
		{
			*out_parse_error = EXTRACTOR_PARSE_TOO_SMALL_TEXT;
		}
		return false;
	}
	if (parsed_number < minimum_value)
	{
		*out_parse_error = EXTRACTOR_PARSE_TOO_SMALL_TEXT;
		return false;
	}
	if (parsed_number > maximum_value)
	{
		*out_parse_error = EXTRACTOR_PARSE_TOO_LARGE_TEXT;
		return false;
	}
	if (out_number != null)
	{
		*out_number = parsed_number;
	}
	return true;
}

fn bool check_and_write_the_query_integer_parse_rejection(
	Request* request,
	String parameter_name,
	long minimum_value,
	long maximum_value,
	long* out_number,
	HttpResponse* response,
	ExtractorRejectionWriteFn write_the_rejection
)
{
	if (request == null || parameter_name.len == 0 || response == null)
	{
		return false;
	}
	bool was_found         = false;
	String parameter_value = get_the_query_value(request, parameter_name, &was_found);
	if (!was_found)
	{
		return false;
	}
	String parse_error = "";
	if (parse_the_query_integer(parameter_value, minimum_value, maximum_value, out_number, &parse_error))
	{
		return false;
	}
	String rejection = string::tformat("Query deserialize error: %s", parse_error);
	if (rejection.len >= EXTRACTOR_REJECTION_TEXT_CAPACITY)
	{
		return false;
	}
	if (write_the_rejection != null)
	{
		write_the_rejection(response, 400, rejection);
	}
	return true;
}
