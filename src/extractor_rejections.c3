module foundation::http;

import std::collections::object;
import std::core::ascii;
import std::core::string;
import std::math;
import json_c3;

const String EXTRACTOR_JSON_REJECTION_HEAD_TEXT = "Json deserialize error: missing field `";
const String EXTRACTOR_PARSE_EMPTY_TEXT     = "cannot parse integer from empty string";
const String EXTRACTOR_PARSE_INVALID_TEXT   = "invalid digit found in string";
const String EXTRACTOR_PARSE_TOO_LARGE_TEXT = "number too large to fit in target type";
const String EXTRACTOR_PARSE_TOO_SMALL_TEXT = "number too small to fit in target type";
const String EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT = "The request body is not valid JSON.";

const sz EXTRACTOR_REJECTION_TEXT_CAPACITY = 256;

alias ExtractorRejectionWriteFn = fn void(HttpResponse* response, int status, String text);
alias ExtractorInvalidEnvelopeFn = fn void(HttpResponse* response, String frozen_message);

fn long get_the_body_end_column(String body_bytes) @private
{
	return (long)body_bytes.trim_right().len;
}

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
	String rejection = string::tformat(
		"%s%s` at line 1 column %d",
		EXTRACTOR_JSON_REJECTION_HEAD_TEXT,
		field,
		get_the_body_end_column(body_bytes)
	);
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
	Object* body_document,
	String body_bytes,
	String[] required_fields,
	HttpResponse* response,
	ExtractorRejectionWriteFn write_the_rejection
)
{
	if (body_document == null)
	{
		return false;
	}
	foreach (String field : required_fields)
	{
		if (field.len == 0)
		{
			continue;
		}
		if (try body_document.get(field))
		{
			continue;
		}
		write_the_json_body_missing_field_rejection(response, field, body_bytes, write_the_rejection);
		return true;
	}
	return false;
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
	sz digit_run_byte_index = (parameter_value[0] == '+' || parameter_value[0] == '-') ? 1 : 0;
	String digit_run        = parameter_value[digit_run_byte_index..];
	bool is_digit_run_legal = digit_run.len != 0;
	foreach (digit_byte : digit_run)
	{
		if (!digit_byte.is_digit())
		{
			is_digit_run_legal = false;
			break;
		}
	}
	if (!is_digit_run_legal)
	{
		*out_parse_error = EXTRACTOR_PARSE_INVALID_TEXT;
		return false;
	}
	long? parsed_number = parameter_value.to_long();
	if (catch parsed_number)
	{
		*out_parse_error = parameter_value[0] == '-' ? EXTRACTOR_PARSE_TOO_SMALL_TEXT : EXTRACTOR_PARSE_TOO_LARGE_TEXT;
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

fn Object*? parse_the_json_body_document(String body_text) @private
{
	Object*? parsed_document = json_c3::parse_document(body_text);
	if (catch parsed_document)
	{
		return JSON_BODY_REFUSED~;
	}
	if (!parsed_document.is_map())
	{
		return JSON_BODY_REFUSED~;
	}
	return parsed_document;
}

fn Object*? read_the_body_document_or_write_the_rejection(
	Request* request,
	HttpResponse* response,
	ExtractorInvalidEnvelopeFn write_the_body_parse_rejection
)
{
	if (request == null)
	{
		return JSON_BODY_REFUSED~;
	}
	Object*? body_document = parse_the_json_body_document((String)request.body_bytes);
	if (catch body_document)
	{
		if (response != null && write_the_body_parse_rejection != null)
		{
			write_the_body_parse_rejection(response, EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT);
		}
		return JSON_BODY_REFUSED~;
	}
	return body_document;
}

excuse { JSON_BODY_REFUSED, }