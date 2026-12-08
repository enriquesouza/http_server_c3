module foundation::http;


import std::collections::object;
import std::core::ascii;
import std::core::string;
import std::encoding::json;
import std::math;


const String EXTRACTOR_JSON_REJECTION_HEAD_TEXT = "Json deserialize error: missing field `";

const sz EXTRACTOR_REJECTION_TEXT_CAPACITY = 256;

const String EXTRACTOR_PARSE_EMPTY_TEXT     = "cannot parse integer from empty string";
const String EXTRACTOR_PARSE_INVALID_TEXT   = "invalid digit found in string";
const String EXTRACTOR_PARSE_TOO_LARGE_TEXT = "number too large to fit in target type";
const String EXTRACTOR_PARSE_TOO_SMALL_TEXT = "number too small to fit in target type";

const ulong EXTRACTOR_MAXIMUM_MAGNITUDE = 9223372036854775808UL;

const sz EXTRACTOR_JSON_MAXIMUM_NESTING_DEPTH = 127;

const String EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT = "The request body is not valid JSON.";


alias ExtractorRejectionWriteFn = fn void(HttpResponse* response, int status, String text);
alias ExtractorInvalidEnvelopeFn = fn void(HttpResponse* response, String frozen_message);

fn long get_the_body_end_column(String body_bytes) @private
{
	sz trailing_blank_byte_count = body_bytes.len - body_bytes.trim_right().len;
	return (long)(body_bytes.len - trailing_blank_byte_count);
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

fn bool parse_the_signed_digits(
	String digit_run,
	bool is_negative,
	long minimum_value,
	long maximum_value,
	long* out_number,
	String* out_parse_error
) @private
{
	ulong magnitude                = 0;
	bool is_past_the_magnitude_ceiling = false;
	foreach (digit_byte : digit_run)
	{
		if (!digit_byte.is_digit())
		{
			*out_parse_error = EXTRACTOR_PARSE_INVALID_TEXT;
			return true;
		}
		ulong digit_value = (ulong)(digit_byte - '0');
		if (magnitude > (EXTRACTOR_MAXIMUM_MAGNITUDE - digit_value) / 10)
		{
			is_past_the_magnitude_ceiling = true;
			continue;
		}
		magnitude = magnitude * 10 + digit_value;
	}
	if (is_past_the_magnitude_ceiling)
	{
		*out_parse_error = is_negative ? EXTRACTOR_PARSE_TOO_SMALL_TEXT : EXTRACTOR_PARSE_TOO_LARGE_TEXT;
		return true;
	}
	if (is_negative)
	{
		ulong negative_limit = minimum_value == THE_INT64_MINIMUM ? EXTRACTOR_MAXIMUM_MAGNITUDE
			: (ulong)(-(minimum_value + 1)) + 1;
		if (magnitude > negative_limit)
		{
			*out_parse_error = EXTRACTOR_PARSE_TOO_SMALL_TEXT;
			return true;
		}
		*out_number = magnitude == EXTRACTOR_MAXIMUM_MAGNITUDE ? THE_INT64_MINIMUM : -(long)magnitude;
		return false;
	}
	if (magnitude > (ulong)maximum_value)
	{
		*out_parse_error = EXTRACTOR_PARSE_TOO_LARGE_TEXT;
		return true;
	}
	*out_number = (long)magnitude;
	return false;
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
	long parsed       = 0;
	if (parameter_value.len == 0)
	{
		parse_error = EXTRACTOR_PARSE_EMPTY_TEXT;
	}
	else
	{
		sz digit_run_byte_index = 0;
		bool is_negative      = false;
		if (parameter_value[0] == '+' || parameter_value[0] == '-')
		{
			is_negative = parameter_value[0] == '-';
			digit_run_byte_index = 1;
		}
		String digit_run = parameter_value[digit_run_byte_index..];
		if (digit_run.len == 0)
		{
			parse_error = EXTRACTOR_PARSE_INVALID_TEXT;
		}
		else if (!parse_the_signed_digits(
			digit_run,
			is_negative,
			minimum_value,
			maximum_value,
			&parsed,
			&parse_error
		) && out_number != null)
		{
			*out_number = parsed;
		}
	}
	if (parse_error.len == 0)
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

fn bool check_if_the_json_nesting_stays_within_the_serde_limit(String text) @private
{
	sz nesting_depth        = 0;
	bool inside_string      = false;
	bool next_byte_is_escaped = false;
	foreach (single_byte : text)
	{
		if (inside_string)
		{
			if (next_byte_is_escaped)
			{
				next_byte_is_escaped = false;
			}
			else if (single_byte == '\\')
			{
				next_byte_is_escaped = true;
			}
			else if (single_byte == '"')
			{
				inside_string = false;
			}
			continue;
		}
		if (single_byte == '"')
		{
			inside_string = true;
		}
		else if (single_byte == '[' || single_byte == '{')
		{
			nesting_depth = nesting_depth + 1;
			if (nesting_depth > EXTRACTOR_JSON_MAXIMUM_NESTING_DEPTH)
			{
				return false;
			}
		}
		else if (single_byte == ']' || single_byte == '}')
		{
			if (nesting_depth == 0)
			{
				return false;
			}
			nesting_depth = nesting_depth - 1;
		}
	}
	return true;
}

fn Object*? parse_the_json_body_document(String body_text) @private
{
	if (body_text.len == 0 || !check_if_the_json_nesting_stays_within_the_serde_limit(body_text))
	{
		return JSON_BODY_REFUSED~;
	}
	json::max_depth = (int)(EXTRACTOR_JSON_MAXIMUM_NESTING_DEPTH + 1);
	Object*? parsed_document = json::parse(tmem, body_text, JsonFlavor.JSON);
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