module foundation::http;

import std::collections::object;
import std::core::string;

int the_recorded_rejection_status_for_the_test = 0;
String the_recorded_rejection_text_for_the_test;
int the_recorded_invalid_envelope_count_for_the_test = 0;
String the_recorded_invalid_envelope_message_for_the_test;

fn void record_the_rejection_text(HttpResponse* response, int status, String text)
{
	the_recorded_rejection_status_for_the_test = status;
	the_recorded_rejection_text_for_the_test = text;
}

fn void record_the_invalid_envelope(HttpResponse* response, String frozen_message)
{
	the_recorded_invalid_envelope_count_for_the_test = the_recorded_invalid_envelope_count_for_the_test + 1;
	the_recorded_invalid_envelope_message_for_the_test = frozen_message;
}

fn void reset_the_extractor_recording()
{
	the_recorded_rejection_status_for_the_test = 0;
	the_recorded_rejection_text_for_the_test = "";
	the_recorded_invalid_envelope_count_for_the_test = 0;
	the_recorded_invalid_envelope_message_for_the_test = "";
}

fn void answersTheMissingFieldRejection() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};
		String body_text = "{\"title\":\"sala\"}";
		write_the_json_body_missing_field_rejection(&scratch_response, "price", body_text, &record_the_rejection_text);
		assert(the_recorded_rejection_status_for_the_test == 400, "the missing field answers 400");
		assert(the_recorded_rejection_text_for_the_test == "Json deserialize error: missing field `price` at line 1 column 16", "the field is named and the position is pinned");
	};
}

fn void theMissingFieldPositionSkipsTheTrailingBlanks() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};
		write_the_json_body_missing_field_rejection(&scratch_response, "kind", "  {}  ", &record_the_rejection_text);
		assert(the_recorded_rejection_text_for_the_test == "Json deserialize error: missing field `kind` at line 1 column 4", "the position skips the trailing blanks");
		reset_the_extractor_recording();
		write_the_json_body_missing_field_rejection(&scratch_response, "kind", "   ", &record_the_rejection_text);
		assert(the_recorded_rejection_text_for_the_test == "Json deserialize error: missing field `kind` at line 1 column 0", "the blank body answers position zero");
	};
}

fn void namesTheFirstMissingFieldInOrder() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};
		String[3] required_field_texts = { "check_in_date", "listing_id", "client_id" };

		if (try body_document = parse_the_json_body_document("{\"a\":1}"))
		{
			assert(check_and_write_the_first_missing_body_field_rejection(body_document, "{}", required_field_texts[..], &scratch_response, &record_the_rejection_text), "the rejection writes");
		}
		else
		{
			assert(false, "the body parses");
		}
		assert(the_recorded_rejection_text_for_the_test.contains("missing field `check_in_date`"), "the first missing field in order");

		reset_the_extractor_recording();
		if (try null_body_document = parse_the_json_body_document("{\"check_in_date\":null}"))
		{
			assert(check_and_write_the_first_missing_body_field_rejection(null_body_document, "{}", required_field_texts[..], &scratch_response, &record_the_rejection_text), "the rejection writes");
		}
		else
		{
			assert(false, "the null-body parses");
		}
		assert(the_recorded_rejection_text_for_the_test.contains("missing field `listing_id`"), "null steps to the next absent");

		reset_the_extractor_recording();
		if (try full_body_document = parse_the_json_body_document("{\"check_in_date\":1,\"listing_id\":2,\"client_id\":3}"))
		{
			assert(!check_and_write_the_first_missing_body_field_rejection(full_body_document, "{}", required_field_texts[..], &scratch_response, &record_the_rejection_text), "nothing writes");
		}
		else
		{
			assert(false, "the full body parses");
		}
		assert(the_recorded_rejection_status_for_the_test == 0, "no status rode the passing walk");
	};
}

fn void answersTheQueryIntegerRejection() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};
		String[5] refused_query_texts = { "limit=", "limit=+5x", "limit=abc", "limit=%20", "limit=--1" };
		String[5] refused_core_texts = { "cannot parse integer from empty string", "invalid digit found in string", "invalid digit found in string", "invalid digit found in string", "invalid digit found in string" };
		foreach (query_index, refused_query_text : refused_query_texts)
		{
			Request request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = refused_query_text, .http_version = "HTTP/1.1" };
			long number_value = 0;
			assert(check_and_write_the_query_integer_parse_rejection(&request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "the rejection writes");
			assert(the_recorded_rejection_status_for_the_test == 400, "the refusal answers 400");
			assert(the_recorded_rejection_text_for_the_test.contains(refused_core_texts[query_index]), "the core ParseIntError text");
			assert(the_recorded_rejection_text_for_the_test.starts_with("Query deserialize error: "), "the ntex Query head, no field named");
			reset_the_extractor_recording();
		}

		Request overflow_request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "limit=99999999999999999999", .http_version = "HTTP/1.1" };
		long number_value = 0;
		assert(check_and_write_the_query_integer_parse_rejection(&overflow_request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "the overflow rejection writes");
		assert(the_recorded_rejection_text_for_the_test.contains("number too large"), "the too-large arm");

		reset_the_extractor_recording();
		Request underflow_request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "limit=-99999999999999999999", .http_version = "HTTP/1.1" };
		assert(check_and_write_the_query_integer_parse_rejection(&underflow_request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "the underflow rejection writes");
		assert(the_recorded_rejection_text_for_the_test.contains("number too small"), "the too-small arm");

		reset_the_extractor_recording();
		Request lone_sign_request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "limit=+", .http_version = "HTTP/1.1" };
		assert(check_and_write_the_query_integer_parse_rejection(&lone_sign_request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "the lone sign refuses");
		assert(the_recorded_rejection_text_for_the_test.contains("invalid digit found in string"), "the lone sign is a digit failure");

		reset_the_extractor_recording();
		Request out_of_window_request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "limit=500", .http_version = "HTTP/1.1" };
		assert(check_and_write_the_query_integer_parse_rejection(&out_of_window_request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "the out-of-window value refuses");
		assert(the_recorded_rejection_text_for_the_test.contains("number too large"), "500 is digit-legal but past the caller's window");
	};
}

fn void letsInWindowIntegersThrough() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};

		Request request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "limit=200", .http_version = "HTTP/1.1" };
		long number_value = 0;
		assert(!check_and_write_the_query_integer_parse_rejection(&request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "nothing writes");
		assert(number_value == 200, "the number lands");
		assert(the_recorded_rejection_status_for_the_test == 0, "no status rode the passing value");

		Request negative_request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "page=-3", .http_version = "HTTP/1.1" };
		long negative_value = 0;
		assert(!check_and_write_the_query_integer_parse_rejection(&negative_request, "page", -5, 5, &negative_value, &scratch_response, &record_the_rejection_text), "the negative in-window value passes");
		assert(negative_value == -3, "the negative number lands");

		Request minimum_request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "page=-9223372036854775808", .http_version = "HTTP/1.1" };
		long minimum_value = 0;
		assert(!check_and_write_the_query_integer_parse_rejection(&minimum_request, "page", THE_INT64_MINIMUM, 5, &minimum_value, &scratch_response, &record_the_rejection_text), "the INT64_MIN magnitude parses");
		assert(minimum_value == THE_INT64_MINIMUM, "the one magnitude without a positive twin lands whole");
	};
}

fn void theAbsentParameterLeavesTheDefault() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};
		Request request = { .method = "GET", .target_path = "/br/api/admin/listings", .query_string = "sort=quality", .http_version = "HTTP/1.1" };
		long number_value = 77;
		assert(!check_and_write_the_query_integer_parse_rejection(&request, "limit", 1, 200, &number_value, &scratch_response, &record_the_rejection_text), "the absent parameter passes");
		assert(number_value == 77, "the caller's default stands");
	};
}

fn void readTheBodyDocumentOrWritesItsRejection() @test
{
	@pool()
	{
		reset_the_extractor_recording();
		HttpResponse scratch_response = {};

		Request good_request = { .method = "POST", .target_path = "/br/api/bookings", .http_version = "HTTP/1.1" };
		char[13] good_body_bytes = { '{', '"', 'a', '"', ':', '1', ',', '"', 'b', '"', ':', '2', '}' };
		good_request.body_bytes = good_body_bytes[..];
		Object*? body_document = read_the_body_document_or_write_the_rejection(&good_request, &scratch_response, &record_the_invalid_envelope);
		assert(@ok(body_document), "the good body parses");
		assert(the_recorded_invalid_envelope_count_for_the_test == 0, "nothing writes on the good body");

		reset_the_extractor_recording();
		Request bad_request = { .method = "POST", .target_path = "/br/api/bookings", .http_version = "HTTP/1.1" };
		char[9] bad_body_bytes = { '{', '"', 'a', '"', ':', '1', ',', '}', ' ' };
		bad_request.body_bytes = bad_body_bytes[..];
		Object*? failed_document = read_the_body_document_or_write_the_rejection(&bad_request, &scratch_response, &record_the_invalid_envelope);
		assert(!@ok(failed_document), "the bad body refuses");
		assert(the_recorded_invalid_envelope_count_for_the_test == 1, "the invalid envelope writes");
		assert(the_recorded_invalid_envelope_message_for_the_test == EXTRACTOR_BODY_PARSE_FROZEN_MESSAGE_TEXT, "the frozen body-parse message");
	};
}
