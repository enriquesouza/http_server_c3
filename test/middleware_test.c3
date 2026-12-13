module foundation::http;

import std::core::string;
import std::time;

String[16] the_recorded_cors_stamp_texts;
int the_recorded_cors_stamp_count = 0;
int the_recorded_status_write_for_the_test = 0;
int the_carries_a_status_answer_for_the_test = 0;
int the_clear_body_count_for_the_test = 0;
String the_recorded_access_log_line_for_the_test;

fn void record_the_cors_header(HttpResponse* response, String name, String value)
{
	if (the_recorded_cors_stamp_count < 16)
	{
		the_recorded_cors_stamp_texts[the_recorded_cors_stamp_count] = string::tformat("%s=%s", name, value);
		the_recorded_cors_stamp_count = the_recorded_cors_stamp_count + 1;
	}
}

fn void record_the_cors_status(HttpResponse* response, int status)
{
	the_recorded_status_write_for_the_test = status;
}

fn bool answer_the_carries_a_status(HttpResponse* response)
{
	return the_carries_a_status_answer_for_the_test != 0;
}

fn void record_the_cors_body_clear(HttpResponse* response)
{
	the_clear_body_count_for_the_test = the_clear_body_count_for_the_test + 1;
}

fn void record_the_access_log_line(String line)
{
	the_recorded_access_log_line_for_the_test = line;
}

fn CorsResponseSeam make_the_recording_cors_seam()
{
	CorsResponseSeam seam;
	seam.write_the_header = &record_the_cors_header;
	seam.write_the_status = &record_the_cors_status;
	seam.carries_a_status = &answer_the_carries_a_status;
	seam.clear_the_body = &record_the_cors_body_clear;
	return seam;
}

fn void reset_the_middleware_recording()
{
	the_recorded_cors_stamp_count = 0;
	the_recorded_status_write_for_the_test = 0;
	the_carries_a_status_answer_for_the_test = 0;
	the_clear_body_count_for_the_test = 0;
	the_recorded_access_log_line_for_the_test = "";
}

fn void fill_the_middleware_request(Request* request, HeaderPair[] header_pair_block, String method, String origin, bool carries_the_preflight_header)
{
	request.method = method;
	request.target_path = "/v1/items";
	request.http_version = HttpVersion.HTTP_1_1;
	sz header_count = 0;
	if (origin.len > 0)
	{
		header_pair_block[header_count] = { .name = "origin", .header_value = origin };
		header_count = header_count + 1;
	}
	if (carries_the_preflight_header)
	{
		header_pair_block[header_count] = { .name = "access-control-request-method", .header_value = "GET" };
		header_count = header_count + 1;
	}
	request.header_pairs = header_pair_block[:header_count];
}

fn String cors_stamp(int stamp_index)
{
	return the_recorded_cors_stamp_texts[stamp_index];
}

fn bool check_if_the_text_is_thirty_two_lowercase_hex(String text)
{
	if (text.len != 32)
	{
		return false;
	}
	foreach (text_byte : text)
	{
		bool is_digit = text_byte >= '0' && text_byte <= '9';
		bool is_lower_hex = text_byte >= 'a' && text_byte <= 'f';
		if (!is_digit && !is_lower_hex)
		{
			return false;
		}
	}
	return true;
}

fn void theRequestIdIsFreshAndThirtyTwoLowercaseHex() @test
{
	@pool()
	{
		String first_identity = create_the_request_id(tmem);
		assert(check_if_the_text_is_thirty_two_lowercase_hex(first_identity), "32 lowercase hex chars: 8 seed bytes + 8 sequence bytes");
		String second_identity = create_the_request_id(tmem);
		assert(check_if_the_text_is_thirty_two_lowercase_hex(second_identity), "the shape holds on every call");
		assert(first_identity != second_identity, "fresh per response: the sequence rotates the id");
		assert(first_identity[:2] == second_identity[:2], "the high byte stays the boot prefix");
		assert(first_identity[28..31] != second_identity[28..31], "the low bytes tick with the sequence");
	};
}

fn void thePreflightQuestionNeedsOptionsAndTheHeader() @test
{
	@pool()
	{
		HeaderPair[2] preflight_header_pairs;
		Request preflight_request;
		fill_the_middleware_request(&preflight_request, preflight_header_pairs[..], "OPTIONS", "https://example.com", true);
		assert(check_if_the_request_is_a_preflight(&preflight_request), "OPTIONS with the request-method header is a preflight");

		HeaderPair[1] plain_header_pairs;
		Request plain_request;
		fill_the_middleware_request(&plain_request, plain_header_pairs[..], "GET", "https://example.com", false);
		assert(!check_if_the_request_is_a_preflight(&plain_request), "GET is never a preflight");

		HeaderPair[1] bare_header_pairs;
		Request bare_options_request;
		fill_the_middleware_request(&bare_options_request, bare_header_pairs[..], "OPTIONS", "", false);
		assert(!check_if_the_request_is_a_preflight(&bare_options_request), "OPTIONS without the header is no preflight");

		assert(!check_if_the_request_is_a_preflight(null), "the null request is no preflight");
	};
}

fn void theCorsPolicyDefaultsAreNeutralAndClosed() @test
{
	@pool()
	{
		CorsPolicy policy = {};
		assert(policy.allowed_origins.len == 0, "default policy has no allowed origins");
		assert(!policy.allow_credentials, "default policy keeps credentials off");
		assert(policy.get_the_allow_headers() == "content-type,authorization,accept", "default allow headers");
		assert(policy.get_the_expose_headers() == "retry-after,x-request-id", "default expose headers");
		assert(!policy.allows_the_origin("https://example.com"), "empty allowed_origins refuses cross-origin");

		reset_the_middleware_recording();
		HttpResponse scratch_response = {};
		CorsResponseSeam seam = make_the_recording_cors_seam();
		HeaderPair[1] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "GET", "https://example.com", false);
		write_the_cors_headers_to_the_response(&request, &scratch_response, &policy, seam);
		assert(the_recorded_cors_stamp_count == 1, "only default expose header rides when no origin is allowed and credentials are off");
		assert(cors_stamp(0) == "access-control-expose-headers=retry-after,x-request-id", "default expose headers ride");
	};
}

fn void theNormalAnswerWithAllowedOriginUsesDefaultsAndOptionalCredentials() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		HttpResponse scratch_response = {};
		CorsResponseSeam seam = make_the_recording_cors_seam();

		HeaderPair[1] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "GET", "https://example.com", false);
		String[1] allowed_origin_texts = { "https://example.com" };
		CorsPolicy default_policy = { .allowed_origins = allowed_origin_texts[..] };
		write_the_cors_headers_to_the_response(&request, &scratch_response, &default_policy, seam);
		assert(the_recorded_cors_stamp_count == 3, "three stamps on allowed normal answer with default credentials off");
		assert(cors_stamp(0) == "access-control-expose-headers=retry-after,x-request-id", "the expose list uses defaults");
		assert(cors_stamp(1) == "access-control-allow-origin=https://example.com", "the allowed origin echoes");
		assert(cors_stamp(2) == "vary=Origin", "the echoed origin varies the cache");
		assert(the_recorded_status_write_for_the_test == 0, "a normal answer writes no status");
		assert(the_clear_body_count_for_the_test == 0, "a normal answer clears no body");

		reset_the_middleware_recording();
		CorsPolicy credentials_policy = {
			.allowed_origins = allowed_origin_texts[..],
			.expose_headers = "retry-after,x-request-id,x-total-count",
			.allow_credentials = true,
		};
		write_the_cors_headers_to_the_response(&request, &scratch_response, &credentials_policy, seam);
		assert(the_recorded_cors_stamp_count == 4, "four stamps on the allowed normal answer with credentials enabled");
		assert(cors_stamp(0) == "access-control-allow-credentials=true", "credentials on, byte for byte");
		assert(cors_stamp(1) == "access-control-expose-headers=retry-after,x-request-id,x-total-count", "custom expose list rides");
		assert(cors_stamp(2) == "access-control-allow-origin=https://example.com", "the allowed origin echoes");
		assert(cors_stamp(3) == "vary=Origin", "the echoed origin varies the cache");
	};
}

fn void theNormalAnswerWithoutAnAllowedOriginStillStampsConfiguredExposeAndCredentials() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		HttpResponse scratch_response = {};
		CorsResponseSeam seam = make_the_recording_cors_seam();

		HeaderPair[1] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "GET", "https://evil.example", false);
		String[1] allowed_origin_texts = { "https://example.com" };
		CorsPolicy policy = { .allowed_origins = allowed_origin_texts[..], .allow_credentials = true };
		write_the_cors_headers_to_the_response(&request, &scratch_response, &policy, seam);
		assert(the_recorded_cors_stamp_count == 2, "two stamps on the disallowed normal answer");
		assert(cors_stamp(0) == "access-control-allow-credentials=true", "credentials ride regardless");
		assert(cors_stamp(1) == "access-control-expose-headers=retry-after,x-request-id", "the expose list rides regardless");

		reset_the_middleware_recording();
		HeaderPair[1] bare_request_header_pairs;
		Request bare_request;
		fill_the_middleware_request(&bare_request, bare_request_header_pairs[..], "QUERY", "", false);
		write_the_cors_headers_to_the_response(&bare_request, &scratch_response, &policy, seam);
		assert(the_recorded_cors_stamp_count == 2, "the QUERY answer without an origin stamps the same pair");
		assert(cors_stamp(0) == "access-control-allow-credentials=true", "credentials ride the QUERY answer");
	};
}

fn void theAllowedPreflightAnswersTheEmpty200WithConfiguredStamps() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		HttpResponse scratch_response = {};
		CorsResponseSeam seam = make_the_recording_cors_seam();

		HeaderPair[2] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "OPTIONS", "https://example.com", true);
		String[1] allowed_origin_texts = { "https://example.com" };
		CorsPolicy default_policy = { .allowed_origins = allowed_origin_texts[..] };
		write_the_cors_headers_to_the_response(&request, &scratch_response, &default_policy, seam);
		assert(the_recorded_cors_stamp_count == 5, "five preflight stamps when allow_credentials is false");
		assert(cors_stamp(0) == "access-control-allow-methods=GET,POST,PUT,PATCH,DELETE,OPTIONS,QUERY", "the exact method list, QUERY included, no spaces");
		assert(cors_stamp(1) == "access-control-allow-headers=content-type,authorization,accept", "the default allow-headers list");
		assert(cors_stamp(2) == "access-control-allow-origin=https://example.com", "the origin echo");
		assert(cors_stamp(3) == "access-control-max-age=86400", "the day of seconds");
		assert(cors_stamp(4) == "vary=Origin", "the echoed origin varies the cache");
		assert(the_recorded_status_write_for_the_test == 200, "the empty 200 preflight answer");
		assert(the_clear_body_count_for_the_test == 0, "the allowed preflight clears nothing");

		reset_the_middleware_recording();
		CorsPolicy custom_policy = {
			.allowed_origins = allowed_origin_texts[..],
			.allow_headers = "content-type,x-api-key",
			.allow_credentials = true,
		};
		write_the_cors_headers_to_the_response(&request, &scratch_response, &custom_policy, seam);
		assert(the_recorded_cors_stamp_count == 6, "the six preflight stamps when credentials are enabled");
		assert(cors_stamp(0) == "access-control-allow-credentials=true", "credentials first");
		assert(cors_stamp(1) == "access-control-allow-methods=GET,POST,PUT,PATCH,DELETE,OPTIONS,QUERY", "the exact method list, QUERY included, no spaces");
		assert(cors_stamp(2) == "access-control-allow-headers=content-type,x-api-key", "custom allow-headers list");
		assert(cors_stamp(3) == "access-control-allow-origin=https://example.com", "the origin echo");
		assert(cors_stamp(4) == "access-control-max-age=86400", "the day of seconds");
		assert(cors_stamp(5) == "vary=Origin", "the echoed origin varies the cache");
		assert(the_recorded_status_write_for_the_test == 200, "the empty 200 preflight answer");
	};
}

fn void theAllowedPreflightKeepsAnAlreadyWrittenStatus() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		HttpResponse scratch_response = {};
		CorsResponseSeam seam = make_the_recording_cors_seam();

		the_carries_a_status_answer_for_the_test = 1;
		HeaderPair[2] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "OPTIONS", "https://example.com", true);
		String[1] allowed_origin_texts = { "https://example.com" };
		CorsPolicy policy = { .allowed_origins = allowed_origin_texts[..], .allow_credentials = true };
		write_the_cors_headers_to_the_response(&request, &scratch_response, &policy, seam);
		assert(the_recorded_status_write_for_the_test == 0, "the metered preflight keeps its status");
		assert(the_recorded_cors_stamp_count == 6, "the six stamps still ride");
	};
}

fn void theRefusedPreflightIsTheBare403WithVaryOrigin() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		HttpResponse scratch_response = {};
		CorsResponseSeam seam = make_the_recording_cors_seam();

		HeaderPair[2] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "OPTIONS", "https://evil.example", true);
		String[1] allowed_origin_texts = { "https://example.com" };
		CorsPolicy policy = { .allowed_origins = allowed_origin_texts[..] };
		write_the_cors_headers_to_the_response(&request, &scratch_response, &policy, seam);
		assert(the_clear_body_count_for_the_test == 1, "the refusal's empty body");
		assert(the_recorded_status_write_for_the_test == 403, "the bare 403");
		assert(the_recorded_cors_stamp_count == 1, "one stamp only");
		assert(cors_stamp(0) == "vary=Origin", "caches key on Origin");

		reset_the_middleware_recording();
		the_carries_a_status_answer_for_the_test = 1;
		write_the_cors_headers_to_the_response(&request, &scratch_response, &policy, seam);
		assert(the_recorded_status_write_for_the_test == 0, "the metered preflight keeps its 429");
		assert(the_clear_body_count_for_the_test == 1, "the limiter's error body stays the body answer");
		assert(the_recorded_cors_stamp_count == 1 && cors_stamp(0) == "vary=Origin", "the Vary stamp still rides");
	};
}

fn void theAccessLogLineIsTheRegisteredShape() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		HeaderPair[1] request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, request_header_pairs[..], "GET", "", false);
		write_the_access_log_line(tmem, "24cd659627602306000000000000001a", &request, 200, time::ms(3).to_nano(), &record_the_access_log_line);
		assert(the_recorded_access_log_line_for_the_test == "access request_id=24cd659627602306000000000000001a method=GET path=/v1/items status=200 duration_ms=3", "the registered line, byte for byte");
	};
}

fn void theAccessLogRedactsTheAttackerFields() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		Request forged_request = { .method = "GE\nT-fake status=999", .target_path = "/v1/items\naccess request_id=forged", .http_version = HttpVersion.HTTP_1_1 };
		write_the_access_log_line(tmem, "id", &forged_request, 200, time::NANO_DURATION_ZERO, &record_the_access_log_line);
		assert(the_recorded_access_log_line_for_the_test == "access request_id=id method=GE_T-fake status=999 path=/v1/items_access request_id=forged status=200 duration_ms=0", "the newline became an underscore, the line stayed one");
	};
}

fn void theAccessLogHandlesTheMissingPieces() @test
{
	@pool()
	{
		reset_the_middleware_recording();
		write_the_access_log_line(tmem, "", null, 0, time::ms(7).to_nano(), &record_the_access_log_line);
		assert(the_recorded_access_log_line_for_the_test == "access request_id=- method=- path=- status=0 duration_ms=7", "the dashes stand in");
		reset_the_middleware_recording();
		HeaderPair[1] sink_request_header_pairs;
		Request request;
		fill_the_middleware_request(&request, sink_request_header_pairs[..], "GET", "", false);
		write_the_access_log_line(tmem, "id", &request, 200, time::NANO_DURATION_ZERO, null);
		assert(the_recorded_access_log_line_for_the_test == "", "the null sink drops the line");
	};
}

fn void theOriginMembershipIsExact() @test
{
	String[2] allowed_origin_texts = { "https://example.com", "https://app.example.com" };
	assert(check_if_the_origin_is_allowed("https://example.com", allowed_origin_texts[..]), "the listed origin");
	assert(check_if_the_origin_is_allowed("https://app.example.com", allowed_origin_texts[..]), "the second listed origin");
	assert(!check_if_the_origin_is_allowed("https://example.com.evil.example", allowed_origin_texts[..]), "a suffix forgery is not a member");
	assert(!check_if_the_origin_is_allowed("https://example.com/", allowed_origin_texts[..]), "a trailing slash is not a member");
	assert(!check_if_the_origin_is_allowed("", allowed_origin_texts[..]), "the empty origin is not a member");
}
