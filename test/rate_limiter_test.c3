module foundation::http;

import std::core::string;
import std::os::env;
import std::time;

const int TABLE_FILL_BUCKET_COUNT = 110000;
const int TEST_PERMIT_COUNT = 1000000;

const String PUBLIC_CALLER_TEXT = "8.8.8.8";
const String PUBLIC_NEVER_SEEN_TEXT = "9.9.9.9";
const String PUBLIC_EDGE_ONE_TEXT = "8.8.4.1";
const String PUBLIC_EDGE_TWO_TEXT = "8.8.4.2";
const String PUBLIC_EDGE_THREE_TEXT = "8.8.4.3";
const String PUBLIC_EDGE_OTHER_ONE_TEXT = "1.1.1.1";
const String PUBLIC_EDGE_OTHER_TWO_TEXT = "1.1.1.2";

long the_recorded_retry_after_seconds_for_the_test = 0;

fn void record_the_too_many_requests_refusal(HttpResponse* response, String frozen_message, long retry_after_seconds)
{
	the_recorded_retry_after_seconds_for_the_test = retry_after_seconds;
}

fn int admit_one_caller(RateLimiter* rate_limiter, String peer_address, String edge_address)
{
	HttpResponse scratch_response = {};
	Request request = { .method = "GET", .target_path = "/v1/items", .http_version = HttpVersion.HTTP_1_1 };
	if (edge_address.len > 0)
	{
		HeaderPair[1] header_pair_list = { { .name = "cf-connecting-ip", .header_value = edge_address } };
		request.header_pairs = header_pair_list[:1];
	}
	the_recorded_retry_after_seconds_for_the_test = 0;
	bool was_admitted = check_if_the_client_is_allowed_by_the_rate_limit(rate_limiter, &request, peer_address, &scratch_response, &record_the_too_many_requests_refusal);
	return was_admitted ? 200 : 429;
}

fn int admit_one_caller_through_the_forwarded_list(RateLimiter* rate_limiter, String peer_address, String forwarded_text)
{
	HttpResponse scratch_response = {};
	Request request = { .method = "GET", .target_path = "/v1/items", .http_version = HttpVersion.HTTP_1_1 };
	HeaderPair[1] header_pair_list = { { .name = "x-forwarded-for", .header_value = forwarded_text } };
	request.header_pairs = header_pair_list[:1];
	bool was_admitted = check_if_the_client_is_allowed_by_the_rate_limit(rate_limiter, &request, peer_address, &scratch_response, &record_the_too_many_requests_refusal);
	return was_admitted ? 200 : 429;
}

fn String build_the_forged_address_text(int caller_index)
{
	return string::tformat("21.%d.%d.%d", (caller_index >> 16) & 255, (caller_index >> 8) & 255, caller_index & 255);
}

fn void aFullTableRefusesOnlyTheNewcomer() @test
{
	@pool()
	{
		RateLimiter* rate_limiter = create_the_rate_limiter(TEST_PERMIT_COUNT, true);
		assert(rate_limiter != null, "the limiter builds");

		assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_CALLER_TEXT) == 200, "the first legitimate caller is admitted");

		for (int caller_index = 0; caller_index <= TABLE_FILL_BUCKET_COUNT - 1; caller_index = caller_index + 1)
		{
			admit_one_caller(rate_limiter, "127.0.0.1", build_the_forged_address_text(caller_index));
		}
		assert(count_the_rate_limiter_buckets_for_the_test(rate_limiter) >= 100000, "the table filled past the ceiling");

		assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_CALLER_TEXT) == 200, "the tracked caller keeps its budget");
		assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_NEVER_SEEN_TEXT) == 429, "the newcomer is refused at the ceiling");
		assert(the_recorded_retry_after_seconds_for_the_test > 0, "the refusal promises a Retry-After");
		assert(the_recorded_retry_after_seconds_for_the_test <= (long)(RATE_LIMIT_WINDOW / time::SEC) + 1, "the Retry-After stays inside one window plus one");
		assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_CALLER_TEXT) == 200, "the tracked caller survives the refusal");

		dispose_the_rate_limiter(rate_limiter);
	};
}

fn void theSweepKeepsLiveBucketsAndTheirBudget() @test
{
	@pool()
	{
		RateLimiter* rate_limiter = create_the_rate_limiter(TEST_PERMIT_COUNT, true);
		assert(rate_limiter != null, "the limiter builds");

		for (int caller_index = 0; caller_index <= 1999; caller_index = caller_index + 1)
		{
			assert(admit_one_caller(rate_limiter, "127.0.0.1", build_the_forged_address_text(caller_index)) == 200, "the forged caller is admitted");
		}
		sz tracked_bucket_count = count_the_rate_limiter_buckets_for_the_test(rate_limiter);
		assert(tracked_bucket_count >= 2000, "two thousand buckets tracked");

		for (int caller_index = 0; caller_index <= 1999; caller_index = caller_index + 1)
		{
			assert(admit_one_caller(rate_limiter, "127.0.0.1", build_the_forged_address_text(caller_index)) == 200, "the live bucket keeps its budget");
		}
		assert(count_the_rate_limiter_buckets_for_the_test(rate_limiter) == tracked_bucket_count, "the count never exceeds what was created");

		dispose_the_rate_limiter(rate_limiter);
	};
}

fn void theEdgeHeaderCountsOnlyFromAListedPeer() @test
{
	env::set_var("HTTP_SERVER_TRUSTED_PROXIES", "203.0.113.7");
	read_the_trusted_proxy_list_from_the_environment(true);
	assert(!check_if_the_peer_may_name_the_caller("127.0.0.1"), "the unlisted peer may not name a caller");
	assert(check_if_the_peer_may_name_the_caller("203.0.113.7"), "the listed proxy is honored");

	RateLimiter* rate_limiter = create_the_rate_limiter(2, true);
	assert(rate_limiter != null, "the limiter builds");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_ONE_TEXT) == 200, "the first forged identity is admitted");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_TWO_TEXT) == 200, "the second forged identity rides the peer bucket");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_THREE_TEXT) == 429, "the peer bucket is exhausted");

	dispose_the_rate_limiter(rate_limiter);
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(false);
}

fn void theLegacyTrustedProxyListIsHonored() @test
{
    env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
    env::set_var("ALUGUE_TRUSTED_PROXIES", "203.0.113.7");
    read_the_trusted_proxy_list_from_the_environment(true);
    assert(check_if_the_peer_may_name_the_caller("203.0.113.7"), "the legacy proxy list is honored");

    env::set_var("HTTP_SERVER_TRUSTED_PROXIES", "198.51.100.1");
    read_the_trusted_proxy_list_from_the_environment(true);
    assert(!check_if_the_peer_may_name_the_caller("203.0.113.7"), "the new variable takes precedence");
    assert(check_if_the_peer_may_name_the_caller("198.51.100.1"), "the new proxy list is honored");

    env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
    env::clear_var("ALUGUE_TRUSTED_PROXIES");
    read_the_trusted_proxy_list_from_the_environment(false);
}

fn void anEmptyAllowListKeepsTheTrustProxyPosture() @test
{
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(true);
	assert(check_if_the_peer_may_name_the_caller("127.0.0.1"), "the empty allow-list keeps the trust posture");
	assert(!check_if_the_peer_may_name_the_caller("8.8.8.8"), "the empty allow-list never lets a public peer name a caller");
	assert(!check_if_the_peer_may_name_the_caller("not-an-address"), "the empty allow-list refuses a peer that is not an address");

	RateLimiter* rate_limiter = create_the_rate_limiter(1, true);
	assert(rate_limiter != null, "the limiter builds");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_OTHER_ONE_TEXT) == 200, "the first forged identity earns its own bucket");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_OTHER_TWO_TEXT) == 200, "the second forged identity earns its own bucket");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "8.8.8.8", "1.1.1.1") == 200, "a public peer with an empty allow-list is admitted once");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "8.8.8.8", "1.1.1.2") == 429, "a public peer cannot buy a second bucket with a forwarded name");

	dispose_the_rate_limiter(rate_limiter);
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(false);
}

fn void theAllowListMatchesACidrBlock() @test
{
	env::set_var("HTTP_SERVER_TRUSTED_PROXIES", "203.0.113.0/24");
	read_the_trusted_proxy_list_from_the_environment(true);
	assert(check_if_the_peer_may_name_the_caller("203.0.113.7"), "inside the block");
	assert(check_if_the_peer_may_name_the_caller("203.0.113.255"), "the block's last address");
	assert(!check_if_the_peer_may_name_the_caller("203.0.114.1"), "outside the block");

	env::set_var("HTTP_SERVER_TRUSTED_PROXIES", " 198.51.100.1 , 2001:db8::/32 ");
	read_the_trusted_proxy_list_from_the_environment(true);
	assert(check_if_the_peer_may_name_the_caller("198.51.100.1"), "the first entry");
	assert(!check_if_the_peer_may_name_the_caller("198.51.100.2"), "the neighbor refuses");
	assert(check_if_the_peer_may_name_the_caller("2001:db8:1234::9"), "inside the IPv6 block");
	assert(!check_if_the_peer_may_name_the_caller("2001:db9::9"), "outside the IPv6 block");

	env::set_var("HTTP_SERVER_TRUSTED_PROXIES", "not-an-address,198.51.100.1");
	read_the_trusted_proxy_list_from_the_environment(true);
	assert(check_if_the_peer_may_name_the_caller("198.51.100.1"), "the good entry survived the garbage");
	assert(!check_if_the_peer_may_name_the_caller("127.0.0.1"), "loopback never sits on the list");

	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(false);
}

fn void theEdgeHeaderIsIgnoredWhenTrustIsOff() @test
{
	RateLimiter* rate_limiter = create_the_rate_limiter(1, false);
	assert(rate_limiter != null, "the limiter builds");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_ONE_TEXT) == 200, "the peer bucket admits");
	assert(admit_one_caller(rate_limiter, "127.0.0.1", PUBLIC_EDGE_TWO_TEXT) == 429, "the header cannot open a second bucket");
	dispose_the_rate_limiter(rate_limiter);
}

fn void theRightmostPublicForwardedEntryNamesTheCaller() @test
{
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(true);
	RateLimiter* rate_limiter = create_the_rate_limiter(2, true);
	assert(rate_limiter != null, "the limiter builds");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "127.0.0.1", "21.0.0.5, 8.8.8.9") == 200, "the rightmost public entry is the bucket");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "127.0.0.1", "5.6.7.8, 8.8.8.9") == 200, "a different list, the same rightmost bucket");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "127.0.0.1", "8.8.8.9, 9.9.9.9") == 200, "a fresh rightmost bucket admits");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "127.0.0.1", "1.1.1.2, 9.9.9.9") == 200, "the second hit on the fresh bucket lands");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "127.0.0.1", "7.7.7.7, 9.9.9.9") == 429, "the third hit exhausts the bucket");
	assert(admit_one_caller_through_the_forwarded_list(rate_limiter, "127.0.0.1", "203.0.113.5, 8.8.4.4") == 200, "the docs range falls to the next public entry");
	dispose_the_rate_limiter(rate_limiter);
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(false);
}

fn void fiveStoredFailuresStillRefuseTheEmail() @test
{
	clear_the_login_throttle_for_the_test();
	assert(start_the_login_throttle_table(), "the throttle table starts");
	String email_text = "pinned-five@example.com";
	long retry_after_seconds = 0;
	for (int failure_index = 0; failure_index <= 3; failure_index = failure_index + 1)
	{
		save_the_login_failure("203.0.113.9", email_text);
		assert(!check_if_the_login_is_throttled("203.0.113.9", email_text, &retry_after_seconds), "four failures do not refuse");
	}
	save_the_login_failure("203.0.113.9", email_text);
	assert(check_if_the_login_is_throttled("203.0.113.9", email_text, &retry_after_seconds), "the fifth failure refuses");
	assert(retry_after_seconds > 0, "the refusal promises a wait");
	clear_the_login_failures("203.0.113.9", email_text);
	assert(!check_if_the_login_is_throttled("203.0.113.9", email_text, &retry_after_seconds), "the cleared streak admits again");
	dispose_the_login_throttle_table();
}

fn void theLoginThrottleFailsClosedWhenAFailureCannotBeStored() @test
{
	clear_the_login_throttle_for_the_test();
	assert(start_the_login_throttle_table(), "the throttle table starts");
	assert(check_if_the_login_throttle_is_healthy(), "the throttle reports healthy");

	save_the_login_failure("203.0.113.9", "pinned-owner@example.com");
	long retry_after_seconds = 0;
	assert(!check_if_the_login_is_throttled("203.0.113.9", "pinned-owner@example.com", &retry_after_seconds), "the stored failure does not refuse");

	arm_the_login_store_refusal_for_the_test(1);
	save_the_login_failure("203.0.113.10", "pinned-attacker@example.com");
	assert(check_if_the_login_is_throttled("203.0.113.10", "pinned-attacker@example.com", &retry_after_seconds), "the blind latch refuses the attacker");
	assert(retry_after_seconds > 0, "the latch promises a wait");
	assert(check_if_the_login_is_throttled("203.0.113.9", "pinned-owner@example.com", &retry_after_seconds), "the latch covers every email");
	dispose_the_login_throttle_table();
}

fn void theEmailKeyFoldsCaseAndPadding() @test
{
	clear_the_login_throttle_for_the_test();
	assert(start_the_login_throttle_table(), "the throttle table starts");
	save_the_login_failure("203.0.113.9", "Pinned@Example.com");
	save_the_login_failure("203.0.113.9", "  pinned@example.com  ");
	save_the_login_failure("203.0.113.9", "PINNED@example.com");
	save_the_login_failure("203.0.113.9", "pinned@example.com");
	long retry_after_seconds = 0;
	assert(!check_if_the_login_is_throttled("203.0.113.9", "pinned@example.com", &retry_after_seconds), "four folded failures do not refuse");
	save_the_login_failure("203.0.113.9", " Pinned@EXAMPLE.com ");
	assert(check_if_the_login_is_throttled("203.0.113.9", "pinned@example.com", &retry_after_seconds), "the fifth folded failure refuses");
	dispose_the_login_throttle_table();
}

fn void theLoginPairLimitSparesTheVictimsOwnAddress() @test
{
	clear_the_login_throttle_for_the_test();
	assert(start_the_login_throttle_table(), "the throttle table starts");
	String email_text = "locked-out@example.com";
	long retry_after_seconds = 0;
	for (int failure_index = 0; failure_index <= 4; failure_index = failure_index + 1)
	{
		save_the_login_failure("203.0.113.66", email_text);
	}
	assert(check_if_the_login_is_throttled("203.0.113.66", email_text, &retry_after_seconds), "the attacking address is refused at five failures");
	assert(!check_if_the_login_is_throttled("8.8.8.8", email_text, &retry_after_seconds), "the owner's own address still answers for the same email");
	assert(!check_if_the_login_is_throttled("8.8.4.4", email_text, &retry_after_seconds), "a second honest address answers too");
	dispose_the_login_throttle_table();
}

fn void theLoginPairKeyOutlivesTheRequestThatWroteIt() @test
{
	clear_the_login_throttle_for_the_test();
	assert(start_the_login_throttle_table(), "the throttle table starts");
	char[] probe_view = "";
	@pool()
	{
		probe_view = "Survivor@Example.com".to_lower_tcopy();
		save_the_login_failure("8.8.8.8", "Survivor@Example.com");
	};
	String scribble_text = "0123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789";
	for (int scribble_index = 0; scribble_index < 64; scribble_index = scribble_index + 1)
	{
		(void)string::tformat("%s%d", scribble_text, scribble_index);
	}
	assert(probe_view != "survivor@example.com", "the scribble reuses the memory of the exited request scope");
	for (int failure_index = 0; failure_index <= 3; failure_index = failure_index + 1)
	{
		save_the_login_failure("8.8.8.8", "Survivor@Example.com");
	}
	long retry_after_seconds = 0;
	assert(check_if_the_login_is_throttled("8.8.8.8", "Survivor@Example.com", &retry_after_seconds), "the first failure still counts after the memory of its request was reused");
	dispose_the_login_throttle_table();
}

fn void theEmailWideCeilingBrakesTheDistributedSpray() @test
{
	clear_the_login_throttle_for_the_test();
	assert(start_the_login_throttle_table(), "the throttle table starts");
	String email_text = "sprayed@example.com";
	long retry_after_seconds = 0;
	for (int address_index = 0; address_index <= 8; address_index = address_index + 1)
	{
		String address_text = build_the_forged_address_text(address_index);
		for (int failure_index = 0; failure_index <= 4; failure_index = failure_index + 1)
		{
			save_the_login_failure(address_text, email_text);
		}
		String fresh_address_text = build_the_forged_address_text(1000 + address_index);
		assert(!check_if_the_login_is_throttled(fresh_address_text, email_text, &retry_after_seconds), "a fresh address answers while the email stays under fifty");
	}
	String last_address_text = build_the_forged_address_text(9);
	for (int failure_index = 0; failure_index <= 4; failure_index = failure_index + 1)
	{
		save_the_login_failure(last_address_text, email_text);
	}
	assert(check_if_the_login_is_throttled(build_the_forged_address_text(2000), email_text, &retry_after_seconds), "the fiftieth failure closes the email to brand new addresses");
	assert(retry_after_seconds > 0, "the spray brake promises a wait");
	dispose_the_login_throttle_table();
}

fn void parsesTheAddressTexts() @test
{
	@pool()
	{
		AddressKey address_key = parse_the_address("8.8.8.8") ?? {};

		assert(address_key.kind == AddressKind.IPV4, "the plain IPv4 key");
		assert(address_key.address_bytes[0] == 8 && address_key.address_bytes[3] == 8, "the bytes land in order");
		assert(!@ok(parse_the_address("010.1.1.1")), "a leading zero refuses (the alias attack)");
		assert(!@ok(parse_the_address("256.1.1.1")), "an oversized component refuses");
		assert(!@ok(parse_the_address("1.1.1")), "three components refuse");
		assert(!@ok(parse_the_address("1.1.1.1.1")), "five components refuse");
		assert(!@ok(parse_the_address("1.1.1.")), "a trailing dot refuses");
		assert(!@ok(parse_the_address("")), "the empty text refuses");
		assert(!@ok(parse_the_ipv4_text_into_the_key("fe80::1")), "an IPv6 text is no IPv4 to the IPv4 door");

		address_key = parse_the_address("::1") ?? {};
		assert(address_key.kind == AddressKind.IPV6, "the loopback spelling");
		assert(address_key.address_bytes[15] == 1, "the last byte carries the one");
		address_key = parse_the_address("::") ?? {};
		assert(address_key.kind == AddressKind.IPV6, "the all-zero spelling");
		assert(@ok(parse_the_address("2001:db8::1")), "the docs spelling");
		assert(@ok(parse_the_address("1:2:3:4:5:6:7:8")), "the full spelling");
		assert(!@ok(parse_the_address("1:2:3:4:5:6:7:8:9")), "nine groups refuse");
		assert(!@ok(parse_the_address("1::2::3")), "two compressions refuse");
		assert(!@ok(parse_the_address("1:2:")), "a trailing colon refuses");
		assert(!@ok(parse_the_address(":1")), "a leading single colon refuses");
		assert(!@ok(parse_the_address("1:::2")), "a triple colon refuses");
		assert(!@ok(parse_the_address("12345::")), "five digits refuse");
		assert(!@ok(parse_the_address("1:2:3:4:5:6:7:1.2.3.4")), "the tail cannot be the ninth group");

		address_key = parse_the_address("::ffff:8.8.8.8") ?? {};
		assert(address_key.kind == AddressKind.IPV4, "the mapped spelling parses");
		assert(address_key.address_bytes[0] == 8 && address_key.address_bytes[3] == 8, "the folded bytes are the IPv4 bytes");
		address_key = parse_the_address("::FFFF:8.8.8.8") ?? {};
		assert(address_key.kind == AddressKind.IPV4, "the upper-case mapped spelling folds too");

		AddressKey bucket_key = parse_the_address("8.8.8.8") ?? {};
		AddressKey mapped_bucket_key = parse_the_address("::ffff:8.8.8.8") ?? {};
		assert(bucket_key == mapped_bucket_key, "the mapped fold shares the IPv4 bucket");
		bucket_key = parse_the_address("2001:db8::1") ?? {};
		assert(bucket_key.kind == AddressKind.IPV6, "the IPv6 key keeps the sixteen bytes");
		assert(!@ok(parse_the_address("nowhere")), "the unparseable peer refuses");
		bucket_key = {};
		AddressKey empty_bucket_key = {};
		assert(bucket_key == empty_bucket_key, "the empty key equals the zero key");
	};
}
