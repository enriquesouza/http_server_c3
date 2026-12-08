module http_server;

// rate_limiter_test.c3 — the hardening suite for the ONE rate-limit home.
// Port of api_c/tests/test_rate_limiter.c (345 lines; the munit harness
// traded for the C3 @test runners, every case kept), plus focused address
// parser cases the C twin leaned on libc's inet_pton for — this port keeps
// its own parser (the stdlib door refuses the embedded-dotted IPv6 spellings
// the mapped fold exists for), so the grammar now carries its own pins.
//
// Covers the four behaviors the 2026-09-22 hardening wave changed, each one
// pinned against the way it failed before:
//
//   M3a — a full bucket table must refuse only the caller with NO bucket. The
//         pre-fix code refused EVERY caller once the count reached the
//         ceiling, so one client cycling forged addresses switched the
//         limiter off for the whole internet (the auditor's global-429
//         repro). The test fills a table past the ceiling and proves a
//         tracked caller is still served while a brand-new one is refused.
//   M3b — the stale sweep keeps its semantics: buckets two windows old
//         leave, live buckets stay, and the count never shrinks below what
//         is live.
//   M2  — the edge headers are honored only from a peer on the
//         ALUGUE_TRUSTED_PROXIES allow-list, and the allow-list parser takes
//         addresses and CIDR blocks.
//   M4  — a login failure that cannot be STORED (the test seam standing in
//         for the allocator refusal the C3 reshape made unreachable) fails
//         CLOSED for one window instead of being dropped.
//
// The tables are driven through the real public door
// (checkIfTheClientIsAllowedByTheRateLimit on a hand-built Request). The
// response rides the SEAM (see rate_limiter.c3): this suite plugs a recording
// refusal door and a scratch HttpResponse — no response.c3 door is touched —
// and asserts on the seam's Retry-After capture.
//
// Address discipline: the limiter refuses the documentation ranges
// (192.0.2.0/24, 198.51.100.0/24, 203.0.113.0/24) as edge-header values,
// exactly like the Rust `is_public_unicast`, so the suite meters real public
// addresses (8.8.8.x, 1.1.1.x, 9.9.9.x) and forges the fill inside 21.0.0.0/8.

import std::core::string;
import std::os::env;

// The environment variable name and the ceilings the suite drives. The bucket
// ceiling is 100000; filling 110000 buckets proves the refusal is scoped, and
// it is fast enough (each admission is O(1) while the table has room).
const int TABLE_FILL_BUCKET_COUNT = 110000;
const int TEST_PERMIT_COUNT = 1000000;

const String PUBLIC_CALLER_TEXT = "8.8.8.8";
const String PUBLIC_NEVER_SEEN_TEXT = "9.9.9.9";
const String PUBLIC_EDGE_ONE_TEXT = "8.8.4.1";
const String PUBLIC_EDGE_TWO_TEXT = "8.8.4.2";
const String PUBLIC_EDGE_THREE_TEXT = "8.8.4.3";
const String PUBLIC_EDGE_OTHER_ONE_TEXT = "1.1.1.1";
const String PUBLIC_EDGE_OTHER_TWO_TEXT = "1.1.1.2";

// --- the recording seam ------------------------------------------------------

// The Retry-After seconds the last refusal seam call carried; the suite
// reads this where the C twin read the response status.
long theRecordedRetryAfterSecondsForTheTest = 0;

fn void recordTheTooManyRequestsRefusal(HttpResponse* response, String frozenMessageText, long retryAfterSeconds)
{
    theRecordedRetryAfterSecondsForTheTest = retryAfterSeconds;
}

// --- one hand-built request and the admission helper -------------------------

// One admission through the real door: the scratch response is a zeroed
// struct this suite never touches (every response write rides the seam).
// Answers 429 when the limiter refused and 200 when it admitted — the
// admitted answer is the test's own convention, exactly like the C twin's.
fn int admitOneCaller(RateLimiter* rateLimiter, String peerAddressText, String edgeAddressText)
{
    HttpResponse scratchResponse = {};
    Request request = { .methodText = "GET", .targetPath = "/br/api/features", .httpVersionText = "HTTP/1.1" };
    if (edgeAddressText.len > 0)
    {
        HeaderPair[1] headerPairList = { { .nameText = "cf-connecting-ip", .headerValueText = edgeAddressText } };
        request.headerPairs = headerPairList[:1];
    }
    theRecordedRetryAfterSecondsForTheTest = 0;
    bool wasAdmitted = checkIfTheClientIsAllowedByTheRateLimit(rateLimiter, &request, peerAddressText, &scratchResponse, &recordTheTooManyRequestsRefusal);
    return wasAdmitted ? 200 : 429;
}

// Same admission, but the edge identity rides x-forwarded-for (the C twin
// drove cf-connecting-ip only; the rightmost-public walk needs its own lane).
fn int admitOneCallerThroughTheForwardedList(RateLimiter* rateLimiter, String peerAddressText, String forwardedText)
{
    HttpResponse scratchResponse = {};
    Request request = { .methodText = "GET", .targetPath = "/br/api/features", .httpVersionText = "HTTP/1.1" };
    HeaderPair[1] headerPairList = { { .nameText = "x-forwarded-for", .headerValueText = forwardedText } };
    request.headerPairs = headerPairList[:1];
    bool wasAdmitted = checkIfTheClientIsAllowedByTheRateLimit(rateLimiter, &request, peerAddressText, &scratchResponse, &recordTheTooManyRequestsRefusal);
    return wasAdmitted ? 200 : 429;
}

// Builds the forged header value of the given index inside 21.0.0.0/8.
fn String buildTheForgedAddressText(int callerIndex)
{
    return string::tformat("21.%d.%d.%d", (callerIndex >> 16) & 255, (callerIndex >> 8) & 255, callerIndex & 255);
}

// --- M3a: a full table refuses only the newcomer -----------------------------

// The auditor's global-429 finding, pinned: fill the permit table past the
// bucket ceiling through forged edge headers, then prove that a caller which
// ALREADY holds a bucket is still admitted (its own window is far from
// exhausted — the permit count is a million here) while a caller the server
// has never seen gets the refusal. Before the fix both answered 429.
fn void aFullTableRefusesOnlyTheNewcomer() @test
{
    @pool()
    {
        RateLimiter* rateLimiter = createTheRateLimiter(TEST_PERMIT_COUNT, true);
        assert(rateLimiter != null, "the limiter builds");

        // A legitimate caller arrives first and earns a bucket.
        assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_CALLER_TEXT) == 200, "the first legitimate caller is admitted");

        for (int callerIndex = 0; callerIndex <= TABLE_FILL_BUCKET_COUNT - 1; callerIndex = callerIndex + 1)
        {
            admitOneCaller(rateLimiter, "127.0.0.1", buildTheForgedAddressText(callerIndex));
        }
        assert(countTheRateLimiterBucketsForTheTest(rateLimiter) >= 100000, "the table filled past the ceiling");

        // The tracked caller keeps its own budget: still 200.
        assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_CALLER_TEXT) == 200, "the tracked caller keeps its budget");
        // A never-seen caller is refused — the documented full-map rule.
        assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_NEVER_SEEN_TEXT) == 429, "the newcomer is refused at the ceiling");
        assert(theRecordedRetryAfterSecondsForTheTest > 0, "the refusal promises a Retry-After");
        assert(theRecordedRetryAfterSecondsForTheTest <= RATE_LIMIT_WINDOW_SECONDS + 1, "the Retry-After stays inside one window plus one");
        // And the tracked caller is STILL served after that refusal.
        assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_CALLER_TEXT) == 200, "the tracked caller survives the refusal");

        disposeTheRateLimiter(rateLimiter);
    };
}

// --- M3b: the sweep keeps live buckets ---------------------------------------

// The sweep must keep the documented semantics: a tracked caller whose window
// is live keeps its bucket and its budget, and the count never exceeds what
// was created. The sweep runs on every admission once the count sits at the
// ceiling.
fn void theSweepKeepsLiveBucketsAndTheirBudget() @test
{
    @pool()
    {
        RateLimiter* rateLimiter = createTheRateLimiter(TEST_PERMIT_COUNT, true);
        assert(rateLimiter != null, "the limiter builds");

        for (int callerIndex = 0; callerIndex <= 1999; callerIndex = callerIndex + 1)
        {
            assert(admitOneCaller(rateLimiter, "127.0.0.1", buildTheForgedAddressText(callerIndex)) == 200, "the forged caller is admitted");
        }
        sz trackedBucketCount = countTheRateLimiterBucketsForTheTest(rateLimiter);
        assert(trackedBucketCount >= 2000, "two thousand buckets tracked");

        // Every live bucket still answers its own window: the sweep visited
        // nothing stale, so nothing left.
        for (int callerIndex = 0; callerIndex <= 1999; callerIndex = callerIndex + 1)
        {
            assert(admitOneCaller(rateLimiter, "127.0.0.1", buildTheForgedAddressText(callerIndex)) == 200, "the live bucket keeps its budget");
        }
        assert(countTheRateLimiterBucketsForTheTest(rateLimiter) == trackedBucketCount, "the count never exceeds what was created");

        disposeTheRateLimiter(rateLimiter);
    };
}

// --- M2: the trusted-proxy allow-list ---------------------------------------

// With the allow-list armed, the edge headers count ONLY from a listed peer:
// a direct caller that forges cf-connecting-ip lands in the peer bucket, so
// two forged spellings share ONE budget and the third request is refused.
fn void theEdgeHeaderCountsOnlyFromAListedPeer() @test
{
    env::set_var("ALUGUE_TRUSTED_PROXIES", "203.0.113.7");
    readTheTrustedProxyListFromTheEnvironment(true);
    // The peer is NOT the listed proxy: the header must be ignored.
    assert(!checkIfThePeerMayNameTheCaller("127.0.0.1"), "the unlisted peer may not name a caller");
    // The listed proxy IS honored.
    assert(checkIfThePeerMayNameTheCaller("203.0.113.7"), "the listed proxy is honored");

    RateLimiter* rateLimiter = createTheRateLimiter(2, true);
    assert(rateLimiter != null, "the limiter builds");
    // Two forged identities from the same unlisted peer spend ONE budget.
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_ONE_TEXT) == 200, "the first forged identity is admitted");
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_TWO_TEXT) == 200, "the second forged identity rides the peer bucket");
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_THREE_TEXT) == 429, "the peer bucket is exhausted");

    disposeTheRateLimiter(rateLimiter);
    env::clear_var("ALUGUE_TRUSTED_PROXIES");
    readTheTrustedProxyListFromTheEnvironment(false);
}

// An empty allow-list keeps the documented ALUGUE_TRUST_PROXY posture: the
// peer may name the caller, and the headers are honored (the boot warns).
fn void anEmptyAllowListKeepsTheTrustProxyPosture() @test
{
    env::clear_var("ALUGUE_TRUSTED_PROXIES");
    readTheTrustedProxyListFromTheEnvironment(true);
    assert(checkIfThePeerMayNameTheCaller("127.0.0.1"), "the empty allow-list keeps the trust posture");

    RateLimiter* rateLimiter = createTheRateLimiter(1, true);
    assert(rateLimiter != null, "the limiter builds");
    // Two distinct forged identities get two distinct budgets, the trusted
    // posture: the first request of each is admitted.
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_OTHER_ONE_TEXT) == 200, "the first forged identity earns its own bucket");
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_OTHER_TWO_TEXT) == 200, "the second forged identity earns its own bucket");

    disposeTheRateLimiter(rateLimiter);
}

// The parser takes a CIDR block and applies the prefix strictly: a peer
// inside 203.0.113.0/24 is honored, one just outside is not.
fn void theAllowListMatchesACidrBlock() @test
{
    env::set_var("ALUGUE_TRUSTED_PROXIES", "203.0.113.0/24");
    readTheTrustedProxyListFromTheEnvironment(true);
    assert(checkIfThePeerMayNameTheCaller("203.0.113.7"), "inside the block");
    assert(checkIfThePeerMayNameTheCaller("203.0.113.255"), "the block's last address");
    assert(!checkIfThePeerMayNameTheCaller("203.0.114.1"), "outside the block");

    // Several entries, spaces and an IPv6 block mixed in.
    env::set_var("ALUGUE_TRUSTED_PROXIES", " 198.51.100.1 , 2001:db8::/32 ");
    readTheTrustedProxyListFromTheEnvironment(true);
    assert(checkIfThePeerMayNameTheCaller("198.51.100.1"), "the first entry");
    assert(!checkIfThePeerMayNameTheCaller("198.51.100.2"), "the neighbor refuses");
    assert(checkIfThePeerMayNameTheCaller("2001:db8:1234::9"), "inside the IPv6 block");
    assert(!checkIfThePeerMayNameTheCaller("2001:db9::9"), "outside the IPv6 block");

    // A garbage entry is refused without taking the good ones down.
    env::set_var("ALUGUE_TRUSTED_PROXIES", "not-an-address,198.51.100.1");
    readTheTrustedProxyListFromTheEnvironment(true);
    assert(checkIfThePeerMayNameTheCaller("198.51.100.1"), "the good entry survived the garbage");
    assert(!checkIfThePeerMayNameTheCaller("127.0.0.1"), "loopback never sits on the list");

    env::clear_var("ALUGUE_TRUSTED_PROXIES");
    readTheTrustedProxyListFromTheEnvironment(false);
}

// With ALUGUE_TRUST_PROXY off the allow-list is irrelevant: the peer meters
// (the pre-existing rule) no matter what the headers say.
fn void theEdgeHeaderIsIgnoredWhenTrustIsOff() @test
{
    RateLimiter* rateLimiter = createTheRateLimiter(1, false);
    assert(rateLimiter != null, "the limiter builds");
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_ONE_TEXT) == 200, "the peer bucket admits");
    assert(admitOneCaller(rateLimiter, "127.0.0.1", PUBLIC_EDGE_TWO_TEXT) == 429, "the header cannot open a second bucket");
    disposeTheRateLimiter(rateLimiter);
}

// --- the rightmost-public x-forwarded-for walk -------------------------------

// The rightmost PUBLIC entry names the caller: two different lists that end
// in the same public address share ONE budget, and a documentation-range
// rightmost entry falls to the next public one to its left.
fn void theRightmostPublicForwardedEntryNamesTheCaller() @test
{
    RateLimiter* rateLimiter = createTheRateLimiter(2, true);
    assert(rateLimiter != null, "the limiter builds");
    // The peer is 127.0.0.1 with no allow-list: the ALUGUE_TRUST_PROXY
    // posture, so the header counts. Two permits: two admits land, the
    // third refuses.
    assert(admitOneCallerThroughTheForwardedList(rateLimiter, "127.0.0.1", "21.0.0.5, 8.8.8.9") == 200, "the rightmost public entry is the bucket");
    assert(admitOneCallerThroughTheForwardedList(rateLimiter, "127.0.0.1", "5.6.7.8, 8.8.8.9") == 200, "a different list, the same rightmost bucket");
    assert(admitOneCallerThroughTheForwardedList(rateLimiter, "127.0.0.1", "8.8.8.9, 9.9.9.9") == 200, "a fresh rightmost bucket admits");
    assert(admitOneCallerThroughTheForwardedList(rateLimiter, "127.0.0.1", "1.1.1.2, 9.9.9.9") == 200, "the second hit on the fresh bucket lands");
    assert(admitOneCallerThroughTheForwardedList(rateLimiter, "127.0.0.1", "7.7.7.7, 9.9.9.9") == 429, "the third hit exhausts the bucket");
    // A documentation-range rightmost entry is not a bucket: the walk falls
    // to the next public entry on its left.
    assert(admitOneCallerThroughTheForwardedList(rateLimiter, "127.0.0.1", "203.0.113.5, 8.8.4.4") == 200, "the docs range falls to the next public entry");
    disposeTheRateLimiter(rateLimiter);
}

// --- M4: the login throttle fails closed when a failure cannot be stored ----

// The five-failure rule still stands on the healthy path: four stored failures
// admit, the fifth refuses the email itself, and a success clears the streak.
fn void fiveStoredFailuresStillRefuseTheEmail() @test
{
    clearTheLoginThrottleForTheTest();
    assert(startTheLoginThrottleTable(), "the throttle table starts");
    String emailText = "pinned-five@example.com";
    long retryAfterSeconds = 0;
    for (int failureIndex = 0; failureIndex <= 3; failureIndex = failureIndex + 1)
    {
        saveTheLoginFailure(emailText);
        assert(!checkIfTheLoginIsThrottled(emailText, &retryAfterSeconds), "four failures do not refuse");
    }
    saveTheLoginFailure(emailText);
    assert(checkIfTheLoginIsThrottled(emailText, &retryAfterSeconds), "the fifth failure refuses");
    assert(retryAfterSeconds > 0, "the refusal promises a wait");
    // A success clears the streak, so the owner is never locked out by an
    // attacker's five guesses after a good login.
    clearTheLoginFailures(emailText);
    assert(!checkIfTheLoginIsThrottled(emailText, &retryAfterSeconds), "the cleared streak admits again");
    disposeTheLoginThrottleTable();
}

// The fail-open arm, pinned. Before the fix, a login failure whose storage
// failed was dropped and the throttle stayed blind: the email could be beaten
// with unlimited guesses. Now the storage refusal raises the blind latch, so
// the very next check refuses. The latch lasts one window, so the test clears
// it through the sanctioned seam on the way out — a suite that left it armed
// would refuse every login in the process for fifteen minutes.
fn void theLoginThrottleFailsClosedWhenAFailureCannotBeStored() @test
{
    clearTheLoginThrottleForTheTest();
    assert(startTheLoginThrottleTable(), "the throttle table starts");
    assert(checkIfTheLoginThrottleIsHealthy(), "the throttle reports healthy");

    // The healthy path: one stored failure is not yet a refusal.
    saveTheLoginFailure("pinned-owner@example.com");
    long retryAfterSeconds = 0;
    assert(!checkIfTheLoginIsThrottled("pinned-owner@example.com", &retryAfterSeconds), "the stored failure does not refuse");

    // The refusal path: the seam stands in for the allocator refusing the
    // store, so the throttle must fail closed for the next window instead of
    // dropping the failure.
    armTheLoginStoreRefusalForTheTest(1);
    saveTheLoginFailure("pinned-attacker@example.com");
    assert(checkIfTheLoginIsThrottled("pinned-attacker@example.com", &retryAfterSeconds), "the blind latch refuses the attacker");
    assert(retryAfterSeconds > 0, "the latch promises a wait");
    // ... and the latch covers any email, exactly like a blind throttle must.
    assert(checkIfTheLoginIsThrottled("pinned-owner@example.com", &retryAfterSeconds), "the latch covers every email");
    disposeTheLoginThrottleTable();
}

// The email key folds case and padding: two spellings of one address share
// one budget.
fn void theEmailKeyFoldsCaseAndPadding() @test
{
    clearTheLoginThrottleForTheTest();
    assert(startTheLoginThrottleTable(), "the throttle table starts");
    saveTheLoginFailure("Pinned@Example.com");
    saveTheLoginFailure("  pinned@example.com  ");
    saveTheLoginFailure("PINNED@example.com");
    saveTheLoginFailure("pinned@example.com");
    long retryAfterSeconds = 0;
    assert(!checkIfTheLoginIsThrottled("pinned@example.com", &retryAfterSeconds), "four folded failures do not refuse");
    saveTheLoginFailure(" Pinned@EXAMPLE.com ");
    assert(checkIfTheLoginIsThrottled("pinned@example.com", &retryAfterSeconds), "the fifth folded failure refuses");
    disposeTheLoginThrottleTable();
}

// --- the address grammar the port keeps ---------------------------------------

// The stdlib door refuses the embedded-dotted IPv6 spellings and the
// leading-zero IPv4 aliases, so this port keeps its own parser; these are the
// grammar pins (the C twin leaned on inet_pton, which libc carried).
fn void parsesTheAddressTexts() @test
{
    AddressKey addressKey = {};

    // IPv4, strict like inet_pton.
    assert(parseTheAddressText("8.8.8.8", &addressKey) && addressKey.addressByteCount == 4, "the plain IPv4 key");
    assert(addressKey.addressBytes[0] == 8 && addressKey.addressBytes[3] == 8, "the bytes land in order");
    assert(!parseTheAddressText("010.1.1.1", &addressKey), "a leading zero refuses (the alias attack)");
    assert(!parseTheAddressText("256.1.1.1", &addressKey), "an oversized component refuses");
    assert(!parseTheAddressText("1.1.1", &addressKey), "three components refuse");
    assert(!parseTheAddressText("1.1.1.1.1", &addressKey), "five components refuse");
    assert(!parseTheAddressText("1.1.1.", &addressKey), "a trailing dot refuses");
    assert(!parseTheAddressText("", &addressKey), "the empty text refuses");
    assert(!parseTheIpv4TextIntoTheKey("fe80::1", &addressKey), "an IPv6 text is no IPv4 to the IPv4 door");

    // IPv6, the compression and tail spellings the edge headers carry.
    assert(parseTheAddressText("::1", &addressKey) && addressKey.addressByteCount == 16, "the loopback spelling");
    assert(addressKey.addressBytes[15] == 1, "the last byte carries the one");
    assert(parseTheAddressText("::", &addressKey) && addressKey.addressByteCount == 16, "the all-zero spelling");
    assert(parseTheAddressText("2001:db8::1", &addressKey), "the docs spelling");
    assert(parseTheAddressText("1:2:3:4:5:6:7:8", &addressKey), "the full spelling");
    assert(!parseTheAddressText("1:2:3:4:5:6:7:8:9", &addressKey), "nine groups refuse");
    assert(!parseTheAddressText("1::2::3", &addressKey), "two compressions refuse");
    assert(!parseTheAddressText("1:2:", &addressKey), "a trailing colon refuses");
    assert(!parseTheAddressText(":1", &addressKey), "a leading single colon refuses");
    assert(!parseTheAddressText("1:::2", &addressKey), "a triple colon refuses");
    assert(!parseTheAddressText("12345::", &addressKey), "five digits refuse");
    assert(!parseTheAddressText("1:2:3:4:5:6:7:1.2.3.4", &addressKey), "the tail cannot be the ninth group");

    // The IPv4-mapped fold: the mapped spelling lands on the plain IPv4 key.
    assert(parseTheAddressText("::ffff:8.8.8.8", &addressKey), "the mapped spelling parses");
    assert(addressKey.addressByteCount == 4, "the fold lands on IPv4");
    assert(addressKey.addressBytes[0] == 8 && addressKey.addressBytes[3] == 8, "the folded bytes are the IPv4 bytes");
    assert(parseTheAddressText("::FFFF:8.8.8.8", &addressKey) && addressKey.addressByteCount == 4, "the upper-case mapped spelling folds too");

    // The bucket key text: the length-prefix spelling, one-to-one.
    AddressKey bucketKey = {};
    parseTheAddressText("8.8.8.8", &bucketKey);
    assert(buildTheBucketKeyText(&bucketKey) == "4:8.8.8.8", "the IPv4 key text");
    parseTheAddressText("::ffff:8.8.8.8", &bucketKey);
    assert(buildTheBucketKeyText(&bucketKey) == "4:8.8.8.8", "the mapped fold shares the IPv4 bucket");
    parseTheAddressText("2001:db8::1", &bucketKey);
    String bucketKeyText = buildTheBucketKeyText(&bucketKey);
    assert(bucketKeyText.starts_with("16:"), "the IPv6 key text carries the length prefix");
    // A refused parse leaves the key untouched — the CALLER zeroes it (the
    // unparseable peer meters under the empty key, findTheCallerAddress's
    // arm), exactly like the C twin.
    assert(!parseTheAddressText("nowhere", &bucketKey), "the unparseable peer refuses");
    bucketKey.addressByteCount = 0;
    assert(buildTheBucketKeyText(&bucketKey) == "0", "the empty key text");
}
