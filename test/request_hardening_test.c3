module foundation::http;

import std::core::dstring;
import std::core::mem;
import std::io::file;

fn Request* read_the_hardening_probe(String request_bytes, RequestRefusalKind* out_refusal_kind)
{
	CannedRequestBytes canned = { .bytes = request_bytes };
	RequestReader* reader     = create_the_request_reader(&canned, &serve_the_canned_request_bytes, null);
	defer dispose_the_request_reader(reader);
	Request* request = read_the_request(reader, SERVER_DEFAULT_BODY_BYTE_LIMIT) ?? null;
	*out_refusal_kind = reader.last_refusal_kind;
	return request;
}

fn bool check_if_the_probe_is_refused(String request_bytes)
{
	RequestRefusalKind refusal_kind = RequestRefusalKind.NONE;
	return read_the_hardening_probe(request_bytes, &refusal_kind) == null;
}

fn sz answer_the_tiny_body_limit(Request* request)
{
	(void)request;
	return 4;
}

fn void theEmptyFramingHeaderIsRefusedInsteadOfIgnored() @test
{
	@pool()
	{
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: \r\n\r\nGET /smuggled HTTP/1.1\r\nHost: a\r\n\r\n"), "an empty content-length never lets the body ride as the next request");
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: \r\n\r\n0\r\n\r\n"), "an empty transfer-encoding is refused");
	};
}

fn void theTransferEncodingMustBeExactlyChunkedOnHttp11() @test
{
	@pool()
	{
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n"), "a coding stacked under chunked is refused");
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, identity\r\n\r\n0\r\n\r\n"), "chunked that is not the last coding is refused");
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"), "chunked framing on HTTP/1.0 is refused");
		RequestRefusalKind refusal_kind = RequestRefusalKind.NONE;
		Request* request = read_the_hardening_probe("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: Chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n", &refusal_kind);
		assert(request != null && get_the_body(request) == "ok", "the plain chunked framing still parses in any case");
	};
}

fn void theChunkLinesRefuseTheBareCarriageReturnAndLineFeed() @test
{
	@pool()
	{
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\rXhello\r\n0\r\n\r\n"), "a chunk size line ended by a bare CR is refused");
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;a\nb\r\nhello\r\n0\r\n\r\n"), "a bare LF hidden in a chunk extension is refused");
		assert(check_if_the_probe_is_refused("POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nx-a: b\nc\r\n\r\n"), "a bare LF hidden in a trailer is refused");
	};
}

fn void theMethodAndHeaderNamesMustBeTokens() @test
{
	@pool()
	{
		assert(check_if_the_probe_is_refused("G(T /a HTTP/1.1\r\nHost: a\r\n\r\n"), "a method with a separator is refused");
		assert(check_if_the_probe_is_refused(" GET /a HTTP/1.1\r\nHost: a\r\n\r\n"), "an empty method is refused");
		assert(check_if_the_probe_is_refused("GET /a HTTP/1.1\r\nHost: a\r\nBad/Name: x\r\n\r\n"), "a header name with a separator is refused");
		assert(check_if_the_probe_is_refused("GET /a HTTP/1.1\r\nHost: a\r\nContent-Length : 0\r\n\r\n"), "a space before the colon is refused");
	};
}

fn void theHostHeaderIsRequiredOnceOnHttp11() @test
{
	@pool()
	{
		assert(check_if_the_probe_is_refused("GET /a HTTP/1.1\r\n\r\n"), "HTTP/1.1 without a host is refused");
		assert(check_if_the_probe_is_refused("GET /a HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n"), "two hosts are refused");
		assert(!check_if_the_probe_is_refused("GET /a HTTP/1.0\r\n\r\n"), "HTTP/1.0 may omit the host");
	};
}

fn void theTargetMustBePrintableAndWithinTheSegmentCeiling() @test
{
	@pool()
	{
		assert(check_if_the_probe_is_refused("GET /caf\xc3\xa9 HTTP/1.1\r\nHost: a\r\n\r\n"), "raw non-ascii bytes in the target are refused");
		assert(check_if_the_probe_is_refused("GET /a\tb HTTP/1.1\r\nHost: a\r\n\r\n"), "a tab in the target is refused");
		assert(check_if_the_probe_is_refused("GET /1/2/3/4/5/6/7/8/9/10/11/12/13 HTTP/1.1\r\nHost: a\r\n\r\n"), "a path past the segment ceiling is refused, never truncated");
		assert(!check_if_the_probe_is_refused("GET /1/2/3/4/5/6/7/8/9/10/11/12 HTTP/1.1\r\nHost: a\r\n\r\n"), "a path at the ceiling parses");
	};
}

fn void theBodyLimitIsDecidedBeforeTheBodyIsRead() @test
{
	@pool()
	{
		CannedRequestBytes canned = { .bytes = "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello" };
		RequestReader* reader     = create_the_request_reader(&canned, &serve_the_canned_request_bytes, null);
		defer dispose_the_request_reader(reader);
		ServerConfiguration configuration = { .maximum_body_byte_limit = 16 * 1024 * 1024, .body_limit_fn = &answer_the_tiny_body_limit };
		assert(!@ok(read_the_configured_request(reader, &configuration)), "the per request limit refuses the body");
		assert(reader.last_refusal_kind == RequestRefusalKind.BODY_TOO_LARGE, "the refusal is the too large body");
	};
}

fn void theResponseHeadNeverCarriesAnInvalidStatusOrAForgedLength() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		write_the_header_to_the_response(response, "content-length", "999");
		write_the_header_to_the_response(response, "Transfer-Encoding", "chunked");
		String head = build_the_response_head(response, 0, true);
		assert(head.starts_with("HTTP/1.1 500 "), "a response without a status answers 500, never status 0");
		assert(head.count("content-length") == 1, "the handler content-length is dropped for the computed one");
		assert(!head.contains("999") && !head.contains("chunked"), "the forged framing never reaches the wire");
		dispose_the_response(response);
	};
}

fn void theResponseHeaderRefusesNulAndInvalidNames() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		write_the_header_to_the_response(response, "x-test", "bad\0value");
		assert(response.has_unwritable_header, "a NUL byte in a value latches");
		HttpResponse* named_response = create_the_response();
		write_the_header_to_the_response(named_response, "x-bad: injected", "1");
		assert(named_response.has_unwritable_header, "a name that is not a token latches");
		dispose_the_response(response);
		dispose_the_response(named_response);
	};
}

fn void theStaticPathRefusesEscapesAndDotFiles() @test
{
	@pool()
	{
		StaticFiles* static_files = create_the_static_files("/static/", "/srv/files/") ?? null;
		assert(static_files != null, "the static files are created");
		defer dispose_the_static_files(static_files);
		assert(!@ok(build_the_static_file_path(static_files, "/static/../etc/passwd")), "the parent segment is refused");
		assert(!@ok(build_the_static_file_path(static_files, "/static/.env")), "a dot file is refused");
		assert(!@ok(build_the_static_file_path(static_files, "/static/a//b.jpg")), "an empty segment is refused");
		assert(!@ok(build_the_static_file_path(static_files, "/static/%2e%2e/x")), "an encoded segment is refused");
		assert(!@ok(build_the_static_file_path(static_files, "/static/")), "the bare prefix is refused");
		assert((build_the_static_file_path(static_files, "/static/a/b.jpg") ?? "") == "/srv/files/a/b.jpg", "a plain static path joins under the root");
	};
}

fn void theStaticFileServesItsBytesWithStatus200() @test
{
	@pool()
	{
		String probe_path = "build/static_probe_file.png";
		File? probe_file = file::open(probe_path, "wb");
		assert(@ok(probe_file), "the probe file opens for writing");
		(void)probe_file.write((char[])"pixels");
		(void)probe_file.close();
		defer (void)file::delete(probe_path);
		StaticFiles* static_files = create_the_static_files("/static/", "build") ?? null;
		assert(static_files != null, "the static files are created");
		defer dispose_the_static_files(static_files);
		Request* request = mem::tnew(Request);
		*request = { .method = "GET", .http_version = HttpVersion.HTTP_1_1 };
		assert(parse_the_request_target(request, "/static/static_probe_file.png"), "the static target parses");
		HttpResponse* response = create_the_response();
		serve_the_static_file(static_files, request, response);
		assert(response.status == 200, "the static file answers 200");
		assert((String)read_the_body_bytes_of_the_response(response) == "pixels", "the file bytes survive the status write");
		dispose_the_response(response);
	};
}

fn void theLoginEmailKeyIsBounded() @test
{
	@pool()
	{
		DString long_email = dstring::temp();
		for (int byte_index = 0; byte_index < 4096; byte_index++)
		{
			long_email.append_char('A');
		}
		String email_key = build_the_email_key(tmem, long_email.str_view());
		assert(email_key.len == LOGIN_THROTTLE_MAXIMUM_EMAIL_BYTE_COUNT, "a flood email keys at the ceiling");
		assert(email_key[0] == 'a', "the key is folded to lowercase");
	};
}

fn void theSharedAddressSpaceIsNotPublic() @test
{
	AddressKey address_key = parse_the_address("100.64.1.1") ?? {};
	assert(address_key.kind == AddressKind.IPV4, "the carrier address parses");
	assert(!check_if_the_address_is_public_unicast(&address_key), "the carrier grade NAT space never names a caller");
	address_key = parse_the_address("100.128.0.1") ?? {};
	assert(address_key.kind == AddressKind.IPV4, "the neighbour address parses");
	assert(check_if_the_address_is_public_unicast(&address_key), "the space past the /10 is public");
}

struct OkJsonProbe
{
	long id;
	String name;
}

fn void theOkJsonComesFromJsonC3WithTheFrozenBytes() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		OkJsonProbe probe = { .id = 1, .name = "item" };
		@write_the_ok_json(response, probe);
		assert(response.status == 200, "the ok json answers 200");
		assert((String)read_the_body_bytes_of_the_response(response) == "{\"id\":1,\"name\":\"item\"}", "the value is written as its own json, with no wrapper");
		assert(get_the_response_header_for_the_test(response, "content-type") == "application/json", "the ok json is plain json");
		dispose_the_response(response);
	};
}

fn void theErrorBodyEscapesTheMessageThroughJsonC3() @test
{
	@pool()
	{
		HttpResponse* response = create_the_response();
		write_the_invalid_error_to_the_response(response, "bad \"quote\"\n</script>");
		String body = (String)read_the_body_bytes_of_the_response(response);
		assert(body == "{\"error\":\"bad \\\"quote\\\"\\n</script>\"}", "the message is escaped by json_c3, never spliced");
		dispose_the_response(response);
	};
}

fn String get_the_response_header_for_the_test(HttpResponse* response, String name)
{
	foreach (header_pair : response.header_pairs)
	{
		if (header_pair.name.compare_to_ignore_case(name) == 0)
		{
			return header_pair.header_value;
		}
	}
	return "";
}
