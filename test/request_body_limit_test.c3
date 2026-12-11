module foundation::http;

import std::core::mem;
import std::core::dstring;
import std::thread;

const long REQUEST_BODY_DEADLINE_PROBE_MILLISECONDS       = 150;
const long REQUEST_BODY_DEADLINE_PROBE_SLICE_MILLISECONDS = 30;

fn String build_the_chunked_probe_request_with_the_trailers(int trailer_line_count, sz trailer_line_byte_count)
{
	DString request_text = dstring::temp();
	request_text.append("POST /br/api/upload HTTP/1.1\r\nhost: probe\r\ntransfer-encoding: chunked\r\n\r\n");
	request_text.append("5\r\nhello\r\n");
	request_text.append("0\r\n");
	for (int trailer_index = 0; trailer_index <= trailer_line_count - 1; trailer_index = trailer_index + 1)
	{
		request_text.append("x-trailer-probe: ");
		for (sz pad_index = 17; pad_index < trailer_line_byte_count - 2; pad_index = pad_index + 1)
		{
			request_text.append_char('a');
		}
		request_text.append("\r\n");
	}
	request_text.append("\r\n");
	return request_text.str_view();
}

fn Request* read_the_trailer_probe_request(String request_bytes, RequestRefusalKind* out_refusal_kind)
{
	CannedRequestBytes canned = { .bytes = request_bytes };
	RequestReader* reader     = create_the_request_reader(&canned, &serve_the_canned_request_bytes, null);
	defer dispose_the_request_reader(reader);
	Request* request = read_the_request(reader, SERVER_MAXIMUM_BODY_BYTE_COUNT);
	*out_refusal_kind = reader.last_refusal_kind;
	return request;
}

fn void theLegalTrailerSectionStillParses() @test
{
	@pool()
	{
		RequestRefusalKind refusal_kind = RequestRefusalKind.NONE;
		String request_bytes            = build_the_chunked_probe_request_with_the_trailers(3, 24);
		Request* request                = read_the_trailer_probe_request(request_bytes, &refusal_kind);
		assert(request != null, "the legal trailer section parses");
		assert(get_the_body(request) == "hello", "the chunked body rides");
		assert(refusal_kind == RequestRefusalKind.NONE, "no refusal rides the good request");
	};
}

fn void theTrailerCountCeilingRefusesTheFlood() @test
{
	@pool()
	{
		RequestRefusalKind refusal_kind = RequestRefusalKind.NONE;
		String request_bytes            = build_the_chunked_probe_request_with_the_trailers(101, 24);
		assert(101 > REQUEST_MAXIMUM_TRAILER_COUNT
			|| request_bytes.len > REQUEST_MAXIMUM_TRAILER_SECTION_BYTE_COUNT, "the probe rides past the frozen ceilings");
		Request* request = read_the_trailer_probe_request(request_bytes, &refusal_kind);
		assert(request == null, "the trailer flood past the count ceiling is refused");
		assert(refusal_kind == RequestRefusalKind.NONE, "the count ceiling refuses as a malformed request");
	};
}

fn void theTrailerByteCeilingRefusesTheFlood() @test
{
	@pool()
	{
		RequestRefusalKind refusal_kind = RequestRefusalKind.NONE;
		String request_bytes            = build_the_chunked_probe_request_with_the_trailers(101, 1024);
		assert(request_bytes.len > REQUEST_MAXIMUM_TRAILER_SECTION_BYTE_COUNT
			+ 4096, "the flood crosses the byte ceiling");
		assert(request_bytes.len < 200 * 1024, "the flood stays a bounded probe");
		Request* request = read_the_trailer_probe_request(request_bytes, &refusal_kind);
		assert(request == null, "the heavy trailer section past the byte ceiling is refused");
		assert(refusal_kind == RequestRefusalKind.BODY_TOO_LARGE, "the byte ceiling refuses as a too-large body");
	};
}

fn sz serve_the_dripping_probe_bytes(void* source_context, char[] destination, long maximum_wait_milliseconds)
{
	(void)maximum_wait_milliseconds;
	CannedRequestBytes* canned = (CannedRequestBytes*)source_context;
	thread::sleep_ms(REQUEST_BODY_DEADLINE_PROBE_SLICE_MILLISECONDS);
	String remaining = canned.bytes[canned.served_byte_count..];
	if (remaining.len == 0)
	{
		return 0;
	}
	sz byte_count = min(destination.len, remaining.len);
	if (byte_count > 1)
	{
		byte_count = 1;
	}
	mem::copy(destination.ptr, remaining.ptr, byte_count);
	canned.served_byte_count += byte_count;
	return byte_count;
}

fn void theBodyPhaseDeadlineIsTotalAcrossTheDrip() @test
{
	@pool()
	{
		CannedRequestBytes canned = { .bytes = "0123456789abcdefghijklmnopqrstuvwxyz" };
		RequestReader* reader     = create_the_request_reader(&canned, &serve_the_dripping_probe_bytes, null);
		defer dispose_the_request_reader(reader);
		arm_the_read_phase(reader, REQUEST_BODY_DEADLINE_PROBE_MILLISECONDS);
		int successful_receive_count = 0;
		while (successful_receive_count < 20 && receive_once_into_the_buffer(reader) == 1)
		{
			successful_receive_count = successful_receive_count + 1;
		}
		assert(successful_receive_count < 20, "the armed body deadline ends the one byte at a time drip");
		assert(refuse_the_body_read_failure(
			reader
		) == BodyReadOutcome.TIMED_OUT, "the exhausted drip answers the timed out refusal");
	};
}

fn void theBodyPhaseArmsOneDeadlineFromThePhaseStart() @test
{
	@pool()
	{
		CannedRequestBytes canned = { .bytes = "" };
		RequestReader* reader     = create_the_request_reader(&canned, &serve_the_canned_request_bytes, null);
		defer dispose_the_request_reader(reader);
		arm_the_body_phase(reader, SERVER_MAXIMUM_BODY_BYTE_COUNT);
		long first_remaining_milliseconds = get_the_remaining_phase_milliseconds(reader);
		thread::sleep_ms(40);
		long second_remaining_milliseconds = get_the_remaining_phase_milliseconds(reader);
		assert(first_remaining_milliseconds <= REQUEST_BODY_DEADLINE_CEILING_MILLISECONDS, "the body ceiling clamps the armed budget");
		assert(second_remaining_milliseconds < first_remaining_milliseconds, "the single armed deadline ticks down across the reads");
		assert(second_remaining_milliseconds > REQUEST_BODY_DEADLINE_CEILING_MILLISECONDS
			- 2000, "the deadline was measured once, not restarted per read");
	};
}