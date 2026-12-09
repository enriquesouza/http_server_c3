module foundation::http;

import std::collections::list;
import std::core::mem;
import std::core::string;
import std::thread;

struct CannedRequestBytes
{
	String bytes;
	sz served_byte_count;
}

struct RequestArenaProbe
{
	TrackingAllocator* backing;
	bool request_was_read;
	sz served_body_byte_count;
}

fn sz serve_the_canned_request_bytes(void* source_context, char[] destination, long maximum_wait_milliseconds)
{
	(void)maximum_wait_milliseconds;
	CannedRequestBytes* canned = (CannedRequestBytes*)source_context;
	String remaining = canned.bytes[canned.served_byte_count..];
	if (remaining.len == 0)
	{
		return 0;
	}
	sz byte_count = min(destination.len, remaining.len);
	mem::copy(destination.ptr, remaining.ptr, byte_count);
	canned.served_byte_count += byte_count;
	return byte_count;
}

fn Request* read_the_canned_request(CannedRequestBytes* canned)
{
	RequestReader* reader = create_the_request_reader(canned, &serve_the_canned_request_bytes, null);
	defer dispose_the_request_reader(reader);
	return read_the_request(reader, SERVER_MAXIMUM_BODY_BYTE_COUNT);
}

fn void probe_the_request_hands_out_the_arena_of_its_scope() @test
{
	@pool()
	{
		CannedRequestBytes canned = { .bytes = "GET /br/api/health HTTP/1.1\r\nHost: localhost\r\n\r\n" };
		Request* request = read_the_canned_request(&canned);
		assert(request != null, "the canned request is read");
		assert(request.arena.ptr == tmem.ptr, "the request hands out the arena it was read in");
		long* boxed = alloc::new(request.arena, long, 42);
		assert(boxed != null && *boxed == 42, "the handed out arena allocates");
	};
}

fn int serve_the_probe_connection(void* raw_probe)
{
	RequestArenaProbe* probe = (RequestArenaProbe*)raw_probe;
	open_the_thread_arena(probe.backing);
	@pool()
	{
		@pool()
		{
			CannedRequestBytes canned = { .bytes = "GET /br/api/home-boot HTTP/1.1\r\nHost: localhost\r\n\r\n" };
			Request* request = read_the_canned_request(&canned);
			probe.request_was_read = request != null;
			sz body_byte_count = 5 * 1024 * 1024;
			DString body = dstring::new_with_capacity(request.arena, body_byte_count + REQUEST_READ_SCRATCH_BYTE_COUNT);
			while (body.len() < body_byte_count)
			{
				body.append("{\"filters_flat\":[],\"nearby_grid\":{},\"recommended_sections\":{}}");
			}
			probe.served_body_byte_count = body.len();
		};
	};
	allocators::destroy_temp_allocators();
	return 0;
}

fn void probe_a_body_sized_request_never_opens_a_block_beyond_the_arena() @test
{
	TrackingAllocator backing;
	backing.init(mem);
	defer backing.free();
	RequestArenaProbe probe = { .backing = &backing };
	Thread probe_thread;
	if (catch probe_thread.create(&serve_the_probe_connection, &probe, {}))
	{
		assert(false, "the probe thread starts");
	}
	(void)probe_thread.join();
	assert(probe.request_was_read, "the canned request is read on a fresh worker thread");
	assert(probe.served_body_byte_count >= 5 * 1024 * 1024, "a body several times the home boot size fits in the request arena");
	assert(backing.total_allocation_count() == 1, "only the arena block itself ever reaches the backing allocator");
	assert(backing.allocation_count() == 0, "the arena block returns to the backing allocator when the thread ends");
}
