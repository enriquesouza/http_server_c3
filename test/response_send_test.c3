module foundation::http;

import moka;
import std::net;
import std::net::tcp;
import std::time;

CachedBody* the_released_cached_body_for_the_test = null;
int the_release_call_count_for_the_test           = 0;

fn void release_the_probe_cached_body(CachedBody* cached_body)
{
	the_release_call_count_for_the_test = the_release_call_count_for_the_test + 1;
	the_released_cached_body_for_the_test = cached_body;
}

fn void reset_the_probe_release_recording()
{
	the_release_call_count_for_the_test = 0;
	the_released_cached_body_for_the_test = null;
}

fn bool open_the_loopback_socket_pair(TcpSocket* out_server_side, TcpSocket* out_client_side)
{
	TcpServerSocket listener;
	if (try opened_listener = tcp::listen("127.0.0.1", 0, 4, SocketOption.REUSEADDR))
	{
		listener = opened_listener;
	}
	else
	{
		return false;
	}
	ushort listen_port = 0;
	if (try bound_port = listener.local_port())
	{
		listen_port = bound_port;
	}
	else
	{
		(void)listener.close();
		return false;
	}
	TcpSocket client_side;
	if (try connected_socket = tcp::connect("127.0.0.1", (int)listen_port))
	{
		client_side = connected_socket;
	}
	else
	{
		(void)listener.close();
		return false;
	}
	TcpSocket server_side;
	if (try accepted_socket = tcp::accept(&listener))
	{
		server_side = accepted_socket;
	}
	else
	{
		(void)client_side.close();
		(void)listener.close();
		return false;
	}
	*out_server_side = server_side;
	*out_client_side = client_side;
	return true;
}

fn bool did_the_probe_peer_receive_bytes(TcpSocket* client_side)
{
	Poll[1] read_polls;
	read_polls[0].socket = client_side.sock;
	read_polls[0].events = PollSubscribe.ANY_READ;
	ulong? ready_count = net::poll(read_polls[..], (Duration)200 * time::MS);
	if (catch ready_count)
	{
		return false;
	}
	if (ready_count > 0)
	{
		char[64] echo_bytes;
		if (try received_byte_count = client_side.read(echo_bytes[..]))
		{
			return received_byte_count > 0;
		}
	}
	return false;
}

fn void theExpiredSendWindowRefusesToSendEvenOnAHealthySocket() @test
{
	@pool()
	{
		TcpSocket server_side;
		TcpSocket client_side;
		assert(open_the_loopback_socket_pair(&server_side, &client_side), "the loopback pair opens");
		defer (void)server_side.close();
		defer (void)client_side.close();
		String head_text                   = "HTTP/1.1 200 OK\r\n";
		String body_text                   = "{\"ok\":1}";
		long expired_deadline_milliseconds = get_the_monotonic_milliseconds() - 1;
		assert(!send_the_head_and_body_to_the_socket_before(
			&server_side,
			head_text,
			body_text,
			expired_deadline_milliseconds
		), "the expired window refuses to send");
		assert(!did_the_probe_peer_receive_bytes(&client_side), "no byte reached the peer behind the expired window");
	};
}

fn void theOpenSendWindowDeliversTheWholeAnswer() @test
{
	@pool()
	{
		TcpSocket server_side;
		TcpSocket client_side;
		assert(open_the_loopback_socket_pair(&server_side, &client_side), "the loopback pair opens");
		defer (void)server_side.close();
		defer (void)client_side.close();
		String head_text                = "HTTP/1.1 200 OK\r\n";
		String body_text                = "{\"ok\":1}";
		long open_deadline_milliseconds = get_the_monotonic_milliseconds() + RESPONSE_SEND_TOTAL_DEADLINE_MILLISECONDS;
		assert(send_the_head_and_body_to_the_socket_before(
			&server_side,
			head_text,
			body_text,
			open_deadline_milliseconds
		), "the open window sends");
		char[64] echo_bytes;
		sz received_byte_count = 0;
		while (received_byte_count < head_text.len + body_text.len)
		{
			Poll[1] read_polls;
			read_polls[0].socket = client_side.sock;
			read_polls[0].events = PollSubscribe.ANY_READ;
			ulong? ready_count = net::poll(read_polls[..], (Duration)2000 * time::MS);
			if (catch ready_count)
			{
				break;
			}
			if (ready_count == 0)
			{
				break;
			}
			if (try received_now = client_side.read(echo_bytes[received_byte_count..]))
			{
				received_byte_count = received_byte_count + received_now;
				continue;
			}
			break;
		}
		assert(received_byte_count
			== head_text.len + body_text.len, "the head and the body arrive whole inside the window");
	};
}

fn void theSendReleasesTheCachedBodyExactlyOnce() @test
{
	@pool()
	{
		reset_the_probe_release_recording();
		TcpSocket server_side;
		TcpSocket client_side;
		assert(open_the_loopback_socket_pair(&server_side, &client_side), "the loopback pair opens");
		defer (void)server_side.close();
		defer (void)client_side.close();
		HttpResponse* response       = create_the_response();
		CachedBody probe_cached_body = { .raw = "{\"cached\":1}", .brotli = "" };
		respond_with_the_rendered_body(response, "{\"rendered\":1}", &probe_cached_body);
		response.release_the_cached_body = &release_the_probe_cached_body;
		assert(send_the_response_to_the_client(response, &server_side, true), "the cached answer is sent");
		assert(the_release_call_count_for_the_test == 1, "the release ran exactly once");
		assert(the_released_cached_body_for_the_test == &probe_cached_body, "the release names the cached body");
		assert(response.cached_body == null, "the cached body field is zeroed at the send end");
		assert(response.release_the_cached_body == null, "the release door is zeroed at the send end");
		dispose_the_response(response);
	};
}

fn void theNegotiationKeepsTheBodyForTheSendEndRelease() @test
{
	@pool()
	{
		reset_the_probe_release_recording();
		Request request = { };
		request.method = "GET";
		request.target_path = "/br/api/home-boot";
		request.http_version = "HTTP/1.1";
		HttpResponse* response       = create_the_response();
		CachedBody probe_cached_body = { .raw = "{\"cached\":1}", .brotli = "" };
		respond_with_the_rendered_body(response, "{\"rendered\":1}", &probe_cached_body);
		response.release_the_cached_body = &release_the_probe_cached_body;
		write_the_negotiated_body_to_the_response(&request, response);
		assert(response.cached_body == &probe_cached_body, "the negotiation keeps the cached body alive for the send");
		assert(((String)read_the_body_bytes_of_the_response(
			response
		)) == "{\"cached\":1}", "the negotiated bytes still come from the cache view");
		TcpSocket server_side;
		TcpSocket client_side;
		assert(open_the_loopback_socket_pair(&server_side, &client_side), "the loopback pair opens");
		defer (void)server_side.close();
		defer (void)client_side.close();
		assert(send_the_response_to_the_client(response, &server_side, true), "the negotiated answer is sent");
		assert(the_release_call_count_for_the_test == 1, "the negotiated body is released once at the send end");
		dispose_the_response(response);
	};
}

fn void theRefusedHeadStillReleasesTheCachedBody() @test
{
	@pool()
	{
		reset_the_probe_release_recording();
		TcpSocket server_side;
		TcpSocket client_side;
		assert(open_the_loopback_socket_pair(&server_side, &client_side), "the loopback pair opens");
		defer (void)server_side.close();
		defer (void)client_side.close();
		HttpResponse* response = create_the_response();
		write_the_header_to_the_response(response, "x-bad", "one\r\nSet-Cookie: hostile");
		CachedBody probe_cached_body = { .raw = "{\"cached\":1}", .brotli = "" };
		respond_with_the_rendered_body(response, "{\"rendered\":1}", &probe_cached_body);
		response.release_the_cached_body = &release_the_probe_cached_body;
		(void)send_the_response_to_the_client(response, &server_side, true);
		assert(the_release_call_count_for_the_test == 1, "the refused head releases the cached body too");
		assert(response.cached_body == null
			&& response.release_the_cached_body == null, "the refusal path zeroes both fields");
		dispose_the_response(response);
	};
}

fn void aCachedBodyWithoutTheReleaseDoorStillSends() @test
{
	@pool()
	{
		reset_the_probe_release_recording();
		TcpSocket server_side;
		TcpSocket client_side;
		assert(open_the_loopback_socket_pair(&server_side, &client_side), "the loopback pair opens");
		defer (void)server_side.close();
		defer (void)client_side.close();
		HttpResponse* response       = create_the_response();
		CachedBody probe_cached_body = { .raw = "{\"cached\":1}", .brotli = "" };
		respond_with_the_rendered_body(response, "{\"rendered\":1}", &probe_cached_body);
		assert(send_the_response_to_the_client(
			response,
			&server_side,
			true
		), "the answer without a release door still sends");
		assert(the_release_call_count_for_the_test == 0, "no release runs without the door");
		assert(response.cached_body == null, "the field is zeroed at the send end anyway");
		dispose_the_response(response);
	};
}