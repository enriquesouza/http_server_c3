module foundation::http;

import std::core::mem;
import std::net;
import std::net::tcp;
import std::thread;
import std::time;

fn int run_the_accept_loop_entry(void* context)
{
	run_the_accept_loop(context);
	return 0;
}

fn bool waits_for_the_probe_connection_eof(ushort listen_port)
{
	TcpSocket client_socket;
	if (try connected_socket = tcp::connect("127.0.0.1", (int)listen_port))
	{
		client_socket = connected_socket;
	}
	else
	{
		return false;
	}
	defer (void)client_socket.close();
	char[16] sink_bytes;
	bool saw_eof             = false;
	long waited_milliseconds = 0;
	while (waited_milliseconds < 5000)
	{
		Poll[1] read_polls;
		read_polls[0].socket = client_socket.sock;
		read_polls[0].events = PollSubscribe.ANY_READ;
		ulong? ready_count = net::poll(read_polls[..], (Duration)200 * time::MS);
		if (catch ready_count)
		{
			return false;
		}
		if (ready_count > 0)
		{
			if (try received_byte_count = client_socket.read(sink_bytes[..]))
			{
				if (received_byte_count == 0)
				{
					saw_eof = true;
				}
			}
			return saw_eof;
		}
		waited_milliseconds = waited_milliseconds + 200;
	}
	return saw_eof;
}

fn void theAcceptLoopKeepsAcceptingAfterATaskRefusal() @test
{
	TcpServerSocket listener;
	if (try opened_listener = tcp::listen("127.0.0.1", 0, 16, SocketOption.REUSEADDR))
	{
		listener = opened_listener;
	}
	else
	{
		assert(false, "the probe listener opens");
	}
	ushort listen_port = 0;
	if (try bound_port = listener.local_port())
	{
		listen_port = bound_port;
	}
	else
	{
		assert(false, "the probe listener reports its port");
	}
	Server* server = mem::new(Server);
	server.listen_socket = listener;
	server.is_development = true;
	server.access_log_enabled = false;
	server.application_state = null;
	server.router = null;
	server.stop_is_requested.store(false);
	server.open_request_count.store(0);
	server.active_sockets.init(mem);
	if (catch server.active_sockets_mutex.init())
	{
		server.active_sockets.free();
		mem::free(server);
		assert(false, "the probe mutex initializes");
	}
	if (catch server.worker_pool.init(mem, 1, 1, (Duration)1 * time::SEC, { }))
	{
		server.active_sockets_mutex.destroy();
		server.active_sockets.free();
		mem::free(server);
		assert(false, "the probe pool initializes");
	}
	server.worker_pool.state = ThreadPoolState.STOPPING;
	Thread loop_thread;
	if (catch loop_thread.create(&run_the_accept_loop_entry, server, { }))
	{
		server.active_sockets_mutex.destroy();
		server.active_sockets.free();
		mem::free(server);
		assert(false, "the probe loop thread starts");
	}

	assert(waits_for_the_probe_connection_eof(
		listen_port
	), "the first connect is accepted and closed by the refused task");
	assert(waits_for_the_probe_connection_eof(listen_port), "the loop keeps accepting after the task refusal");

	server.stop_is_requested.store(true);
	(void)loop_thread.join();
	server.worker_pool.state = ThreadPoolState.RUNNING;
	server.worker_pool.destroy_now();
	server.active_sockets_mutex.destroy();
	server.active_sockets.free();
	(void)server.listen_socket.close();
	mem::free(server);
}