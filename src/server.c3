module foundation::http;


import std::io;
import std::atomic::types;
import std::collections::list;
import std::collections::maybe;
import std::core::array;
import std::core::mem;
import std::core::string;
import std::net;
import std::net::os;
import std::net::tcp;
import std::math;
import std::os::env;
import std::os::posix;
import std::thread;
import std::time;
import std::time::clock;
import libc;


const int SERVER_WORKER_THREAD_CEILING = 4096;
const int SERVER_CONNECTION_QUEUE_CAPACITY = 1024;
const int SERVER_LISTEN_BACKLOG = 1024;
const int SERVER_KEEP_ALIVE_IDLE_SECONDS = 60;
const int SERVER_KEEP_ALIVE_INTERVAL_SECONDS = 10;
const int SERVER_HEADER_PHASE_TIMEOUT_SECONDS = 15;
const sz SERVER_WORKER_STACK_BYTE_COUNT = 512 * 1024;
const Duration SERVER_WORKER_IDLE_LIFETIME = (Duration)30 * time::SEC;

extern fn void* mmap(void* address, usz length, int protection, int flags, int descriptor, long offset) @cname("mmap");
extern fn int munmap(void* address, usz length) @cname("munmap");

const usz PAGE_BACKING_HEADER_BYTES = 16;
const int PAGE_BACKING_PROT_READ_WRITE = 3;
const int PAGE_BACKING_MAP_PRIVATE = 0x02;
const usz PAGE_BACKING_PAGE_BYTES = 4096;

struct PageBackingAllocator (Allocator)
{
    usz mapping_count;
}

fn void*? PageBackingAllocator.acquire(&self, sz size, AllocInitType init_type, sz alignment) @dynamic
{
    (void)init_type;
    (void)alignment;
    usz mapping_length = (usz)mem::aligned_offset(size + (sz)PAGE_BACKING_HEADER_BYTES, (sz)PAGE_BACKING_PAGE_BYTES);
    void* base = mmap(null, mapping_length, PAGE_BACKING_PROT_READ_WRITE, PAGE_BACKING_MAP_PRIVATE | posix::MAP_ANONYMOUS, -1, 0);
    if ((iptr)base == -1)
    {
        return mem::OUT_OF_MEMORY~;
    }
    usz* length_slot = (usz*)base;
    *length_slot = mapping_length;
    return (char*)base + PAGE_BACKING_HEADER_BYTES;
}

fn void*? PageBackingAllocator.resize(&self, void* old_pointer, sz size, sz alignment) @dynamic
{
    (void)alignment;
    usz mapping_length = *((usz*)((char*)old_pointer - PAGE_BACKING_HEADER_BYTES));
    if ((usz)size + PAGE_BACKING_HEADER_BYTES <= mapping_length)
    {
        return old_pointer;
    }
    return mem::INVALID_ALLOC_SIZE~;
}

fn void PageBackingAllocator.release(&self, void* pointer, bool aligned) @dynamic
{
    (void)aligned;
    if (pointer == null)
    {
        return;
    }
    char* base = (char*)pointer - PAGE_BACKING_HEADER_BYTES;
    usz mapping_length = *((usz*)base);
    (void)munmap(base, mapping_length);
}

PageBackingAllocator the_page_backing_allocator;
const long SERVER_DRAIN_LIMIT_MILLISECONDS = 20 * 1000;
const long SERVER_DRAIN_POLL_MILLISECONDS = 250;
const int SERVER_ACCEPT_POLL_MILLISECONDS = 200;

const sz SERVER_REQUEST_ARENA_BYTE_COUNT = 8 * 1024 * 1024 + 256 * 1024;

const sz SERVER_DEFAULT_BODY_BYTE_LIMIT = 1024 * 1024;

const String SERVER_ROUTE_MISS_SUBJECT_TEXT = "route";

excuse
{
    SERVER_BIND_REFUSED,
}


const CInt SERVER_IPPROTO_TCP_LEVEL = 6;
const CInt SERVER_TCP_NODELAY_OPTION = 1;
const CInt SERVER_KEEP_ALIVE_IDLE_OPTION = env::DARWIN ??? 0x10 : 4;
const CInt SERVER_KEEP_ALIVE_INTERVAL_OPTION = env::DARWIN ??? 0x101 : 5;

struct ServerTimeval
{
    CLong seconds;
    CLong microseconds;
}


struct ServerConfiguration
{
    String bind;
    bool is_development;
    int worker_count;
    bool access_log_enabled;
    StaticFiles* static_files;
    sz default_body_byte_limit;
    sz maximum_body_byte_limit;
    BodyLimitFn body_limit_fn;
    CorsPolicy cors;
    ErrorRendererFn error_renderer;
}

struct BodyByteLimits
{
    sz default_byte_count;
    sz maximum_byte_count;
}

const String WORKER_COUNT_ENVIRONMENT_NAME = "HTTP_SERVER_WORKERS";
const int WORKER_COUNT_MINIMUM = 1;
const int WORKER_COUNT_CEILING = 4096;

const int WORKER_COUNT_DEFAULT = 24;

struct ConnectionTask
{
    Server* server;
    TcpSocket socket;
}

struct Server
{
    TcpServerSocket listen_socket;
    bool is_development;
    bool access_log_enabled;
    ServerConfiguration configuration;
    Router* router;

    ThreadPool worker_pool;

    Mutex active_sockets_mutex;
    List{NativeSocket} active_sockets;

    Atomic{bool} stop_is_requested;
    Atomic{int} open_request_count;
}

Atomic{bool} the_termination_signal_arrived;


fn sz? read_the_socket_bytes(void* source_context, char[] destination, Duration maximum_wait)
{
    TcpSocket* socket = (TcpSocket*)source_context;
    while (true)
    {
        Poll[1] read_polls;
        read_polls[0].socket = socket.sock;
        read_polls[0].events = PollSubscribe.ANY_READ;
        ulong? ready_count = net::poll(read_polls[..], maximum_wait);
        if (try ready = ready_count)
        {
            if (ready == 0)
            {
                return REQUEST_SOURCE_TIMED_OUT~;
            }
        }
        else
        {
            if (@catch(ready_count) == io::INTERRUPTED)
            {
                continue;
            }
            return REQUEST_SOURCE_FAILED~;
        }
        sz? received_byte_count = socket.read(destination);
        if (try received = received_byte_count)
        {
            return received;
        }
        if (@catch(received_byte_count) == io::INTERRUPTED)
        {
            continue;
        }
        return REQUEST_SOURCE_FAILED~;
    }
}

fn sz? write_the_socket_bytes(void* sink_context, String bytes)
{
    TcpSocket* socket = (TcpSocket*)sink_context;
    if (catch socket.write(bytes))
    {
        return REQUEST_SINK_FAILED~;
    }
    return bytes.len;
}


fn BodyByteLimits resolve_the_body_byte_limits(ServerConfiguration* configuration)
{
    sz configured_default = SERVER_DEFAULT_BODY_BYTE_LIMIT;
    if (configuration != null && configuration.default_body_byte_limit > 0)
    {
        configured_default = configuration.default_body_byte_limit;
    }
    sz maximum = configured_default;
    if (configuration != null && configuration.maximum_body_byte_limit > 0)
    {
        maximum = configuration.maximum_body_byte_limit;
    }
    return { .default_byte_count = math::min(configured_default, maximum), .maximum_byte_count = maximum };
}

fn sz get_the_reader_body_byte_limit(ServerConfiguration* configuration)
{
    BodyByteLimits limits = resolve_the_body_byte_limits(configuration);
    if (configuration != null && configuration.body_limit_fn != null)
    {
        return limits.maximum_byte_count;
    }
    return limits.default_byte_count;
}

fn void configure_the_request_reader(RequestReader* reader, ServerConfiguration* configuration)
{
    if (reader == null)
    {
        return;
    }
    reader.body_limit_fn = null;
    if (configuration != null)
    {
        reader.body_limit_fn = configuration.body_limit_fn;
    }
}

fn Request*? read_the_configured_request(RequestReader* reader, ServerConfiguration* configuration)
{
    configure_the_request_reader(reader, configuration);
    return read_the_request(reader, get_the_reader_body_byte_limit(configuration));
}

fn void write_the_read_refusal_response(HttpResponse* response, RequestReader* reader) @private
{
    switch (reader.last_refusal_kind)
    {
        case RequestRefusalKind.BODY_TOO_LARGE:
            write_text_to_the_response(response, HTTP_STATUS_PAYLOAD_TOO_LARGE, "length limit exceeded");
            return;
        case RequestRefusalKind.REQUEST_LINE_TOO_LONG:
            write_text_to_the_response(response, 414, "URI Too Long");
            return;
        case RequestRefusalKind.HEADER_SECTION_TOO_LARGE:
            write_text_to_the_response(response, 431, "Request Header Fields Too Large");
            return;
        case RequestRefusalKind.HEADER_PHASE_TIMED_OUT:
        case RequestRefusalKind.BODY_PHASE_TIMED_OUT:
            write_text_to_the_response(response, 408, "Request Timeout");
            return;
        case RequestRefusalKind.ARENA_EXHAUSTED:
            write_the_internal_error_to_the_response(response, "the request arena is exhausted");
            return;
        case RequestRefusalKind.NONE:
            return;
    }
}

fn void write_the_path_number_parse_failure_response(HttpResponse* response, RouteMatch* route_match) @private
{
    write_text_to_the_response(
        response,
        400,
        string::tformat(
            "Invalid URL: cannot parse value at index %d (`%s`) as `long`",
            *route_match.path_number_parse_failure_parameter_index,
            *route_match.path_number_parse_failure_segment
        )
    );
}

fn void write_the_method_not_allowed_response(HttpResponse* response, RouteMatch* route_match) @private
{
    write_the_status_line_to_the_response(response, 405);
    String[] allowed_methods = route_match.allowed_methods[:route_match.allowed_method_count];
    List{String} allow_tokens;
    allow_tokens.tinit();
    foreach (String method : allowed_methods)
    {
        if (!array::contains(allow_tokens.array_view(), method))
        {
            allow_tokens.push(method);
        }
        if (method == "GET" && !array::contains(allowed_methods, "HEAD") && !array::contains(allow_tokens.array_view(), "HEAD"))
        {
            allow_tokens.push("HEAD");
        }
    }
    if (!allow_tokens.is_empty())
    {
        write_the_header_to_the_response(response, "allow", string::tjoin(allow_tokens.array_view(), ", "));
    }
}


fn void write_the_too_many_requests_refusal_to_the_response(HttpResponse* response, String frozen_message, long retry_after_seconds) @private
{
    ErrorModel too_many_requests_error = build_the_copied_error(ErrorKind.INVALID, frozen_message);
    write_error_to_the_response(response, &too_many_requests_error);
    response.status = RATE_LIMIT_STATUS_TOO_MANY_REQUESTS;
    write_the_retry_after_header_to_the_response(response, retry_after_seconds);
}

fn bool carries_the_response_a_status(HttpResponse* response) @private
{
    return response.status != 0;
}

fn void write_the_information_line_to_the_log(String line) @private
{
    io::eprintn(line);
}

CorsResponseSeam the_server_cors_seam = {
    .write_the_header = &write_the_header_to_the_response,
    .write_the_status = &write_the_status_line_to_the_response,
    .carries_a_status = &carries_the_response_a_status,
    .clear_the_body = &clear_the_body_of_the_response,
};

fn void route_the_request(Server* server, Request* request, HttpResponse* response, String peer_address) @private
{
    StaticFiles* static_files = server.configuration.static_files;
    if (check_if_the_static_files_serve_the_path(static_files, request.target_path))
    {
        if (request.method != "GET" && request.method != "HEAD")
        {
            write_the_status_line_to_the_response(response, 405);
            write_the_header_to_the_response(response, "allow", "GET,HEAD");
            return;
        }
        serve_the_static_file(static_files, request, response);
        return;
    }
    RouteMatch route_match;
    RouteHandler handler_function = find_the_route_for_the_request(server.router, request, &route_match);
    request.peer_address = peer_address;
    request.trusts_the_forwarded_name = route_match.rate_limiter != null && route_match.rate_limiter.permit_table.trust_proxy;
    if (check_if_the_request_is_a_preflight(request))
    {
        if (check_if_the_client_is_allowed_by_the_rate_limit(route_match.rate_limiter, request, peer_address, response, &write_the_too_many_requests_refusal_to_the_response))
        {
            write_the_cors_headers_to_the_response(request, response, &server.configuration.cors, the_server_cors_seam);
        }
        return;
    }
    if (route_match.kind == RouteMatchKind.METHOD_NOT_ALLOWED)
    {
        write_the_method_not_allowed_response(response, &route_match);
    }
    else if (handler_function == null)
    {
        write_the_not_found_error_to_the_response(response, SERVER_ROUTE_MISS_SUBJECT_TEXT);
    }
    else if (check_if_the_client_is_allowed_by_the_rate_limit(route_match.rate_limiter, request, peer_address, response, &write_the_too_many_requests_refusal_to_the_response))
    {
        if (route_match.path_number_parse_failure_segment != null)
        {
            write_the_path_number_parse_failure_response(response, &route_match);
        }
        else
        {
            if (server.router != null)
            {
                request.provided_states = server.router.provided_states.array_view();
            }
            handler_function(request, response);
            write_the_negotiated_body_to_the_response(request, response);
        }
    }
    write_the_cors_headers_to_the_response(request, response, &server.configuration.cors, the_server_cors_seam);
}

fn bool serve_one_request(Server* server, TcpSocket* socket, Request* request, String peer_address, DString* head_buffer) @private
{
    Clock started_at = clock::now();
    HttpResponse* response = create_the_response();
    response.error_renderer = server.configuration.error_renderer;
    String request_identity = create_the_request_id(tmem);
    write_the_header_to_the_response(response, HTTP_REQUEST_NUMBER_HEADER, request_identity);
    route_the_request(server, request, response, peer_address);
    if (request.method == "HEAD")
    {
        clear_the_body_of_the_response(response);
    }
    bool will_close = !request.keep_alive || server.stop_is_requested.load();
    if (will_close && request.http_version == HttpVersion.HTTP_1_1)
    {
        write_the_header_to_the_response(response, "connection", "close");
    }
    bool was_sent = send_the_response_to_the_client_with_head_buffer(response, socket, server.is_development, head_buffer);
    if (server.access_log_enabled)
    {
        write_the_access_log_line(tmem, request_identity, request, response.status, started_at.to_now(), &write_the_information_line_to_the_log);
    }
    dispose_the_response(response);
    return was_sent && request.keep_alive && !server.stop_is_requested.load();
}

fn void open_the_thread_arena(Allocator backing) @private
{
    if (allocators::top_temp != null)
    {
        return;
    }
    TempAllocator*? arena = allocators::new_temp_allocator(backing, SERVER_REQUEST_ARENA_BYTE_COUNT);
    if (catch arena)
    {
        return;
    }
    allocators::current_temp = arena;
    allocators::top_temp = arena;
}

fn void recycle_the_thread_arena() @private
{
    allocators::destroy_temp_allocators();
}

fn void serve_the_connection(Server* server, TcpSocket* socket) @private
{
    @pool()
    {
        String peer_address = "";
        if (try peer_addr = socket.peer_address())
        {
            peer_address = peer_addr.to_tstring();
        }
        RequestReader* reader = create_the_request_reader(socket, &read_the_socket_bytes, &write_the_socket_bytes);
        if (reader == null)
        {
            (void)socket.close();
            return;
        }
        DString head_buffer;
        head_buffer.init(mem);
        defer head_buffer.free();
        bool keep_serving = true;
        while (keep_serving)
        {
            @pool()
            {
                if (try request = read_the_configured_request(reader, &server.configuration))
                {
                    server.open_request_count.add(1);
                    keep_serving = serve_one_request(server, socket, request, peer_address, &head_buffer);
                    server.open_request_count.sub(1);
                }
                else
                {
                    if (reader.last_refusal_kind != RequestRefusalKind.NONE)
                    {
                        HttpResponse* error_response = create_the_response();
                        write_the_read_refusal_response(error_response, reader);
                        send_the_response_to_the_client(error_response, socket, server.is_development);
                        dispose_the_response(error_response);
                    }
                    keep_serving = false;
                }
            };
        }
        dispose_the_request_reader(reader);
        (void)socket.close();
    };
}


fn void take_note_of_the_active_socket(Server* server, NativeSocket socket_descriptor) @private
{
    server.active_sockets_mutex.@in_lock()
    {
        server.active_sockets.push(socket_descriptor);
    };
}

fn void forget_the_active_socket(Server* server, NativeSocket socket_descriptor) @private
{
    server.active_sockets_mutex.@in_lock()
    {
        (void)server.active_sockets.remove_first_item(socket_descriptor, unordered: true);
    };
}


extern fn void* malloc_zone_pressure_relief(void* zone, usz goal) @cname("malloc_zone_pressure_relief");
extern fn int malloc_trim(usz pad) @cname("malloc_trim");

const Duration SERVER_MEMORY_SWEEP_INTERVAL = 5 * time::SEC;

Maybe{Clock} the_last_memory_sweep_at = {};

fn void sweep_the_released_pages_when_idle(Server* server) @private
{
    if (server.open_request_count.load() != 0)
    {
        return;
    }
    Clock now = clock::now();
    if (try last_sweep = the_last_memory_sweep_at.get())
    {
        if (now - last_sweep < SERVER_MEMORY_SWEEP_INTERVAL.to_nano())
        {
            return;
        }
    }
    the_last_memory_sweep_at.set(now);
    $if env::DARWIN:
        (void)malloc_zone_pressure_relief(null, 0);
    $endif
    $if env::LINUX:
        (void)malloc_trim(0);
    $endif
}

fn void run_the_accept_loop(void* context) @private
{
    Server* server = (Server*)context;
    while (!server.stop_is_requested.load())
    {
        Poll[1] listen_polls;
        listen_polls[0].socket = server.listen_socket.sock;
        listen_polls[0].events = PollSubscribe.ANY_READ;
        ulong? ready_count = net::poll(listen_polls[..], (Duration)SERVER_ACCEPT_POLL_MILLISECONDS * time::MS);
        if (catch ready_count)
        {
            continue;
        }
        if (ready_count == 0)
        {
            sweep_the_released_pages_when_idle(server);
            continue;
        }
        TcpSocket? accepted = tcp::accept(&server.listen_socket);
        if (catch accepted)
        {
            continue;
        }
        set_the_accepted_socket_options(&accepted);
        if (server.stop_is_requested.load())
        {
            (void)accepted.close();
            break;
        }
        ConnectionTask* connection_task = mem::new(ConnectionTask, { .server = server, .socket = accepted });
        if (catch server.worker_pool.add_task(&run_the_connection_task, connection_task))
        {
            (void)connection_task.socket.close();
            mem::free(connection_task);
            continue;
        }
    }
}

fn void set_the_accepted_socket_options(TcpSocket* socket) @private
{
    CInt enable = 1;
    CInt keep_alive_idle_seconds = SERVER_KEEP_ALIVE_IDLE_SECONDS;
    CInt keep_alive_interval_seconds = SERVER_KEEP_ALIVE_INTERVAL_SECONDS;
    CInt sol_socket_level = (CInt)net::os::SOL_SOCKET;
    CInt so_receive_timeout_option = (CInt)net::os::SO_RCVTIMEO;
    CInt so_send_timeout_option = (CInt)net::os::SO_SNDTIMEO;
    os::setsockopt(socket.sock, SERVER_IPPROTO_TCP_LEVEL, SERVER_TCP_NODELAY_OPTION, &enable, (Socklen_t)CInt::size);
    (void)socket.set_keepalive(true);
    os::setsockopt(socket.sock, SERVER_IPPROTO_TCP_LEVEL, SERVER_KEEP_ALIVE_IDLE_OPTION, &keep_alive_idle_seconds, (Socklen_t)CInt::size);
    os::setsockopt(socket.sock, SERVER_IPPROTO_TCP_LEVEL, SERVER_KEEP_ALIVE_INTERVAL_OPTION, &keep_alive_interval_seconds, (Socklen_t)CInt::size);
    ServerTimeval header_phase_timeout_value = { .seconds = SERVER_HEADER_PHASE_TIMEOUT_SECONDS, .microseconds = 0 };
    os::setsockopt(socket.sock, sol_socket_level, so_receive_timeout_option, &header_phase_timeout_value, (Socklen_t)ServerTimeval::size);
    os::setsockopt(socket.sock, sol_socket_level, so_send_timeout_option, &header_phase_timeout_value, (Socklen_t)ServerTimeval::size);
    $if env::DARWIN:
        CInt no_signal_pipe_option = (CInt)net::os::SO_NOSIGPIPE;
        os::setsockopt(socket.sock, sol_socket_level, no_signal_pipe_option, &enable, (Socklen_t)CInt::size);
    $endif
}

fn void run_the_connection_task(void* context) @private
{
    ConnectionTask* connection_task = (ConnectionTask*)context;
    NativeSocket socket_descriptor = connection_task.socket.sock;
    open_the_thread_arena(&the_page_backing_allocator);
    take_note_of_the_active_socket(connection_task.server, socket_descriptor);
    serve_the_connection(connection_task.server, &connection_task.socket);
    forget_the_active_socket(connection_task.server, socket_descriptor);
    mem::free(connection_task);
    recycle_the_thread_arena();
}

fn void take_the_termination_signal(CInt signal_number) @private
{
    (void)signal_number;
    the_termination_signal_arrived.store(true);
}

fn void ignore_the_pipe_signal(CInt signal_number) @private
{
    (void)signal_number;
}


fn String? read_the_bind_host_and_port(String bind, int* out_port_number) @private
{
    String host = "0.0.0.0";
    String port = bind;
    if (bind.starts_with("["))
    {
        if (try closing_bracket_index = bind.index_of_char(']'))
        {
            if (closing_bracket_index < 2)
            {
                return SERVER_BIND_REFUSED~;
            }
            host = bind[1:closing_bracket_index - 1];
            port = bind[closing_bracket_index + 1..];
        }
        else
        {
            return SERVER_BIND_REFUSED~;
        }
    }
    else
    {
        if (try last_colon_index = bind.rindex_of_char(':'))
        {
            host = bind[:last_colon_index];
            port = bind[last_colon_index + 1..];
        }
    }
    if (try parsed_port_number = read_the_whole_number_from_the_text_span(port))
    {
        if (parsed_port_number < 0 || parsed_port_number > 65535)
        {
            return SERVER_BIND_REFUSED~;
        }
        *out_port_number = (int)parsed_port_number;
        return host;
    }
    return SERVER_BIND_REFUSED~;
}

fn int read_the_server_worker_count(ServerConfiguration* configuration) @private
{
    int configured_worker_count = WORKER_COUNT_DEFAULT;
    if (configuration != null && configuration.worker_count >= WORKER_COUNT_MINIMUM)
    {
        configured_worker_count = configuration.worker_count;
    }
    if (try environment_value = env::tget_var(WORKER_COUNT_ENVIRONMENT_NAME))
    {
        if (try parsed_worker_count = read_the_whole_number_from_the_text_span(environment_value))
        {
            if (parsed_worker_count >= WORKER_COUNT_MINIMUM)
            {
                configured_worker_count = (int)parsed_worker_count;
            }
        }
    }
    configured_worker_count = math::clamp(configured_worker_count, WORKER_COUNT_MINIMUM, SERVER_WORKER_THREAD_CEILING);
    return configured_worker_count;
}

fn Server* start_the_server(ServerConfiguration* configuration, Router* router)
{
    if (configuration == null || configuration.bind.len == 0)
    {
        return null;
    }
    int port_number = 0;
    String bind_host;
    if (try parsed_host = read_the_bind_host_and_port(configuration.bind, &port_number))
    {
        bind_host = parsed_host;
    }
    else
    {
        io::eprintn("the server could not bind the configured address");
        return null;
    }
    TcpServerSocket listen_socket;
    if (try opened_socket = tcp::listen(bind_host, port_number, SERVER_LISTEN_BACKLOG, SocketOption.REUSEADDR))
    {
        listen_socket = opened_socket;
    }
    else
    {
        io::eprintn("the server could not bind the configured address");
        return null;
    }
    Server* server = mem::new(Server);
    server.listen_socket = listen_socket;
    server.is_development = configuration.is_development;
    server.access_log_enabled = configuration.access_log_enabled;
    server.configuration = *configuration;
    server.router = router;
    server.stop_is_requested.store(false);
    server.open_request_count.store(0);
    server.active_sockets.init(mem);
    if (catch server.active_sockets_mutex.init())
    {
        (void)server.listen_socket.close();
        mem::free(server);
        return null;
    }
    libc::signal(libc::SIGPIPE, &ignore_the_pipe_signal);
    int configured_worker_count = read_the_server_worker_count(configuration);
    if (catch server.worker_pool.init(mem, configured_worker_count + 1, SERVER_CONNECTION_QUEUE_CAPACITY, SERVER_WORKER_IDLE_LIFETIME, { .stack_size = SERVER_WORKER_STACK_BYTE_COUNT }))
    {
        server.active_sockets_mutex.destroy();
        server.active_sockets.free();
        (void)server.listen_socket.close();
        mem::free(server);
        return null;
    }
    if (catch server.worker_pool.prewarm(configured_worker_count + 1))
    {
        io::eprintn("the server could not start its worker threads");
        stop_the_server(server);
        return null;
    }
    if (catch server.worker_pool.add_task(&run_the_accept_loop, server))
    {
        io::eprintn("the server could not start its accepter thread");
        stop_the_server(server);
        return null;
    }
    io::eprintn(string::tformat("listening on %s", configuration.bind));
    return server;
}

fn void stop_the_server(Server* server)
{
    if (server == null)
    {
        return;
    }
    server.stop_is_requested.store(true);
    Clock drain_started = clock::now();
    while (server.open_request_count.load() > 0)
    {
        if (drain_started.to_now().to_ms() >= SERVER_DRAIN_LIMIT_MILLISECONDS)
        {
            io::eprintn("drain deadline reached — closing with requests still in flight");
            break;
        }
        (void)thread::sleep_ms(SERVER_DRAIN_POLL_MILLISECONDS);
    }
    server.active_sockets_mutex.lock();
    List{NativeSocket} closing_sockets = server.active_sockets;
    server.active_sockets.init(mem);
    server.active_sockets_mutex.unlock();
    foreach (NativeSocket closing_descriptor : closing_sockets.array_view())
    {
        Socket forced_socket = { .sock = closing_descriptor };
        (void)forced_socket.shutdown(SocketShutdownHow.BOTH);
    }
    closing_sockets.free();
    server.worker_pool.destroy_now();
    (void)server.listen_socket.close();
    server.active_sockets_mutex.destroy();
    server.active_sockets.free();
    mem::free(server);
}

fn void wait_for_the_termination_signal()
{
    libc::signal(libc::SIGTERM, &take_the_termination_signal);
    libc::signal(libc::SIGINT, &take_the_termination_signal);
    while (!the_termination_signal_arrived.load())
    {
        (void)thread::sleep_ms(SERVER_DRAIN_POLL_MILLISECONDS);
    }
}
