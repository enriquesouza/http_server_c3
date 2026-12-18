module foundation::http;


import std::atomic;
import std::collections::fixedlist;
import std::collections::list;
import std::collections::map;
import std::collections::maybe;
import std::core::ascii;
import std::core::bitorder;
import std::core::dstring;
import std::core::mem;
import std::core::string;
import std::hash::fnv32a;
import std::io;
import std::math;
import std::os::env;
import std::thread;
import std::time;
import std::time::clock;


const int RATE_LIMIT_STATUS_TOO_MANY_REQUESTS = 429;

const Duration RATE_LIMIT_WINDOW = time::MIN;

const sz RATE_LIMIT_MAXIMUM_BUCKET_COUNT = 100000;

const Duration LOGIN_THROTTLE_WINDOW = time::MIN * 15;
const uint LOGIN_THROTTLE_FAILURE_LIMIT = 5;
const uint LOGIN_THROTTLE_EMAIL_FAILURE_LIMIT = 50;
const sz LOGIN_THROTTLE_MAXIMUM_TRACKED_EMAILS = 100000;
const sz LOGIN_THROTTLE_MAXIMUM_TRACKED_PAIRS = 100000;
const sz LOGIN_THROTTLE_MAXIMUM_EMAIL_BYTE_COUNT = 320;

const String RATE_LIMIT_FROZEN_REFUSAL_MESSAGE_TEXT = "Too many requests. Please wait a moment and try again.";

const String RATE_LIMIT_TRUSTED_PROXY_LIST_ENVIRONMENT_NAME = "HTTP_SERVER_TRUSTED_PROXIES";
const String LEGACY_RATE_LIMIT_TRUSTED_PROXY_LIST_ENVIRONMENT_NAME = "ALUGUE_TRUSTED_PROXIES";
const int RATE_LIMIT_MAXIMUM_TRUSTED_PROXY_COUNT = 64;

const String RATE_LIMIT_TRUSTED_PROXY_WARNING_TEXT = "a rate limiter trusts forwarded addresses but HTTP_SERVER_TRUSTED_PROXIES is empty, so the cf-connecting-ip and x-forwarded-for headers are honored from any private or loopback peer and never from a public peer. Set HTTP_SERVER_TRUSTED_PROXIES to the reverse proxy addresses (comma-separated IPs or CIDR blocks) to honor the forwarded headers only from those proxies";
const String RATE_LIMIT_TRUSTED_PROXY_ENTRY_WARNING_TEXT = "HTTP_SERVER_TRUSTED_PROXIES holds an entry that is not an address or CIDR block; the entry was ignored";


alias RateLimitRefusalFn = fn void(HttpResponse* response, String frozen_message, long retry_after_seconds);


enum AddressKind : char (int byte_count)
{
    EMPTY { 0 },
    IPV4  { 4 },
    IPV6  { 16 },
}

struct AddressKey
{
    char[16] address_bytes;
    AddressKind kind;
}

excuse INVALID_ADDRESS;

const char[12] THE_IPV4_MAPPED_PREFIX_BYTES = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff };

fn AddressKey? parse_the_ipv4_text_into_the_key(String address) @private
{
    char[4] component_bytes = { 0, 0, 0, 0 };
    int component_count = 0;
    int current_value = -1;
    foreach (address_byte : address)
    {
        if (address_byte == '.')
        {
            if (current_value < 0 || component_count >= 4)
            {
                return INVALID_ADDRESS~;
            }
            component_bytes[component_count] = (char)current_value;
            component_count++;
            current_value = -1;
            continue;
        }
        if (!address_byte.is_digit())
        {
            return INVALID_ADDRESS~;
        }
        if (current_value == 0)
        {
            return INVALID_ADDRESS~;
        }
        if (current_value < 0)
        {
            current_value = 0;
        }
        current_value = current_value * 10 + (int)(address_byte - '0');
        if (current_value > 255)
        {
            return INVALID_ADDRESS~;
        }
    }
    if (current_value < 0 || component_count != 3)
    {
        return INVALID_ADDRESS~;
    }
    component_bytes[component_count] = (char)current_value;
    AddressKey key = { .kind = AddressKind.IPV4 };
    key.address_bytes[:4] = component_bytes[..];
    return key;
}

fn AddressKey? parse_the_ipv6_text_into_the_key(String address) @private
{
    ushort[8] head_values = { 0, 0, 0, 0, 0, 0, 0, 0 };
    ushort[8] tail_values = { 0, 0, 0, 0, 0, 0, 0, 0 };
    int head_group_count = 0;
    int tail_group_count = 0;
    int compression_index = -1;
    sz cursor_index = 0;
    sz address_byte_count = address.len;
    if (address_byte_count == 0)
    {
        return INVALID_ADDRESS~;
    }
    if (address[0] == ':')
    {
        if (address_byte_count < 2 || address[1] != ':')
        {
            return INVALID_ADDRESS~;
        }
        compression_index = 0;
        cursor_index = 2;
        if (cursor_index == address_byte_count)
        {
            return { .kind = AddressKind.IPV6 };
        }
    }
    while (true)
    {
        if (cursor_index == address_byte_count)
        {
            break;
        }
        if (address[cursor_index] == ':')
        {
            if (compression_index >= 0)
            {
                return INVALID_ADDRESS~;
            }
            compression_index = head_group_count;
            cursor_index++;
            if (cursor_index == address_byte_count)
            {
                break;
            }
            continue;
        }
        bool carries_dot = false;
        sz group_end_index = address_byte_count;
        if (try delimiter_offset = address[cursor_index..].index_of_chars(":."))
        {
            group_end_index = cursor_index + delimiter_offset;
            if (address[group_end_index] == '.')
            {
                carries_dot = true;
                group_end_index = address_byte_count;
            }
        }
        String group = address[cursor_index..group_end_index - 1];
        if (carries_dot)
        {
            AddressKey? tail_key = parse_the_ipv4_text_into_the_key(group);
            if (catch tail_key)
            {
                return INVALID_ADDRESS~;
            }
            int explicit_group_count = head_group_count + tail_group_count;
            int maximum_explicit_group_count = 6;
            if (compression_index >= 0)
            {
                maximum_explicit_group_count = 5;
            }
            if (explicit_group_count > maximum_explicit_group_count)
            {
                return INVALID_ADDRESS~;
            }
            tail_values[tail_group_count] = bitorder::read(tail_key.address_bytes[0:2], bitorder::UShortBE);
            tail_values[tail_group_count + 1] = bitorder::read(tail_key.address_bytes[2:2], bitorder::UShortBE);
            tail_group_count = tail_group_count + 2;
            break;
        }
        if (group.len == 0 || group.len > 4)
        {
            return INVALID_ADDRESS~;
        }
        if (!group[0].is_xdigit() || !group[^1].is_xdigit())
        {
            return INVALID_ADDRESS~;
        }
        ushort? group_value = string::to_integer{ushort}(group, 16);
        if (catch group_value)
        {
            return INVALID_ADDRESS~;
        }
        if (compression_index >= 0)
        {
            if (tail_group_count >= 8)
            {
                return INVALID_ADDRESS~;
            }
            tail_values[tail_group_count] = group_value;
            tail_group_count++;
        }
        else
        {
            if (head_group_count >= 8)
            {
                return INVALID_ADDRESS~;
            }
            head_values[head_group_count] = group_value;
            head_group_count++;
        }
        cursor_index = group_end_index;
        if (cursor_index < address_byte_count)
        {
            cursor_index++;
            if (cursor_index == address_byte_count)
            {
                return INVALID_ADDRESS~;
            }
        }
    }
    int explicit_group_count = head_group_count + tail_group_count;
    if (compression_index >= 0)
    {
        if (explicit_group_count > 7)
        {
            return INVALID_ADDRESS~;
        }
    }
    else
    {
        if (explicit_group_count != 8)
        {
            return INVALID_ADDRESS~;
        }
    }
    AddressKey out_key = { .kind = AddressKind.IPV6 };
    int minimum_tail_index = 8 - tail_group_count;
    foreach (int group_index, ushort head_value : head_values[:head_group_count])
    {
        bitorder::write(head_value, out_key.address_bytes[group_index * 2 : 2], bitorder::UShortBE);
    }
    foreach (int group_index, ushort tail_value : tail_values[:tail_group_count])
    {
        int slot_index = minimum_tail_index + group_index;
        bitorder::write(tail_value, out_key.address_bytes[slot_index * 2 : 2], bitorder::UShortBE);
    }
    if (head_group_count < minimum_tail_index)
    {
        mem::clear(&out_key.address_bytes[head_group_count * 2], (sz)(minimum_tail_index - head_group_count) * 2);
    }
    return out_key;
}

fn AddressKey? parse_the_address(String address) @private
{
    String trimmed_address = address.trim_left(" \t");
    if (trimmed_address.len == 0)
    {
        return INVALID_ADDRESS~;
    }
    if (try key = parse_the_ipv4_text_into_the_key(trimmed_address))
    {
        return key;
    }
    AddressKey? ipv6_key = parse_the_ipv6_text_into_the_key(trimmed_address);
    if (catch ipv6_key)
    {
        return INVALID_ADDRESS~;
    }
    if (ipv6_key.address_bytes[:12] == THE_IPV4_MAPPED_PREFIX_BYTES[..])
    {
        mem::copy(&ipv6_key.address_bytes[0], &ipv6_key.address_bytes[12], AddressKind.IPV4.byte_count);
        ipv6_key.kind = AddressKind.IPV4;
    }
    return ipv6_key;
}

fn bool check_if_the_ipv4_is_public_unicast(char[] address_bytes) @private
{
    char head_byte = address_bytes[0];
    if (head_byte == 0 || head_byte >= 240)
    {
        return false;
    }
    if (head_byte == 127)
    {
        return false;
    }
    if (head_byte == 10)
    {
        return false;
    }
    if (head_byte == 100 && (address_bytes[1] & 0xc0) == 64)
    {
        return false;
    }
    if (head_byte == 172 && (address_bytes[1] & 0xf0) == 16)
    {
        return false;
    }
    if (head_byte == 192 && address_bytes[1] == 168)
    {
        return false;
    }
    if (head_byte == 169 && address_bytes[1] == 254)
    {
        return false;
    }
    if (head_byte >= 224)
    {
        return false;
    }
    if (head_byte == 192 && address_bytes[1] == 0 && address_bytes[2] == 2)
    {
        return false;
    }
    if (head_byte == 198 && address_bytes[1] == 51 && address_bytes[2] == 100)
    {
        return false;
    }
    if (head_byte == 203 && address_bytes[1] == 0 && address_bytes[2] == 113)
    {
        return false;
    }
    return true;
}

fn bool check_if_the_ipv6_is_public_unicast(char[] address_bytes) @private
{
    ushort[8] segment_values;
    foreach (segment_index, &segment_value : segment_values)
    {
        *segment_value = bitorder::read(address_bytes[segment_index * 2 : 2], bitorder::UShortBE);
    }
    int head_segment = (int)segment_values[0];
    if (head_segment == 0)
    {
        return false;
    }
    if ((head_segment & 0xff00) == 0xff00)
    {
        return false;
    }
    if ((head_segment & 0xffc0) == 0xfe80)
    {
        return false;
    }
    if ((head_segment & 0xfe00) == 0xfc00)
    {
        return false;
    }
    if (head_segment == 0x2001 && (int)segment_values[1] == 0x0db8)
    {
        return false;
    }
    return true;
}

fn bool check_if_the_address_is_public_unicast(AddressKey* address_key) @private
{
    if (address_key == null || address_key.kind == AddressKind.EMPTY)
    {
        return false;
    }
    if (address_key.kind == AddressKind.IPV4)
    {
        return check_if_the_ipv4_is_public_unicast(address_key.address_bytes[..]);
    }
    return check_if_the_ipv6_is_public_unicast(address_key.address_bytes[..]);
}

fn bool AddressKey.eq(&self, AddressKey other) @operator(==)
{
    if (self.kind != other.kind)
    {
        return false;
    }
    if (self.kind == AddressKind.EMPTY)
    {
        return true;
    }
    return mem::equals(self.address_bytes[:(sz)self.kind.byte_count], other.address_bytes[:(sz)other.kind.byte_count]);
}

fn uint AddressKey.hash(&self)
{
	if (self.kind == AddressKind.EMPTY)
	{
		return fnv32a::hash({});
	}
	return fnv32a::hash(self.address_bytes[:(sz)self.kind.byte_count]);
}

fn void build_the_bucket_key(AddressKey* caller_key, AddressKey* out_bucket_key) @private
{
	*out_bucket_key = *caller_key;
	if (out_bucket_key.kind == AddressKind.IPV6)
	{
		mem::clear(&out_bucket_key.address_bytes[8], 8);
	}
}

fn AddressKey? get_the_rightmost_public_address_from_the_forwardeds(String forwardeds) @private
{
    @pool()
    {
        foreach_r (String entry : forwardeds.tsplit(","))
        {
            String trimmed_entry = entry.trim();
            if (trimmed_entry.len == 0)
            {
                continue;
            }
            if (try candidate_key = parse_the_address(trimmed_entry) && check_if_the_address_is_public_unicast(&candidate_key))
            {
                return candidate_key;
            }
        }
    };
    return NOT_FOUND~;
}


struct TrustedProxyEntry
{
    char[16] address_bytes;
    AddressKind kind;
    int prefix_bit_count;
}

FixedList{TrustedProxyEntry, RATE_LIMIT_MAXIMUM_TRUSTED_PROXY_COUNT} the_trusted_proxy_entrys;
bool the_trusted_proxy_list_was_read = false;

fn bool append_the_trusted_proxy_entry(AddressKey* proxy_key, int prefix_bit_count) @private
{
    TrustedProxyEntry proxy_entry = {
        .address_bytes = proxy_key.address_bytes,
        .kind = proxy_key.kind,
        .prefix_bit_count = prefix_bit_count,
    };
    if (catch the_trusted_proxy_entrys.push_try(proxy_entry))
    {
        return false;
    }
    return true;
}

fn bool read_one_trusted_proxy_entry(String entry) @private
{
    int? prefix_bit_count = NOT_FOUND~;
    String address_part = entry;
    if (try slash_index = entry.index_of_char('/'))
    {
        address_part = entry[:slash_index];
        String prefix = entry[slash_index + 1..];
        if (prefix.len == 0)
        {
            return false;
        }
        long? parsed_prefix_number = read_the_whole_number_from_the_text_span(prefix);
        if (catch parsed_prefix_number)
        {
            return false;
        }
        if (parsed_prefix_number < 0 || parsed_prefix_number > 128)
        {
            return false;
        }
        prefix_bit_count = (int)parsed_prefix_number;
    }
    AddressKey? proxy_key = parse_the_address(address_part);
    if (catch proxy_key)
    {
        return false;
    }
    int address_bit_count = proxy_key.kind.byte_count * 8;
    int resolved_prefix_bit_count = prefix_bit_count ?? address_bit_count;
    if (resolved_prefix_bit_count > address_bit_count)
    {
        return false;
    }
    return append_the_trusted_proxy_entry(&proxy_key, resolved_prefix_bit_count);
}

fn bool check_if_the_address_is_under_the_proxy_entry(AddressKey* address_key, TrustedProxyEntry* proxy_entry) @private
{
    if (address_key.kind != proxy_entry.kind)
    {
        return false;
    }
    int whole_byte_count = proxy_entry.prefix_bit_count / 8;
    int remaining_bit_count = proxy_entry.prefix_bit_count % 8;
    if (address_key.address_bytes[:(sz)whole_byte_count] != proxy_entry.address_bytes[:(sz)whole_byte_count])
    {
        return false;
    }
    if (remaining_bit_count == 0)
    {
        return true;
    }
    int boundary_mask = (int)(0xffU << (8 - remaining_bit_count)) & 0xff;
    return ((int)address_key.address_bytes[whole_byte_count] & boundary_mask) == ((int)proxy_entry.address_bytes[whole_byte_count] & boundary_mask);
}


struct PermitBucket
{
    Clock started_at;
    uint previous_count;
    uint current_count;
}

struct PermitTable
{
    int permits_per_minute;
    bool trust_proxy;
    Mutex table_mutex;
    map::HashMap{AddressKey, PermitBucket} bucket_table;
}

struct PermitDecision @private
{
    bool admitted;
    long retry_after_seconds;
}

fn PermitTable* get_the_permit_table(RateLimiter* rate_limiter) @private
{
    return &rate_limiter.permit_table;
}

fn void advance_the_bucket(PermitBucket* permit_bucket, Clock now) @private
{
    NanoDuration elapsed = now - permit_bucket.started_at;
    if (elapsed >= (RATE_LIMIT_WINDOW * 2).to_nano())
    {
        permit_bucket.started_at = now;
        permit_bucket.previous_count = 0;
        permit_bucket.current_count = 0;
    }
    else if (elapsed >= RATE_LIMIT_WINDOW.to_nano())
    {
        permit_bucket.started_at = permit_bucket.started_at + RATE_LIMIT_WINDOW;
        permit_bucket.previous_count = permit_bucket.current_count;
        permit_bucket.current_count = 0;
    }
}

fn double get_the_bucket_load(PermitBucket* permit_bucket, Clock now) @private
{
    NanoDuration elapsed = now - permit_bucket.started_at;
    double decay_value = 1.0 - elapsed.to_sec() / RATE_LIMIT_WINDOW.to_sec();
    decay_value = math::clamp(decay_value, 0.0, 1.0);
    return (double)permit_bucket.previous_count * decay_value + (double)permit_bucket.current_count;
}

fn long count_the_retry_after_seconds(PermitBucket* permit_bucket, Clock now, int permits_per_minute) @private
{
    double elapsed_seconds = (now - permit_bucket.started_at).to_sec();
    double window_seconds = RATE_LIMIT_WINDOW.to_sec();
    double wait_seconds;
    if (permit_bucket.current_count >= (uint)permits_per_minute || permit_bucket.previous_count == 0)
    {
        wait_seconds = window_seconds - elapsed_seconds;
    }
    else
    {
        double room_value = (double)(permits_per_minute - (int)permit_bucket.current_count) / (double)permit_bucket.previous_count;
        wait_seconds = window_seconds * (1.0 - room_value) - elapsed_seconds;
    }
    wait_seconds = math::max(wait_seconds, 0.0);
    long retry_after_seconds = (long)wait_seconds + 1;
    retry_after_seconds = math::min(retry_after_seconds, (long)(RATE_LIMIT_WINDOW / time::SEC) + 1);
    return retry_after_seconds;
}

fn void evict_the_stale_buckets(PermitTable* permit_table, Clock now) @private
{
    NanoDuration stale_after = (RATE_LIMIT_WINDOW * 2).to_nano();
    @pool()
    {
        List{AddressKey} stale_keys;
        stale_keys.tinit();
        foreach (it : permit_table.bucket_table.iter())
        {
            if (now - it.value.started_at >= stale_after)
            {
                stale_keys.push(it.key);
            }
        }
        foreach (AddressKey stale_key : stale_keys)
        {
            permit_table.bucket_table.remove(stale_key);
        }
    };
}

fn PermitDecision admit_the_caller_to_the_table(PermitTable* permit_table, AddressKey* caller_key) @private
{
    AddressKey bucket_key_storage = {};
    build_the_bucket_key(caller_key, &bucket_key_storage);
    Clock now = clock::now();
    permit_table.table_mutex.@in_lock()
    {
        if (permit_table.bucket_table.len() >= RATE_LIMIT_MAXIMUM_BUCKET_COUNT)
        {
            evict_the_stale_buckets(permit_table, now);
        }
        PermitBucket* permit_bucket;
        if (try bucket = permit_table.bucket_table.get_ref(bucket_key_storage))
        {
            permit_bucket = bucket;
        }
        else if (permit_table.bucket_table.len() >= RATE_LIMIT_MAXIMUM_BUCKET_COUNT)
        {
            return { .admitted = false, .retry_after_seconds = (long)(RATE_LIMIT_WINDOW / time::SEC) + 1 };
        }
        else
        {
            permit_bucket = &permit_table.bucket_table[bucket_key_storage];
            *permit_bucket = { .started_at = now, .previous_count = 0, .current_count = 0 };
        }
        advance_the_bucket(permit_bucket, now);
        if (get_the_bucket_load(permit_bucket, now) >= (double)permit_table.permits_per_minute)
        {
            return { .admitted = false, .retry_after_seconds = count_the_retry_after_seconds(permit_bucket, now, permit_table.permits_per_minute) };
        }
        permit_bucket.current_count++;
        return { .admitted = true, .retry_after_seconds = 0 };
    };
}


fn AddressKey find_the_caller_address(bool trust_proxy, Request* request, String peer_address) @private
{
    AddressKey peer_key = parse_the_address(peer_address) ?? {};
    if (request == null || !trust_proxy || !check_if_the_peer_may_name_the_caller(peer_address))
    {
        return peer_key;
    }
    if (count_the_header(request, "cf-connecting-ip") == 1)
    {
        if (try edge_key = parse_the_address(get_the_header(request, "cf-connecting-ip")) && check_if_the_address_is_public_unicast(&edge_key))
        {
            return edge_key;
        }
    }
    foreach_r (header_pair : request.header_pairs)
    {
        if (header_pair.name.compare_to_ignore_case("x-forwarded-for") != 0 || header_pair.header_value.len == 0)
        {
            continue;
        }
        if (try edge_key = get_the_rightmost_public_address_from_the_forwardeds(header_pair.header_value))
        {
            return edge_key;
        }
    }
    return peer_key;
}

fn String read_the_caller_address_of_the_request(Request* request)
{
    AddressKey caller_key = {};
    if (request == null)
    {
        return "";
    }
    if (request.trusts_the_forwarded_name)
    {
        caller_key = find_the_caller_address(true, request, request.peer_address);
    }
    else
    {
        caller_key = parse_the_address(request.peer_address) ?? {};
    }
    return render_the_address_key(tmem, &caller_key) ?? "";
}

fn int read_the_address_group_value(AddressKey* address_key, int group_index) @private
{
    return (int)bitorder::read(address_key.address_bytes[group_index * 2 : 2], bitorder::UShortBE);
}

fn String? render_the_address_key(Allocator allocator, AddressKey* address_key) @private
{
    if (address_key.kind == AddressKind.IPV4)
    {
        return string::format(
            allocator,
            "%d.%d.%d.%d",
            address_key.address_bytes[0],
            address_key.address_bytes[1],
            address_key.address_bytes[2],
            address_key.address_bytes[3]
        );
    }
    if (address_key.kind == AddressKind.IPV6)
    {
        return string::format(
            allocator,
            "%x:%x:%x:%x:%x:%x:%x:%x",
            read_the_address_group_value(address_key, 0),
            read_the_address_group_value(address_key, 1),
            read_the_address_group_value(address_key, 2),
            read_the_address_group_value(address_key, 3),
            read_the_address_group_value(address_key, 4),
            read_the_address_group_value(address_key, 5),
            read_the_address_group_value(address_key, 6),
            read_the_address_group_value(address_key, 7)
        );
    }
    return NOT_FOUND~;
}


fn void read_the_trusted_proxy_list_text(String proxy_list)
{
    @pool()
    {
        Splitter entries = proxy_list.tokenize(",");
        while (try entry = entries.next())
        {
            String trimmed_entry = entry.trim();
            if (trimmed_entry.len > 0)
            {
                if (!read_one_trusted_proxy_entry(trimmed_entry))
                {
                    io::eprintn(RATE_LIMIT_TRUSTED_PROXY_ENTRY_WARNING_TEXT);
                }
            }
        }
    };
}

fn void read_the_trusted_proxy_list_from_the_environment(bool trust_proxy)
{
    the_trusted_proxy_entrys.clear();
    the_trusted_proxy_list_was_read = true;
    if (try proxy_list = env::tget_var(RATE_LIMIT_TRUSTED_PROXY_LIST_ENVIRONMENT_NAME))
    {
        read_the_trusted_proxy_list_text(proxy_list);
    }
    else
    {
        if (try legacy_proxy_list = env::tget_var(LEGACY_RATE_LIMIT_TRUSTED_PROXY_LIST_ENVIRONMENT_NAME))
        {
            read_the_trusted_proxy_list_text(legacy_proxy_list);
        }
    }
    if (the_trusted_proxy_entrys.is_empty() && trust_proxy)
    {
        io::eprintn(RATE_LIMIT_TRUSTED_PROXY_WARNING_TEXT);
    }
}

fn bool check_if_the_peer_may_name_the_caller(String peer_address)
{
    AddressKey? peer_key = parse_the_address(peer_address);
    if (catch peer_key)
    {
        return false;
    }
    if (the_trusted_proxy_entrys.is_empty())
    {
        return !check_if_the_address_is_public_unicast(&peer_key);
    }
    foreach (&proxy_entry : the_trusted_proxy_entrys.array_view())
    {
        if (check_if_the_address_is_under_the_proxy_entry(&peer_key, proxy_entry))
        {
            return true;
        }
    }
    return false;
}

fn sz count_the_rate_limiter_buckets_for_the_test(RateLimiter* rate_limiter)
{
    if (rate_limiter == null)
    {
        return 0;
    }
    PermitTable* permit_table = get_the_permit_table(rate_limiter);
    permit_table.table_mutex.@in_lock()
    {
        return permit_table.bucket_table.len();
    };
}

fn RateLimiter* create_the_rate_limiter(int permits_per_minute, bool trust_proxy)
{
    if (permits_per_minute < 1)
    {
        return null;
    }
    if (!the_trusted_proxy_list_was_read)
    {
        the_trusted_proxy_list_was_read = true;
        read_the_trusted_proxy_list_from_the_environment(trust_proxy);
    }
    RateLimiter* rate_limiter = mem::new(RateLimiter);
    rate_limiter.permit_table.permits_per_minute = permits_per_minute;
    rate_limiter.permit_table.trust_proxy = trust_proxy;
    if (catch rate_limiter.permit_table.table_mutex.init())
    {
        mem::free(rate_limiter);
        return null;
    }
    rate_limiter.permit_table.bucket_table.init(mem);
    return rate_limiter;
}

fn void dispose_the_rate_limiter(RateLimiter* rate_limiter)
{
    if (rate_limiter == null)
    {
        return;
    }
    rate_limiter.permit_table.bucket_table.free();
    rate_limiter.permit_table.table_mutex.destroy();
    mem::free(rate_limiter);
}

fn bool check_if_the_client_is_allowed_by_the_rate_limit(RateLimiter* rate_limiter, Request* request, String peer_address, HttpResponse* response, RateLimitRefusalFn write_the_too_many_requests_response)
{
    if (rate_limiter == null || request == null || response == null)
    {
        return true;
    }
    PermitTable* permit_table = get_the_permit_table(rate_limiter);
    AddressKey caller_key = find_the_caller_address(permit_table.trust_proxy, request, peer_address);
    PermitDecision decision = admit_the_caller_to_the_table(permit_table, &caller_key);
    if (decision.admitted)
    {
        return true;
    }
    if (write_the_too_many_requests_response != null)
    {
        write_the_too_many_requests_response(response, RATE_LIMIT_FROZEN_REFUSAL_MESSAGE_TEXT, decision.retry_after_seconds);
    }
    return false;
}


struct LoginWindow
{
    uint failure_count;
    Clock window_start;
}

enum MutexInitStage : int @private
{
    UNINITIALIZED,
    INITIALIZING,
    READY,
}

Mutex the_login_throttle_mutex;
Atomic{MutexInitStage} the_login_throttle_mutex_stage = { .data = MutexInitStage.UNINITIALIZED };

fn void ensure_the_login_throttle_mutex_is_ready() @private
{
    if (the_login_throttle_mutex_stage.load() == MutexInitStage.READY)
    {
        return;
    }
    MutexInitStage expected_stage = MutexInitStage.UNINITIALIZED;
    if (the_login_throttle_mutex_stage.compare_exchange(&expected_stage, MutexInitStage.INITIALIZING))
    {
        if (catch the_login_throttle_mutex.init())
        {
            the_login_throttle_mutex_stage.store(MutexInitStage.UNINITIALIZED);
            return;
        }
        the_login_throttle_mutex_stage.store(MutexInitStage.READY);
        return;
    }
    while (the_login_throttle_mutex_stage.load() != MutexInitStage.READY)
    {
        thread::yield();
    }
}

map::HashMap{String, LoginWindow} the_login_pair_window_table;

map::HashMap{String, LoginWindow} the_login_email_window_table;

Maybe{Clock} the_login_throttle_blind_start = {};

long the_login_store_refusal_count_for_the_test = 0;

fn String build_the_email_key(Allocator allocator, String email) @private
{
    String trimmed_email = email.trim();
    trimmed_email = trimmed_email[:math::min(trimmed_email.len, LOGIN_THROTTLE_MAXIMUM_EMAIL_BYTE_COUNT)];
    return trimmed_email.to_lower_copy(allocator);
}

fn String build_the_login_pair_key(Allocator allocator, String caller_address, String email_key) @private
{
    @pool()
    {
        AddressKey caller_key = parse_the_address(caller_address) ?? {};
        AddressKey bucket_key = {};
        build_the_bucket_key(&caller_key, &bucket_key);
        return string::format(allocator, "%s|%s", render_the_address_key(tmem, &bucket_key) ?? "", email_key);
    };
}

fn bool check_if_the_login_window_is_stale(LoginWindow* login_window, Clock now) @private
{
    return now - login_window.window_start >= LOGIN_THROTTLE_WINDOW.to_nano();
}

fn void evict_stale_login_windows_from_table(map::HashMap{String, LoginWindow}* table, Clock now) @private
{
    @pool()
    {
        List{String} stale_keys;
        stale_keys.tinit();
        foreach (it : table.iter())
        {
            if (check_if_the_login_window_is_stale(&it.value, now))
            {
                stale_keys.push(it.key);
            }
        }
        foreach (String stale_key : stale_keys)
        {
            table.remove(stale_key);
        }
    };
}

fn void evict_the_stale_login_windows(Clock now) @private
{
    evict_stale_login_windows_from_table(&the_login_email_window_table, now);
    evict_stale_login_windows_from_table(&the_login_pair_window_table, now);
}

fn LoginWindow*? find_or_create_the_login_window(
    map::HashMap{String, LoginWindow}* table,
    sz maximum_tracked_count,
    String key,
    Clock now
) @private
{
    sz tracked_count = table.len();
    if (tracked_count >= maximum_tracked_count)
    {
        evict_stale_login_windows_from_table(table, now);
        tracked_count = table.len();
    }
    if (try existing_window = table.get_ref(key))
    {
        return existing_window;
    }
    if (tracked_count >= maximum_tracked_count)
    {
        return CAPACITY_EXCEEDED~;
    }
    LoginWindow fresh_login_window = { .failure_count = 0, .window_start = now };
    table.set(key, fresh_login_window);
    if (try inserted_window = table.get_ref(key))
    {
        return inserted_window;
    }
    return CAPACITY_EXCEEDED~;
}

fn void count_the_login_failure_into_the_window(LoginWindow* login_window, Clock now) @private
{
    if (now - login_window.window_start >= LOGIN_THROTTLE_WINDOW.to_nano())
    {
        login_window.failure_count = 0;
        login_window.window_start = now;
    }
    login_window.failure_count++;
}

fn void raise_the_login_throttle_blind_latch(Clock now) @private
{
    the_login_throttle_blind_start.set(now);
}

fn void ensure_the_login_throttle_tables_started() @private
{
    if (!the_login_pair_window_table.is_initialized())
    {
        the_login_pair_window_table.init(mem);
    }
    if (!the_login_email_window_table.is_initialized())
    {
        the_login_email_window_table.init(mem);
    }
}

fn void reset_the_login_throttle_tables() @private
{
    if (the_login_pair_window_table.is_initialized())
    {
        the_login_pair_window_table.free();
        the_login_pair_window_table = {};
    }
    if (the_login_email_window_table.is_initialized())
    {
        the_login_email_window_table.free();
        the_login_email_window_table = {};
    }
    the_login_throttle_blind_start.reset();
}

fn long count_the_login_retry_after_seconds(NanoDuration elapsed, NanoDuration window_span) @private
{
    NanoDuration clamped_elapsed = max(elapsed, (NanoDuration)0);
    NanoDuration remaining = window_span - clamped_elapsed;
    return remaining.to_ms() / 1000 + 1;
}

fn bool check_if_the_login_is_throttled(String caller_address, String email, long* retry_after_seconds_out)
{
    if (retry_after_seconds_out != null)
    {
        *retry_after_seconds_out = 0;
    }
    if (email.len == 0)
    {
        return false;
    }
    Clock now = clock::now();
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        NanoDuration window_span = LOGIN_THROTTLE_WINDOW.to_nano();
        if (try blind_start = the_login_throttle_blind_start.get())
        {
            NanoDuration blind_elapsed = now - blind_start;
            if (blind_elapsed < window_span)
            {
                if (retry_after_seconds_out != null)
                {
                    *retry_after_seconds_out = count_the_login_retry_after_seconds(blind_elapsed, window_span);
                }
                return true;
            }
        }
        if (!the_login_pair_window_table.is_initialized() || !the_login_email_window_table.is_initialized())
        {
            return false;
        }
        @pool()
        {
            String email_key = build_the_email_key(tmem, email);
            String pair_key = build_the_login_pair_key(tmem, caller_address, email_key);
            if (try pair_window = the_login_pair_window_table.get_ref(pair_key))
            {
                NanoDuration elapsed = now - pair_window.window_start;
                if (pair_window.failure_count >= LOGIN_THROTTLE_FAILURE_LIMIT && elapsed < window_span)
                {
                    if (retry_after_seconds_out != null)
                    {
                        *retry_after_seconds_out = count_the_login_retry_after_seconds(elapsed, window_span);
                    }
                    return true;
                }
            }
            if (try email_window = the_login_email_window_table.get_ref(email_key))
            {
                NanoDuration elapsed = now - email_window.window_start;
                if (email_window.failure_count >= LOGIN_THROTTLE_EMAIL_FAILURE_LIMIT && elapsed < window_span)
                {
                    if (retry_after_seconds_out != null)
                    {
                        *retry_after_seconds_out = count_the_login_retry_after_seconds(elapsed, window_span);
                    }
                    return true;
                }
            }
        };
        return false;
    };
}

fn bool start_the_login_throttle_table()
{
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        ensure_the_login_throttle_tables_started();
        return the_login_pair_window_table.is_initialized() && the_login_email_window_table.is_initialized();
    };
}

fn bool check_if_the_login_throttle_is_healthy()
{
    return the_login_pair_window_table.is_initialized() && the_login_email_window_table.is_initialized();
}

fn void dispose_the_login_throttle_table()
{
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        reset_the_login_throttle_tables();
    };
}

fn void save_the_login_failure(String caller_address, String email)
{
    if (email.len == 0)
    {
        return;
    }
    ensure_the_login_throttle_mutex_is_ready();
    Clock now = clock::now();
    the_login_throttle_mutex.@in_lock()
    {
        ensure_the_login_throttle_tables_started();
        if (the_login_store_refusal_count_for_the_test > 0)
        {
            the_login_store_refusal_count_for_the_test = the_login_store_refusal_count_for_the_test - 1;
            raise_the_login_throttle_blind_latch(now);
            return;
        }
        @pool()
        {
            String email_key = build_the_email_key(tmem, email);
            String pair_key = build_the_login_pair_key(tmem, caller_address, email_key);
            bool capacity_exceeded = false;
            if (try pair_window = find_or_create_the_login_window(&the_login_pair_window_table, LOGIN_THROTTLE_MAXIMUM_TRACKED_PAIRS, pair_key, now))
            {
                count_the_login_failure_into_the_window(pair_window, now);
            }
            else
            {
                capacity_exceeded = true;
            }
            if (try email_window = find_or_create_the_login_window(&the_login_email_window_table, LOGIN_THROTTLE_MAXIMUM_TRACKED_EMAILS, email_key, now))
            {
                count_the_login_failure_into_the_window(email_window, now);
            }
            else
            {
                capacity_exceeded = true;
            }
            if (capacity_exceeded)
            {
                raise_the_login_throttle_blind_latch(now);
            }
        };
    };
}

fn void arm_the_login_store_refusal_for_the_test(long refusal_count)
{
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        the_login_store_refusal_count_for_the_test = refusal_count;
    };
}

fn void clear_the_login_throttle_for_the_test()
{
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        the_login_store_refusal_count_for_the_test = 0;
        reset_the_login_throttle_tables();
    };
}

fn void clear_the_login_failures(String caller_address, String email)
{
    if (email.len == 0)
    {
        return;
    }
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        if (!the_login_pair_window_table.is_initialized())
        {
            return;
        }
        @pool()
        {
            String email_key = build_the_email_key(tmem, email);
            String pair_key = build_the_login_pair_key(tmem, caller_address, email_key);
            the_login_pair_window_table.remove(pair_key);
        };
    };
}
