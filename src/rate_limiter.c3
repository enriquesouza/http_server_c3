module foundation::http;


import std::atomic;
import std::collections::list;
import std::collections::map;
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


const int RATE_LIMIT_STATUS_TOO_MANY_REQUESTS = 429;

const long RATE_LIMIT_WINDOW_SECONDS = 60;
const long RATE_LIMIT_WINDOW_MILLISECONDS = RATE_LIMIT_WINDOW_SECONDS * 1000;

const sz RATE_LIMIT_MAXIMUM_BUCKET_COUNT = 100000;

const long LOGIN_THROTTLE_WINDOW_MILLISECONDS = 15 * 60 * 1000;
const uint LOGIN_THROTTLE_FAILURE_LIMIT = 5;
const uint LOGIN_THROTTLE_EMAIL_FAILURE_LIMIT = 50;
const sz LOGIN_THROTTLE_MAXIMUM_TRACKED_EMAILS = 100000;
const sz LOGIN_THROTTLE_MAXIMUM_TRACKED_PAIRS = 100000;
const sz LOGIN_THROTTLE_MAXIMUM_EMAIL_BYTE_COUNT = 320;

const String RATE_LIMIT_FROZEN_REFUSAL_MESSAGE_TEXT = "Too many requests. Please wait a moment and try again.";

const String RATE_LIMIT_TRUSTED_PROXY_LIST_ENVIRONMENT_NAME = "ALUGUE_TRUSTED_PROXIES";
const int RATE_LIMIT_MAXIMUM_TRUSTED_PROXY_COUNT = 64;

const String RATE_LIMIT_TRUSTED_PROXY_WARNING_TEXT = "ALUGUE_TRUST_PROXY is on but ALUGUE_TRUSTED_PROXIES is empty, so the cf-connecting-ip and x-forwarded-for headers are honored from ANY peer: a caller that reaches this port directly can name itself a fresh bucket every request. Set ALUGUE_TRUSTED_PROXIES to the edge addresses (comma-separated IPs or CIDR blocks) to honor the edge headers only from the proxy";
const String RATE_LIMIT_TRUSTED_PROXY_ENTRY_WARNING_TEXT = "ALUGUE_TRUSTED_PROXIES holds an entry that is not an address or CIDR block; the entry was ignored";


alias RateLimitRefusalFn = fn void(HttpResponse* response, String frozen_message, long retry_after_seconds);


struct AddressKey
{
    char[16] address_bytes;
    int address_byte_count;
}

fn void copy_the_address_key(AddressKey* out_key, AddressKey* source_key) @private
{
    out_key.address_bytes = source_key.address_bytes;
    out_key.address_byte_count = source_key.address_byte_count;
}

const char[12] THE_IPV4_MAPPED_PREFIX_BYTES = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff };

const int RATE_LIMIT_IPV6_BYTE_COUNT = 16;
const int RATE_LIMIT_IPV4_BYTE_COUNT = 4;

fn bool parse_the_ipv4_text_into_the_key(String address, AddressKey* out_key) @private
{
    int[4] component_values = { 0, 0, 0, 0 };
    int component_count = 0;
    int current_value = -1;
    foreach (address_byte : address)
    {
        if (address_byte == '.')
        {
            if (current_value < 0 || component_count >= 4)
            {
                return false;
            }
            component_values[component_count] = current_value;
            component_count = component_count + 1;
            current_value = -1;
            continue;
        }
        if (!address_byte.is_digit())
        {
            return false;
        }
        if (current_value == 0)
        {
            return false;
        }
        if (current_value < 0)
        {
            current_value = 0;
        }
        current_value = current_value * 10 + (int)(address_byte - '0');
        if (current_value > 255)
        {
            return false;
        }
    }
    if (current_value < 0 || component_count != 3)
    {
        return false;
    }
    component_values[component_count] = current_value;
    out_key.address_bytes[0] = (char)component_values[0];
    out_key.address_bytes[1] = (char)component_values[1];
    out_key.address_bytes[2] = (char)component_values[2];
    out_key.address_bytes[3] = (char)component_values[3];
    out_key.address_byte_count = RATE_LIMIT_IPV4_BYTE_COUNT;
    return true;
}

fn bool parse_the_ipv6_text_into_the_key(String address, AddressKey* out_key) @private
{
    int[8] head_values = { 0, 0, 0, 0, 0, 0, 0, 0 };
    int[8] tail_values = { 0, 0, 0, 0, 0, 0, 0, 0 };
    int head_group_count = 0;
    int tail_group_count = 0;
    int compression_index = -1;
    sz cursor_index = 0;
    sz address_byte_count = address.len;
    if (address_byte_count == 0)
    {
        return false;
    }
    if (address[0] == ':')
    {
        if (address_byte_count < 2 || address[1] != ':')
        {
            return false;
        }
        compression_index = 0;
        cursor_index = 2;
        if (cursor_index == address_byte_count)
        {
            out_key.address_byte_count = RATE_LIMIT_IPV6_BYTE_COUNT;
            return true;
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
                return false;
            }
            compression_index = head_group_count;
            cursor_index = cursor_index + 1;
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
            AddressKey tail_key = {};
            if (!parse_the_ipv4_text_into_the_key(group, &tail_key))
            {
                return false;
            }
            int explicit_group_count = head_group_count + tail_group_count;
            int maximum_explicit_group_count = 6;
            if (compression_index >= 0)
            {
                maximum_explicit_group_count = 5;
            }
            if (explicit_group_count > maximum_explicit_group_count)
            {
                return false;
            }
            tail_values[tail_group_count] = (int)bitorder::read(tail_key.address_bytes[0:2], bitorder::UShortBE);
            tail_values[tail_group_count + 1] = (int)bitorder::read(tail_key.address_bytes[2:2], bitorder::UShortBE);
            tail_group_count = tail_group_count + 2;
            break;
        }
        if (group.len == 0 || group.len > 4)
        {
            return false;
        }
        if (!group[0].is_xdigit() || !group[^1].is_xdigit())
        {
            return false;
        }
        int group_value = 0;
        if (try parsed_group = group.to_int(16))
        {
            group_value = parsed_group;
        }
        else
        {
            return false;
        }
        if (compression_index >= 0)
        {
            if (tail_group_count >= 8)
            {
                return false;
            }
            tail_values[tail_group_count] = group_value;
            tail_group_count = tail_group_count + 1;
        }
        else
        {
            if (head_group_count >= 8)
            {
                return false;
            }
            head_values[head_group_count] = group_value;
            head_group_count = head_group_count + 1;
        }
        cursor_index = group_end_index;
        if (cursor_index < address_byte_count)
        {
            cursor_index = cursor_index + 1;
            if (cursor_index == address_byte_count)
            {
                return false;
            }
        }
    }
    int explicit_group_count = head_group_count + tail_group_count;
    if (compression_index >= 0)
    {
        if (explicit_group_count > 7)
        {
            return false;
        }
    }
    else
    {
        if (explicit_group_count != 8)
        {
            return false;
        }
    }
    int minimum_tail_index = 8 - tail_group_count;
    if (head_group_count > 0)
    {
        for (int group_index = 0; group_index <= head_group_count - 1; group_index = group_index + 1)
        {
            bitorder::write((ushort)head_values[group_index], out_key.address_bytes[group_index * 2 : 2], bitorder::UShortBE);
        }
    }
    if (tail_group_count > 0)
    {
        for (int group_index = 0; group_index <= tail_group_count - 1; group_index = group_index + 1)
        {
            int slot_index = minimum_tail_index + group_index;
            bitorder::write((ushort)tail_values[group_index], out_key.address_bytes[slot_index * 2 : 2], bitorder::UShortBE);
        }
    }
    if (head_group_count < minimum_tail_index)
    {
        mem::clear(&out_key.address_bytes[head_group_count * 2], (sz)(minimum_tail_index - head_group_count) * 2);
    }
    out_key.address_byte_count = RATE_LIMIT_IPV6_BYTE_COUNT;
    return true;
}

fn bool parse_the_address(String address, AddressKey* out_key) @private
{
    String trimmed_address = address.trim_left(" \t");
    if (trimmed_address.len == 0)
    {
        return false;
    }
    if (parse_the_ipv4_text_into_the_key(trimmed_address, out_key))
    {
        return true;
    }
    if (!parse_the_ipv6_text_into_the_key(trimmed_address, out_key))
    {
        return false;
    }
    if (out_key.address_bytes[:12] == THE_IPV4_MAPPED_PREFIX_BYTES[..])
    {
        mem::copy(&out_key.address_bytes[0], &out_key.address_bytes[12], RATE_LIMIT_IPV4_BYTE_COUNT);
        out_key.address_byte_count = RATE_LIMIT_IPV4_BYTE_COUNT;
    }
    return true;
}

fn bool check_if_the_ipv4_is_public_unicast(char[] address_bytes) @private
{
    int head_byte = (int)address_bytes[0];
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
    if (head_byte == 100 && ((int)address_bytes[1] & 0xc0) == 64)
    {
        return false;
    }
    if (head_byte == 172 && ((int)address_bytes[1] & 0xf0) == 16)
    {
        return false;
    }
    if (head_byte == 192 && (int)address_bytes[1] == 168)
    {
        return false;
    }
    if (head_byte == 169 && (int)address_bytes[1] == 254)
    {
        return false;
    }
    if (head_byte >= 224)
    {
        return false;
    }
    if (head_byte == 192 && (int)address_bytes[1] == 0 && (int)address_bytes[2] == 2)
    {
        return false;
    }
    if (head_byte == 198 && (int)address_bytes[1] == 51 && (int)address_bytes[2] == 100)
    {
        return false;
    }
    if (head_byte == 203 && (int)address_bytes[1] == 0 && (int)address_bytes[2] == 113)
    {
        return false;
    }
    return true;
}

fn bool check_if_the_ipv6_is_public_unicast(char[] address_bytes) @private
{
    ushort[8] segment_values;
    for (int segment_index = 0; segment_index <= 7; segment_index = segment_index + 1)
    {
        segment_values[segment_index] = bitorder::read(address_bytes[segment_index * 2 : 2], bitorder::UShortBE);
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
    if (address_key.address_byte_count == RATE_LIMIT_IPV4_BYTE_COUNT)
    {
        return check_if_the_ipv4_is_public_unicast(address_key.address_bytes[..]);
    }
    return check_if_the_ipv6_is_public_unicast(address_key.address_bytes[..]);
}

fn bool AddressKey.eq(&self, AddressKey other) @operator(==)
{
    if (self.address_byte_count != other.address_byte_count)
    {
        return false;
    }
    if (self.address_byte_count <= 0)
    {
        return true;
    }
    return mem::equals(self.address_bytes[:(sz)self.address_byte_count], other.address_bytes[:(sz)other.address_byte_count]);
}

fn uint AddressKey.hash(&self)
{
	if (self.address_byte_count <= 0)
	{
		return fnv32a::hash({});
	}
	return fnv32a::hash(self.address_bytes[:(sz)self.address_byte_count]);
}

fn void build_the_bucket_key(AddressKey* caller_key, AddressKey* out_bucket_key) @private
{
	copy_the_address_key(out_bucket_key, caller_key);
	if (out_bucket_key.address_byte_count == RATE_LIMIT_IPV6_BYTE_COUNT)
	{
		mem::clear(&out_bucket_key.address_bytes[8], 8);
	}
}

fn bool get_the_rightmost_public_address_from_the_forwardeds(String forwardeds, AddressKey* out_key) @private
{
    foreach_r (String entry : forwardeds.tsplit(","))
    {
        String trimmed_entry = entry.trim();
        if (trimmed_entry.len == 0)
        {
            continue;
        }
        AddressKey candidate_key = {};
        if (parse_the_address(trimmed_entry, &candidate_key) && check_if_the_address_is_public_unicast(&candidate_key))
        {
            copy_the_address_key(out_key, &candidate_key);
            return true;
        }
    }
    return false;
}


struct TrustedProxyEntry
{
    char[16] address_bytes;
    int address_byte_count;
    int prefix_bit_count;
}

TrustedProxyEntry[RATE_LIMIT_MAXIMUM_TRUSTED_PROXY_COUNT] the_trusted_proxy_entrys;
int the_trusted_proxy_entry_count = 0;
bool the_trusted_proxy_list_was_read = false;

fn bool append_the_trusted_proxy_entry(AddressKey* proxy_key, int prefix_bit_count) @private
{
    if (the_trusted_proxy_entry_count >= RATE_LIMIT_MAXIMUM_TRUSTED_PROXY_COUNT)
    {
        return false;
    }
    TrustedProxyEntry* proxy_entry = &the_trusted_proxy_entrys[the_trusted_proxy_entry_count];
    proxy_entry.address_bytes = proxy_key.address_bytes;
    proxy_entry.address_byte_count = proxy_key.address_byte_count;
    proxy_entry.prefix_bit_count = prefix_bit_count;
    the_trusted_proxy_entry_count = the_trusted_proxy_entry_count + 1;
    return true;
}

fn bool read_one_trusted_proxy_entry(String entry) @private
{
    int prefix_bit_count = -1;
    String address_part = entry;
    if (try slash_index = entry.index_of_char('/'))
    {
        address_part = entry[:slash_index];
        String prefix = entry[slash_index + 1..];
        if (prefix.len == 0)
        {
            return false;
        }
        if (try parsed_prefix_number = read_the_whole_number_from_the_text_span(prefix))
        {
            if (parsed_prefix_number < 0 || parsed_prefix_number > 128)
            {
                return false;
            }
            prefix_bit_count = (int)parsed_prefix_number;
        }
        else
        {
            return false;
        }
    }
    AddressKey proxy_key = {};
    if (!parse_the_address(address_part, &proxy_key))
    {
        return false;
    }
    int address_bit_count = proxy_key.address_byte_count * 8;
    if (prefix_bit_count < 0)
    {
        prefix_bit_count = address_bit_count;
    }
    if (prefix_bit_count > address_bit_count)
    {
        return false;
    }
    return append_the_trusted_proxy_entry(&proxy_key, prefix_bit_count);
}

fn bool check_if_the_address_is_under_the_proxy_entry(AddressKey* address_key, TrustedProxyEntry* proxy_entry) @private
{
    if (address_key.address_byte_count != proxy_entry.address_byte_count)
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
    long started_milliseconds;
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

fn PermitTable* get_the_permit_table(RateLimiter* rate_limiter) @private
{
    return &rate_limiter.permit_table;
}

fn void advance_the_bucket(PermitBucket* permit_bucket, long now_milliseconds) @private
{
    long elapsed_milliseconds = now_milliseconds - permit_bucket.started_milliseconds;
    if (elapsed_milliseconds >= 2 * RATE_LIMIT_WINDOW_MILLISECONDS)
    {
        permit_bucket.started_milliseconds = now_milliseconds;
        permit_bucket.previous_count = 0;
        permit_bucket.current_count = 0;
    }
    else if (elapsed_milliseconds >= RATE_LIMIT_WINDOW_MILLISECONDS)
    {
        permit_bucket.started_milliseconds = permit_bucket.started_milliseconds + RATE_LIMIT_WINDOW_MILLISECONDS;
        permit_bucket.previous_count = permit_bucket.current_count;
        permit_bucket.current_count = 0;
    }
}

fn double get_the_bucket_load(PermitBucket* permit_bucket, long now_milliseconds) @private
{
    long elapsed_milliseconds = now_milliseconds - permit_bucket.started_milliseconds;
    double decay_value = 1.0 - (double)elapsed_milliseconds / (double)RATE_LIMIT_WINDOW_MILLISECONDS;
    decay_value = math::clamp(decay_value, 0.0, 1.0);
    return (double)permit_bucket.previous_count * decay_value + (double)permit_bucket.current_count;
}

fn long count_the_retry_after_seconds(PermitBucket* permit_bucket, long now_milliseconds, int permits_per_minute) @private
{
    double elapsed_seconds = (double)(now_milliseconds - permit_bucket.started_milliseconds) / 1000.0;
    double window_seconds = (double)RATE_LIMIT_WINDOW_SECONDS;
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
    retry_after_seconds = math::min(retry_after_seconds, RATE_LIMIT_WINDOW_SECONDS + 1);
    return retry_after_seconds;
}

fn void evict_the_stale_buckets(PermitTable* permit_table, long now_milliseconds) @private
{
    List{AddressKey} stale_keys;
    stale_keys.init(tmem);
    defer stale_keys.free();
    foreach (it : permit_table.bucket_table.iter())
    {
        if (now_milliseconds - it.value.started_milliseconds >= 2 * RATE_LIMIT_WINDOW_MILLISECONDS)
        {
            stale_keys.push(it.key);
        }
    }
    foreach (AddressKey stale_key : stale_keys)
    {
        permit_table.bucket_table.remove(stale_key);
    }
}

fn bool admit_the_caller_to_the_table(PermitTable* permit_table, AddressKey* caller_key, long* out_retry_after_seconds) @private
{
    AddressKey bucket_key_storage = {};
    build_the_bucket_key(caller_key, &bucket_key_storage);
    long now_milliseconds = get_the_monotonic_milliseconds();
    permit_table.table_mutex.@in_lock()
    {
        if (permit_table.bucket_table.len() >= RATE_LIMIT_MAXIMUM_BUCKET_COUNT)
        {
            evict_the_stale_buckets(permit_table, now_milliseconds);
        }
        PermitBucket*? bucket_option = permit_table.bucket_table.get_ref(bucket_key_storage);
        PermitBucket* permit_bucket;
        if (try bucket = bucket_option)
        {
            permit_bucket = bucket;
        }
        else if (permit_table.bucket_table.len() >= RATE_LIMIT_MAXIMUM_BUCKET_COUNT)
        {
            *out_retry_after_seconds = RATE_LIMIT_WINDOW_SECONDS + 1;
            return false;
        }
        else
        {
            PermitBucket fresh_bucket = { .started_milliseconds = now_milliseconds, .previous_count = 0, .current_count = 0 };
            permit_table.bucket_table.set(bucket_key_storage, fresh_bucket);
            if (try inserted_bucket = permit_table.bucket_table.get_ref(bucket_key_storage))
            {
                permit_bucket = inserted_bucket;
            }
            else
            {
                return false;
            }
        }
        advance_the_bucket(permit_bucket, now_milliseconds);
        if (get_the_bucket_load(permit_bucket, now_milliseconds) >= (double)permit_table.permits_per_minute)
        {
            *out_retry_after_seconds = count_the_retry_after_seconds(permit_bucket, now_milliseconds, permit_table.permits_per_minute);
            return false;
        }
        permit_bucket.current_count = permit_bucket.current_count + 1;
        return true;
    };
}


fn void find_the_caller_address(PermitTable* permit_table, Request* request, String peer_address, AddressKey* out_caller_key) @private
{
    AddressKey peer_key = {};
    if (!parse_the_address(peer_address, &peer_key))
    {
        peer_key.address_byte_count = 0;
    }
    if (!permit_table.trust_proxy || !check_if_the_peer_may_name_the_caller(peer_address))
    {
        copy_the_address_key(out_caller_key, &peer_key);
        return;
    }
    AddressKey edge_key = {};
    if (parse_the_address(get_the_header(request, "cf-connecting-ip"), &edge_key) && check_if_the_address_is_public_unicast(&edge_key))
    {
        copy_the_address_key(out_caller_key, &edge_key);
        return;
    }
    String forwarded = get_the_header(request, "x-forwarded-for");
    if (forwarded.len > 0 && get_the_rightmost_public_address_from_the_forwardeds(forwarded, &edge_key))
    {
        copy_the_address_key(out_caller_key, &edge_key);
        return;
    }
    copy_the_address_key(out_caller_key, &peer_key);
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
        PermitTable trust_table = { .trust_proxy = true };
        find_the_caller_address(&trust_table, request, request.peer_address, &caller_key);
    }
    else if (!parse_the_address(request.peer_address, &caller_key))
    {
        caller_key.address_byte_count = 0;
    }
    return render_the_address_key(&caller_key);
}

fn int read_the_address_group_value(AddressKey* address_key, int group_index) @private
{
    return (int)bitorder::read(address_key.address_bytes[group_index * 2 : 2], bitorder::UShortBE);
}

fn String render_the_address_key(AddressKey* address_key) @private
{
    if (address_key.address_byte_count == RATE_LIMIT_IPV4_BYTE_COUNT)
    {
        return string::tformat(
            "%d.%d.%d.%d",
            ((int)address_key.address_bytes[0]) & 255,
            ((int)address_key.address_bytes[1]) & 255,
            ((int)address_key.address_bytes[2]) & 255,
            ((int)address_key.address_bytes[3]) & 255
        );
    }
    if (address_key.address_byte_count == RATE_LIMIT_IPV6_BYTE_COUNT)
    {
        return string::tformat(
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
    return "";
}


fn void read_the_trusted_proxy_list_from_the_environment(bool trust_proxy)
{
    the_trusted_proxy_entry_count = 0;
    the_trusted_proxy_list_was_read = true;
    if (try proxy_list = env::tget_var(RATE_LIMIT_TRUSTED_PROXY_LIST_ENVIRONMENT_NAME))
    {
        foreach (String entry : proxy_list.split(tmem, ","))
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
    }
    if (the_trusted_proxy_entry_count == 0 && trust_proxy)
    {
        io::eprintn(RATE_LIMIT_TRUSTED_PROXY_WARNING_TEXT);
    }
}

fn bool check_if_the_peer_may_name_the_caller(String peer_address)
{
    AddressKey peer_key = {};
    if (!parse_the_address(peer_address, &peer_key))
    {
        return false;
    }
    if (the_trusted_proxy_entry_count == 0)
    {
        return !check_if_the_address_is_public_unicast(&peer_key);
    }
    foreach (&proxy_entry : the_trusted_proxy_entrys[:the_trusted_proxy_entry_count])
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
    AddressKey caller_key = {};
    find_the_caller_address(permit_table, request, peer_address, &caller_key);
    long retry_after_seconds = 0;
    if (admit_the_caller_to_the_table(permit_table, &caller_key, &retry_after_seconds))
    {
        return true;
    }
    if (write_the_too_many_requests_response != null)
    {
        write_the_too_many_requests_response(response, RATE_LIMIT_FROZEN_REFUSAL_MESSAGE_TEXT, retry_after_seconds);
    }
    return false;
}


struct LoginWindow
{
    uint failure_count;
    long window_start_milliseconds;
}

Mutex the_login_throttle_mutex;
Atomic{int} the_login_throttle_mutex_stage = { .data = 0 };

fn void ensure_the_login_throttle_mutex_is_ready() @private
{
    if (the_login_throttle_mutex_stage.load() == 2)
    {
        return;
    }
    int expected_stage = 0;
    if (the_login_throttle_mutex_stage.compare_exchange(&expected_stage, 1))
    {
        if (catch the_login_throttle_mutex.init())
        {
            the_login_throttle_mutex_stage.store(0);
            return;
        }
        the_login_throttle_mutex_stage.store(2);
        return;
    }
    while (the_login_throttle_mutex_stage.load() != 2)
    {
        thread::yield();
    }
}

map::HashMap{String, LoginWindow}* the_login_pair_window_table = null;

map::HashMap{String, LoginWindow}* the_login_email_window_table = null;

long the_login_throttle_blind_start_milliseconds = 0;

long the_login_store_refusal_count_for_the_test = 0;

enum LoginStoreOutcome : int
{
    LOGIN_STORE_STORED,
    LOGIN_STORE_SKIPPED_FOR_A_FULL_MAP,
    LOGIN_STORE_REFUSED_BY_MEMORY,
}

fn String build_the_email_key(String email) @private
{
    String trimmed_email = email.trim();
    trimmed_email = trimmed_email[:math::min(trimmed_email.len, LOGIN_THROTTLE_MAXIMUM_EMAIL_BYTE_COUNT)];
    return trimmed_email.to_lower_tcopy();
}

fn String build_the_login_pair_key(String caller_address, String email_key) @private
{
    AddressKey caller_key = {};
    AddressKey bucket_key = {};
    if (parse_the_address(caller_address, &caller_key))
    {
        build_the_bucket_key(&caller_key, &bucket_key);
    }
    return string::tformat("%s|%s", render_the_address_key(&bucket_key), email_key);
}

fn bool check_if_the_login_window_is_stale(LoginWindow* login_window, long now_milliseconds) @private
{
    return now_milliseconds - login_window.window_start_milliseconds >= LOGIN_THROTTLE_WINDOW_MILLISECONDS;
}

fn void evict_the_stale_login_windows(long now_milliseconds) @private
{
    List{String} stale_email_keys;
    stale_email_keys.init(tmem);
    defer stale_email_keys.free();
    foreach (it : the_login_email_window_table.iter())
    {
        if (check_if_the_login_window_is_stale(&it.value, now_milliseconds))
        {
            stale_email_keys.push(it.key);
        }
    }
    foreach (String stale_email_key : stale_email_keys)
    {
        the_login_email_window_table.remove(stale_email_key);
    }
    List{String} stale_pair_keys;
    stale_pair_keys.init(tmem);
    defer stale_pair_keys.free();
    foreach (it : the_login_pair_window_table.iter())
    {
        if (check_if_the_login_window_is_stale(&it.value, now_milliseconds))
        {
            stale_pair_keys.push(it.key);
        }
    }
    foreach (String stale_pair_key : stale_pair_keys)
    {
        the_login_pair_window_table.remove(stale_pair_key);
    }
}

fn LoginStoreOutcome find_or_create_the_login_pair_window(String pair_key, long now_milliseconds, LoginWindow** out_login_window) @private
{
    *out_login_window = null;
    sz tracked_count = the_login_pair_window_table.len();
    if (tracked_count >= LOGIN_THROTTLE_MAXIMUM_TRACKED_PAIRS)
    {
        evict_the_stale_login_windows(now_milliseconds);
        tracked_count = the_login_pair_window_table.len();
    }
    if (try existing_window = the_login_pair_window_table.get_ref(pair_key))
    {
        *out_login_window = existing_window;
        return LOGIN_STORE_STORED;
    }
    if (tracked_count >= LOGIN_THROTTLE_MAXIMUM_TRACKED_PAIRS)
    {
        return LOGIN_STORE_SKIPPED_FOR_A_FULL_MAP;
    }
    LoginWindow fresh_login_window = { .failure_count = 0, .window_start_milliseconds = now_milliseconds };
    the_login_pair_window_table.set(pair_key, fresh_login_window);
    if (try inserted_window = the_login_pair_window_table.get_ref(pair_key))
    {
        *out_login_window = inserted_window;
        return LOGIN_STORE_STORED;
    }
    return LOGIN_STORE_SKIPPED_FOR_A_FULL_MAP;
}

fn LoginStoreOutcome find_or_create_the_login_email_window(String email_key, long now_milliseconds, LoginWindow** out_login_window) @private
{
    *out_login_window = null;
    sz tracked_count = the_login_email_window_table.len();
    if (tracked_count >= LOGIN_THROTTLE_MAXIMUM_TRACKED_EMAILS)
    {
        evict_the_stale_login_windows(now_milliseconds);
        tracked_count = the_login_email_window_table.len();
    }
    if (try existing_window = the_login_email_window_table.get_ref(email_key))
    {
        *out_login_window = existing_window;
        return LOGIN_STORE_STORED;
    }
    if (tracked_count >= LOGIN_THROTTLE_MAXIMUM_TRACKED_EMAILS)
    {
        return LOGIN_STORE_SKIPPED_FOR_A_FULL_MAP;
    }
    LoginWindow fresh_login_window = { .failure_count = 0, .window_start_milliseconds = now_milliseconds };
    the_login_email_window_table.set(email_key, fresh_login_window);
    if (try inserted_window = the_login_email_window_table.get_ref(email_key))
    {
        *out_login_window = inserted_window;
        return LOGIN_STORE_STORED;
    }
    return LOGIN_STORE_SKIPPED_FOR_A_FULL_MAP;
}

fn void count_the_login_failure_into_the_window(LoginWindow* login_window, long now_milliseconds) @private
{
    if (now_milliseconds - login_window.window_start_milliseconds >= LOGIN_THROTTLE_WINDOW_MILLISECONDS)
    {
        login_window.failure_count = 0;
        login_window.window_start_milliseconds = now_milliseconds;
    }
    login_window.failure_count = login_window.failure_count + 1;
}

fn void raise_the_login_throttle_blind_latch(long now_milliseconds) @private
{
    the_login_throttle_blind_start_milliseconds = now_milliseconds;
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
    long now_milliseconds = get_the_monotonic_milliseconds();
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        long blind_elapsed_milliseconds = now_milliseconds - the_login_throttle_blind_start_milliseconds;
        if (the_login_throttle_blind_start_milliseconds != 0 && blind_elapsed_milliseconds < LOGIN_THROTTLE_WINDOW_MILLISECONDS)
        {
            if (retry_after_seconds_out != null)
            {
                long remaining_milliseconds = LOGIN_THROTTLE_WINDOW_MILLISECONDS - blind_elapsed_milliseconds;
                *retry_after_seconds_out = remaining_milliseconds / 1000 + 1;
            }
            return true;
        }
        if (the_login_pair_window_table == null || the_login_email_window_table == null)
        {
            return false;
        }
        String email_key  = build_the_email_key(email);
        String pair_key   = build_the_login_pair_key(caller_address, email_key);
        if (try pair_window = the_login_pair_window_table.get_ref(pair_key))
        {
            if (pair_window.failure_count >= LOGIN_THROTTLE_FAILURE_LIMIT && now_milliseconds - pair_window.window_start_milliseconds < LOGIN_THROTTLE_WINDOW_MILLISECONDS)
            {
                if (retry_after_seconds_out != null)
                {
                    long remaining_milliseconds = pair_window.window_start_milliseconds + LOGIN_THROTTLE_WINDOW_MILLISECONDS - now_milliseconds;
                    *retry_after_seconds_out = remaining_milliseconds / 1000 + 1;
                }
                return true;
            }
        }
        if (try email_window = the_login_email_window_table.get_ref(email_key))
        {
            if (email_window.failure_count >= LOGIN_THROTTLE_EMAIL_FAILURE_LIMIT && now_milliseconds - email_window.window_start_milliseconds < LOGIN_THROTTLE_WINDOW_MILLISECONDS)
            {
                if (retry_after_seconds_out != null)
                {
                    long remaining_milliseconds = email_window.window_start_milliseconds + LOGIN_THROTTLE_WINDOW_MILLISECONDS - now_milliseconds;
                    *retry_after_seconds_out = remaining_milliseconds / 1000 + 1;
                }
                return true;
            }
        }
        return false;
    };
}

fn bool start_the_login_throttle_table()
{
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        if (the_login_pair_window_table == null)
        {
            the_login_pair_window_table = mem::new(map::HashMap{String, LoginWindow});
            the_login_pair_window_table.init(mem);
        }
        if (the_login_email_window_table == null)
        {
            the_login_email_window_table = mem::new(map::HashMap{String, LoginWindow});
            the_login_email_window_table.init(mem);
        }
        return the_login_pair_window_table != null && the_login_email_window_table != null;
    };
}

fn bool check_if_the_login_throttle_is_healthy()
{
    return the_login_pair_window_table != null && the_login_email_window_table != null;
}

fn void dispose_the_login_throttle_table()
{
    ensure_the_login_throttle_mutex_is_ready();
    the_login_throttle_mutex.@in_lock()
    {
        if (the_login_pair_window_table != null)
        {
            the_login_pair_window_table.free();
            mem::free(the_login_pair_window_table);
            the_login_pair_window_table = null;
        }
        if (the_login_email_window_table != null)
        {
            the_login_email_window_table.free();
            mem::free(the_login_email_window_table);
            the_login_email_window_table = null;
        }
        the_login_throttle_blind_start_milliseconds = 0;
    };
}

fn void save_the_login_failure(String caller_address, String email)
{
    if (email.len == 0)
    {
        return;
    }
    ensure_the_login_throttle_mutex_is_ready();
    String email_key = build_the_email_key(email);
    long now_milliseconds = get_the_monotonic_milliseconds();
    the_login_throttle_mutex.@in_lock()
    {
        if (the_login_pair_window_table == null)
        {
            the_login_pair_window_table = mem::new(map::HashMap{String, LoginWindow});
            the_login_pair_window_table.init(mem);
        }
        if (the_login_email_window_table == null)
        {
            the_login_email_window_table = mem::new(map::HashMap{String, LoginWindow});
            the_login_email_window_table.init(mem);
        }
        if (the_login_store_refusal_count_for_the_test > 0)
        {
            the_login_store_refusal_count_for_the_test = the_login_store_refusal_count_for_the_test - 1;
            raise_the_login_throttle_blind_latch(now_milliseconds);
            return;
        }
        LoginWindow* pair_window = null;
        LoginStoreOutcome pair_outcome = find_or_create_the_login_pair_window(build_the_login_pair_key(caller_address, email_key), now_milliseconds, &pair_window);
        if (pair_outcome == LOGIN_STORE_STORED && pair_window != null)
        {
            count_the_login_failure_into_the_window(pair_window, now_milliseconds);
        }
        LoginWindow* email_window = null;
        LoginStoreOutcome email_outcome = find_or_create_the_login_email_window(email_key, now_milliseconds, &email_window);
        if (email_outcome == LOGIN_STORE_STORED && email_window != null)
        {
            count_the_login_failure_into_the_window(email_window, now_milliseconds);
        }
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
        the_login_throttle_blind_start_milliseconds = 0;
        if (the_login_pair_window_table != null)
        {
            the_login_pair_window_table.free();
            mem::free(the_login_pair_window_table);
            the_login_pair_window_table = null;
        }
        if (the_login_email_window_table != null)
        {
            the_login_email_window_table.free();
            mem::free(the_login_email_window_table);
            the_login_email_window_table = null;
        }
    };
}

fn void clear_the_login_failures(String caller_address, String email)
{
    if (email.len == 0)
    {
        return;
    }
    ensure_the_login_throttle_mutex_is_ready();
    String email_key = build_the_email_key(email);
    String pair_key = build_the_login_pair_key(caller_address, email_key);
    the_login_throttle_mutex.@in_lock()
    {
        if (the_login_pair_window_table == null)
        {
            return;
        }
        the_login_pair_window_table.remove(pair_key);
    };
}
