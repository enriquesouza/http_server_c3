module foundation::http;

import std::core::test;

struct LeanAddressesParseVec
{
    String input;
    bool expected_ok;
    AddressKind expected_kind;
    char[16] expected_bytes;
}

struct LeanAddressesPublicVec
{
    AddressKind kind;
    char[16] address_bytes;
    bool expected_public;
}

struct LeanAddressesBucketVec
{
    AddressKind caller_kind;
    char[16] caller_bytes;
    AddressKind expected_kind;
    char[16] expected_bytes;
}

struct LeanAddressesProxyParseVec
{
    String input;
    bool expected_ok;
    AddressKind expected_kind;
    char[16] expected_bytes;
    int expected_prefix_bits;
}

struct LeanAddressesProxyMatchVec
{
    AddressKind addr_kind;
    char[16] addr_bytes;
    AddressKind proxy_kind;
    char[16] proxy_bytes;
    int prefix_bit_count;
    bool expected_match;
}

struct LeanAddressesRenderVec
{
    AddressKind kind;
    char[16] address_bytes;
    bool expected_ok;
    String expected_text;
}

struct LeanAddressesPeerMayNameVec
{
    String proxy_text;
    String peer_text;
    bool expected_allowed;
}

struct LeanAddressesCallerVec
{
    bool has_request;
    bool trust_proxy;
    String proxy_text;
    String peer_text;
    String h1_name;
    String h1_value;
    String h2_name;
    String h2_value;
    AddressKind expected_kind;
    char[16] expected_bytes;
}

const LeanAddressesParseVec[327] LEAN_ADDRESSES_IPV4_VECTORS =
{
    { "", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.0", true, AddressKind.IPV4, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4", true, AddressKind.IPV4, { 1, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "127.0.0.1", true, AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "192.168.1.1", true, AddressKind.IPV4, { 192, 168, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.255.255.255", true, AddressKind.IPV4, { 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "100.64.0.1", true, AddressKind.IPV4, { 100, 64, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.256", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "999.999.999.999", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.02.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.00.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.09", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "+1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "-1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.+2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1. 2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x091.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1..2.3", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2..4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "...", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4/24", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4:80", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0x7f.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1234567890.1.2.3", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "4294967296.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4\x00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x001.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.\x004", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.0", true, AddressKind.IPV4, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.9", true, AddressKind.IPV4, { 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.1.0.0", true, AddressKind.IPV4, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.1.0.9", true, AddressKind.IPV4, { 0, 1, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.255.0.0", true, AddressKind.IPV4, { 0, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.255.0.9", true, AddressKind.IPV4, { 0, 255, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.0.0.0", true, AddressKind.IPV4, { 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.0.0.9", true, AddressKind.IPV4, { 1, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.0.0", true, AddressKind.IPV4, { 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.0.9", true, AddressKind.IPV4, { 1, 1, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.255.0.0", true, AddressKind.IPV4, { 1, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.255.0.9", true, AddressKind.IPV4, { 1, 255, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.0.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.1.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.1.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.255.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.255.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.1.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.1.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.255.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.255.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.0.0.0", true, AddressKind.IPV4, { 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.0.0.9", true, AddressKind.IPV4, { 255, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.1.0.0", true, AddressKind.IPV4, { 255, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.1.0.9", true, AddressKind.IPV4, { 255, 1, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.255.0.0", true, AddressKind.IPV4, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.255.0.9", true, AddressKind.IPV4, { 255, 255, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255.256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "255..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.0.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.1.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.1.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.255.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.255.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256.256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "256..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".1.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".1.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".1.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".1.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".1.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".01.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".01.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".01.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".01.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".01.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".255.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".255.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".255.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".255.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".255.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".256.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".256.0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".256.0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".256.0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".256.0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0.9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0.01", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0. ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "aa", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "000", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0a0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0a.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0aa", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "...", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".a0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".a.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".aa", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a0a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "a.a", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "aa0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "aa.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "aaa", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } }
};

const LeanAddressesParseVec[168] LEAN_ADDRESSES_IPV6_VECTORS =
{
    { "", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":::", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "1::", true, AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1::2", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":1:2:3:4:5:6:7", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1:2:3:4:5:6:7:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1:2:3:4:5:6:7", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1:2:3:4:5:6:7:8", true, AddressKind.IPV6, { 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8 } },
    { "1:2:3:4:5:6:7:8:9", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "fe80::1", true, AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:db8::1", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:0db8:0000:0000:0000:0000:0000:0001", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:db8:85a3::8a2e:370:7334", true, AddressKind.IPV6, { 32, 1, 13, 184, 133, 163, 0, 0, 0, 0, 138, 46, 3, 112, 115, 52 } },
    { "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff", true, AddressKind.IPV6, { 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255 } },
    { "ABCD:ef01:2345:6789:0:1:2:3", true, AddressKind.IPV6, { 171, 205, 239, 1, 35, 69, 103, 137, 0, 0, 0, 1, 0, 2, 0, 3 } },
    { "0001:0002:0003:0004:0005:0006:0007:0008", true, AddressKind.IPV6, { 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8 } },
    { "1:2:3:4:5:6:7::", true, AddressKind.IPV6, { 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0 } },
    { "::1:2:3:4:5:6:7", true, AddressKind.IPV6, { 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7 } },
    { "12345::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1::g", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0x1::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1_2::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 2001:db8::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:db8::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1:2:3::4:5:6:7:8", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:192.0.2.128", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 192, 0, 2, 128 } },
    { "::ffff:0.0.0.0", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 0, 0, 0 } },
    { "::ffff:255.255.255.255", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255 } },
    { "::ffff:256.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:01.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:1.2.3", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:1.2.3.4:5", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:1.2.3.4::", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "64:ff9b::192.0.2.33", true, AddressKind.IPV6, { 0, 100, 255, 155, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 2, 33 } },
    { "1:2:3:4:5:6:192.0.2.1", true, AddressKind.IPV6, { 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 192, 0, 2, 1 } },
    { "::192.0.2.1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 2, 1 } },
    { "1:2:3:4:5:6:7:1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1:2:3:4:5:6::1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1:2:3:4:5::1.2.3.4", true, AddressKind.IPV6, { 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 1, 2, 3, 4 } },
    { "fe80::1%eth0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "[::1]", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0.0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:db8::/32", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1\x00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::0", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "::ffff", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255 } },
    { "::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1.2.3.4", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4 } },
    { "0::", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0::0", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "0::ffff", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255 } },
    { "0::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0::1.2.3.4", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4 } },
    { "1::", true, AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1::0", true, AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1::1", true, AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "1::ffff", true, AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255 } },
    { "1::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1::1.2.3.4", true, AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4 } },
    { "ffff::", true, AddressKind.IPV6, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ffff::0", true, AddressKind.IPV6, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ffff::1", true, AddressKind.IPV6, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "ffff::ffff", true, AddressKind.IPV6, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255 } },
    { "ffff::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ffff::1.2.3.4", true, AddressKind.IPV6, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4 } },
    { "12345::", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "12345::0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "12345::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "12345::ffff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "12345::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "12345::1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4::", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4::0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4::ffff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4::12345", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4::1.2.3.4", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "000", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "00.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0f0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0ff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0f:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0f.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0:0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0:f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0::", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0:.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0.:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "0..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f0f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f0:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ff0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "fff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ff:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "ff.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f:0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f:f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f::", true, AddressKind.IPV6, { 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f:.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f.f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f.:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "f..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":0f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":0:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":f0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":ff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":f:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":f.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::0", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::f", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15 } },
    { ":::", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":.0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":.f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":.:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ":..", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".0.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".f0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".ff", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".f:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".f.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".:0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".:f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".::", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ".:.", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..0", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..f", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "..:", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "...", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } }
};

const LeanAddressesParseVec[66] LEAN_ADDRESSES_PARSE_ADDR_VECTORS =
{
    { "", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "  \x09 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "127.0.0.1", true, AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 127.0.0.1", true, AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09127.0.0.1", true, AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "127.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "127.0.0.1\x09", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x0a127.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { " ::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "\x09::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " ::ffff:192.0.2.128", true, AddressKind.IPV4, { 192, 0, 2, 128, 0, 0, 0, 0, 0, 0, 255, 255, 192, 0, 2, 128 } },
    { "::ffff:0.0.0.0", true, AddressKind.IPV4, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 0, 0, 0 } },
    { "::ffff:255.255.255.255", true, AddressKind.IPV4, { 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255 } },
    { "::FFFF:10.0.0.1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 255, 255, 10, 0, 0, 1 } },
    { "::ffff:0a00:0001", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 255, 255, 10, 0, 0, 1 } },
    { "0:0:0:0:0:ffff:0a00:0001", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 255, 255, 10, 0, 0, 1 } },
    { "::ffff:256.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:192.0.2.128 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "[::1]", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.2.3.4:443", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "fe80::1", true, AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860:4860::8888", true, AddressKind.IPV6, { 32, 1, 72, 96, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136 } },
    { "0x1::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1_2::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "not-an-ip", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 1.2.3.4\x00", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "::ffff:8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 255, 255, 8, 8, 8, 8 } },
    { "::ffff:8.8.8.8 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "fe80::1", true, AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "fe80::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "01.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 10.0.0.1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 10.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " ::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { " ::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " ::ffff:8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 255, 255, 8, 8, 8, 8 } },
    { " ::ffff:8.8.8.8 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " fe80::1", true, AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { " fe80::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 01.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 01.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " bad ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x0910.0.0.1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x0910.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "\x09::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09::ffff:8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 255, 255, 8, 8, 8, 8 } },
    { "\x09::ffff:8.8.8.8 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09fe80::1", true, AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "\x09fe80::1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x0901.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x0901.0.0.1 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "\x09bad ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } }
};

const LeanAddressesPublicVec[166] LEAN_ADDRESSES_PUBLIC_VECTORS =
{
    { AddressKind.IPV4, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 0, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 9, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 10, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 63, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 127, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 126, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 127, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 169, 253, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 169, 254, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 169, 254, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 169, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 15, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 31, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 192, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 192, 0, 1, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 192, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 192, 0, 2, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 192, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 192, 167, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 192, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 192, 168, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 192, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 198, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 198, 51, 99, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 198, 51, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 198, 51, 100, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 198, 51, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 203, 0, 112, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 203, 0, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 203, 0, 113, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 203, 0, 114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 223, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 239, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 60, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 61, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 62, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 63, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 64, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 65, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 66, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 67, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 68, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 69, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 70, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 71, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 72, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 73, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 74, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 75, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 76, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 77, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 78, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 79, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 80, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 81, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 82, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 83, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 84, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 85, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 86, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 87, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 89, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 90, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 91, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 92, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 93, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 94, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 95, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 96, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 98, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 99, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 100, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 101, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 102, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 103, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 104, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 105, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 106, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 107, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 108, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 109, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 110, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 111, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 112, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 113, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 114, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 115, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 116, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 117, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 118, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 119, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 120, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 121, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 122, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 123, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 124, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 125, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 126, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 127, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 100, 128, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 129, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 130, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 100, 131, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 14, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 15, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 16, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 17, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 18, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 19, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 20, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 21, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 22, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 23, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 24, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 25, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 26, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 27, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 28, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 29, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 30, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 31, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV4, { 172, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 33, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 34, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV4, { 172, 35, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true },
    { AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 0, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 18, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 32, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 32, 1, 13, 183, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 32, 1, 13, 185, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 32, 1, 72, 96, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136 }, true },
    { AddressKind.IPV6, { 32, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 251, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 253, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 254, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 254, 127, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 254, 191, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 254, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 254, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true },
    { AddressKind.IPV6, { 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.IPV6, { 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, false },
    { AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false },
    { AddressKind.EMPTY, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false }
};

const LeanAddressesBucketVec[16] LEAN_ADDRESSES_BUCKET_VECTORS =
{
    { AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.EMPTY, { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 }, AddressKind.EMPTY, { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 } },
    { AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV4, { 8, 8, 8, 8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 }, AddressKind.IPV4, { 8, 8, 8, 8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 } },
    { AddressKind.IPV6, { 32, 1, 13, 184, 17, 34, 51, 68, 0, 0, 0, 0, 0, 0, 0, 1 }, AddressKind.IPV6, { 32, 1, 13, 184, 17, 34, 51, 68, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 32, 1, 13, 184, 17, 34, 51, 68, 255, 238, 221, 204, 187, 170, 153, 136 }, AddressKind.IPV6, { 32, 1, 13, 184, 17, 34, 51, 68, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 254, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255 }, AddressKind.IPV6, { 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 0, 170, 187, 204, 221, 238, 255, 1, 1 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 1, 170, 187, 204, 221, 238, 255, 1, 2 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 2, 170, 187, 204, 221, 238, 255, 1, 3 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 3, 170, 187, 204, 221, 238, 255, 1, 4 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 4, 170, 187, 204, 221, 238, 255, 1, 5 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 5, 170, 187, 204, 221, 238, 255, 1, 6 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 6, 170, 187, 204, 221, 238, 255, 1, 7 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 7, 170, 187, 204, 221, 238, 255, 1, 8 }, AddressKind.IPV6, { 38, 6, 71, 0, 71, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0 } }
};

const LeanAddressesProxyParseVec[52] LEAN_ADDRESSES_PROXY_PARSE_VECTORS =
{
    { "", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "/", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "/24", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 32 },
    { "10.0.0.0/8", true, AddressKind.IPV4, { 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8 },
    { "10.0.0.1/0", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/1", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 1 },
    { "10.0.0.1/7", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 7 },
    { "10.0.0.1/24", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24 },
    { "10.0.0.1/31", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 31 },
    { "10.0.0.1/32", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 32 },
    { "10.0.0.1/33", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/128", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/-1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/+24", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24 },
    { "10.0.0.1/024", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24 },
    { "10.0.0.1/", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/24 ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/abc", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "10.0.0.1/8/8", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { " 10.0.0.1/24", true, AddressKind.IPV4, { 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24 },
    { "10.0.0.1 /24", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "999.0.0.1/24", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "::1", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, 128 },
    { "::/0", true, AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "2001:db8::/32", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 32 },
    { "2001:db8::/64", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 64 },
    { "2001:db8::/127", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 127 },
    { "2001:db8::/128", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 128 },
    { "2001:db8::/129", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "2001:db8::/+64", true, AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 64 },
    { "2001:db8::/-1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "2001:db8::/", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "::ffff:203.0.113.0/24", true, AddressKind.IPV4, { 203, 0, 113, 0, 0, 0, 0, 0, 0, 0, 255, 255, 203, 0, 113, 0 }, 24 },
    { "::ffff:203.0.113.0/120", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "192.168.1.0/0", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "192.168.1.0/8", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8 },
    { "192.168.1.0/16", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 16 },
    { "192.168.1.0/24", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24 },
    { "192.168.1.0/32", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 32 },
    { "192.168.1.0/33", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "192.168.1.0/+8", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8 },
    { "192.168.1.0/08", true, AddressKind.IPV4, { 192, 168, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8 },
    { "192.168.1.0/-1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "192.168.1.0/", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "fd00::/0", true, AddressKind.IPV6, { 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "fd00::/64", true, AddressKind.IPV6, { 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 64 },
    { "fd00::/128", true, AddressKind.IPV6, { 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 128 },
    { "fd00::/129", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "fd00::/+64", true, AddressKind.IPV6, { 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 64 },
    { "fd00::/-1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 },
    { "fd00::/", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0 }
};

const LeanAddressesProxyMatchVec[65] LEAN_ADDRESSES_PROXY_MATCH_VECTORS =
{
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0, true },
    { AddressKind.IPV4, { 44, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 1, true },
    { AddressKind.IPV4, { 44, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 1, false },
    { AddressKind.IPV4, { 236, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 1, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 7, true },
    { AddressKind.IPV4, { 174, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 7, false },
    { AddressKind.IPV4, { 173, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 7, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8, true },
    { AddressKind.IPV4, { 173, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8, false },
    { AddressKind.IPV4, { 172, 144, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 8, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 9, true },
    { AddressKind.IPV4, { 172, 144, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 9, false },
    { AddressKind.IPV4, { 172, 80, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 9, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 15, true },
    { AddressKind.IPV4, { 172, 18, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 15, false },
    { AddressKind.IPV4, { 172, 17, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 15, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 16, true },
    { AddressKind.IPV4, { 172, 17, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 16, false },
    { AddressKind.IPV4, { 172, 16, 170, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 16, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24, true },
    { AddressKind.IPV4, { 172, 16, 43, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24, false },
    { AddressKind.IPV4, { 172, 16, 42, 227, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 24, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 25, true },
    { AddressKind.IPV4, { 172, 16, 42, 227, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 25, false },
    { AddressKind.IPV4, { 172, 16, 42, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 25, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 31, true },
    { AddressKind.IPV4, { 172, 16, 42, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 31, false },
    { AddressKind.IPV4, { 172, 16, 42, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 31, true },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 32, true },
    { AddressKind.IPV4, { 172, 16, 42, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 32, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 0, true },
    { AddressKind.IPV6, { 160, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 0, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 1, true },
    { AddressKind.IPV6, { 160, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 1, false },
    { AddressKind.IPV6, { 96, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 1, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 7, true },
    { AddressKind.IPV6, { 34, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 7, false },
    { AddressKind.IPV6, { 33, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 7, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 8, true },
    { AddressKind.IPV6, { 33, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 8, false },
    { AddressKind.IPV6, { 32, 129, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 8, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 9, true },
    { AddressKind.IPV6, { 32, 129, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 9, false },
    { AddressKind.IPV6, { 32, 65, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 9, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 32, true },
    { AddressKind.IPV6, { 32, 1, 13, 185, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 32, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 42, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 32, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 63, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 223, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 63, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 220, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 63, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 64, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 220, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 64, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 146, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 64, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 65, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 146, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 65, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 82, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 65, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 127, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 242 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 127, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 241 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 127, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 128, true },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 241 }, AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 128, false },
    { AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV6, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0, false },
    { AddressKind.IPV6, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, AddressKind.IPV4, { 32, 1, 13, 184, 170, 187, 204, 221, 18, 52, 86, 120, 154, 188, 222, 240 }, 0, false },
    { AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, AddressKind.IPV4, { 172, 16, 42, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0, false }
};

const LeanAddressesParseVec[102] LEAN_ADDRESSES_XFF_VECTORS =
{
    { "", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "   ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ",", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ",,", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " , \x09 , ", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "127.0.0.1, ::1, fe80::1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.1.1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.1.1, 10.0.0.1", true, AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 100.64.0.1, 172.16.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, garbage, 192.168.1.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { " 203.0.113.9, 1.1.1.1 , 10.0.0.1 ", true, AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.1.1, \x09 2001:4860:4860::8888 \x09, fc00::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 136, 136 } },
    { "::ffff:8.8.8.8, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 255, 255, 8, 8, 8, 8 } },
    { "1.1.1.1, ::ffff:10.0.0.1", true, AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "1.1.1.1, 2001:db8::1", true, AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { ", , 8.8.4.4 , , ", true, AddressKind.IPV4, { 8, 8, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "198.51.100.1, 224.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "999.999.999.999, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 1.1.1.1 ,", true, AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, \x0a1.1.1.1", true, AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 8.8.8.8, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 8.8.8.8, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 8.8.8.8, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, 8.8.8.8, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 10.0.0.1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 10.0.0.1, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 10.0.0.1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, 10.0.0.1, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 2001:4860::1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, 2001:4860::1, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, 2001:4860::1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, 2001:4860::1, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, bad, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, bad, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "8.8.8.8, bad, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "8.8.8.8, bad, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 8.8.8.8, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 8.8.8.8, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 8.8.8.8, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, 8.8.8.8, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 10.0.0.1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 10.0.0.1, 10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 10.0.0.1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, 10.0.0.1, bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 2001:4860::1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, 2001:4860::1, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, 2001:4860::1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, 2001:4860::1, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, bad, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, bad, 10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "10.0.0.1, bad, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "10.0.0.1, bad, bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 8.8.8.8, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 8.8.8.8, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 8.8.8.8, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 8.8.8.8, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 10.0.0.1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 10.0.0.1, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 10.0.0.1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 10.0.0.1, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 2001:4860::1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, 2001:4860::1, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 2001:4860::1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, 2001:4860::1, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, bad, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "2001:4860::1, bad, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, bad, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "2001:4860::1, bad, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, 8.8.8.8, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 8.8.8.8, 10.0.0.1", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 8.8.8.8, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, 8.8.8.8, bad", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 10.0.0.1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 10.0.0.1, 10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 10.0.0.1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, 10.0.0.1, bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 2001:4860::1, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, 2001:4860::1, 10.0.0.1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, 2001:4860::1, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, 2001:4860::1, bad", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, bad, 8.8.8.8", true, AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, bad, 10.0.0.1", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { "bad, bad, 2001:4860::1", true, AddressKind.IPV6, { 32, 1, 72, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 } },
    { "bad, bad, bad", false, AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } }
};

const LeanAddressesRenderVec[9] LEAN_ADDRESSES_RENDER_VECTORS =
{
    { AddressKind.EMPTY, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, false, "" },
    { AddressKind.IPV4, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true, "0.0.0.0" },
    { AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true, "127.0.0.1" },
    { AddressKind.IPV4, { 203, 0, 113, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true, "203.0.113.9" },
    { AddressKind.IPV4, { 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true, "255.255.255.255" },
    { AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, true, "0:0:0:0:0:0:0:0" },
    { AddressKind.IPV6, { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true, "0:0:0:0:0:0:0:1" },
    { AddressKind.IPV6, { 32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 }, true, "2001:db8:0:0:0:0:0:1" },
    { AddressKind.IPV6, { 255, 255, 0, 1, 171, 205, 18, 52, 0, 15, 1, 0, 0, 0, 0, 255 }, true, "ffff:1:abcd:1234:f:100:0:ff" }
};

const LeanAddressesPeerMayNameVec[10] LEAN_ADDRESSES_PEER_MAY_NAME_VECTORS =
{
    { "", "127.0.0.1", true },
    { "", "::1", true },
    { "", "10.0.0.1", true },
    { "", "8.8.8.8", false },
    { "", "bad", false },
    { "10.0.0.0/8", "10.20.30.40", true },
    { "10.0.0.0/8", "127.0.0.1", false },
    { "10.0.0.0/8", "8.8.8.8", false },
    { "2001:db8::/32", "2001:db8::1", true },
    { "2001:db8::/32", "2001:db9::1", false }
};

const LeanAddressesCallerVec[9] LEAN_ADDRESSES_CALLER_VECTORS =
{
    { true, false, "", "8.8.8.8", "CF-Connecting-IP", "1.1.1.1", "X-Forwarded-For", "9.9.9.9", AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "", "8.8.8.8", "CF-Connecting-IP", "1.1.1.1", "X-Forwarded-For", "9.9.9.9", AddressKind.IPV4, { 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "X-Forwarded-For", "9.9.9.9", AddressKind.IPV4, { 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "CF-Connecting-IP", "8.8.8.8", AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "", "127.0.0.1", "CF-Connecting-IP", "10.0.0.1", "X-Forwarded-For", "9.9.9.9", AddressKind.IPV4, { 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "", "127.0.0.1", "X-Forwarded-For", "1.1.1.1", "X-Forwarded-For", "8.8.4.4, 10.0.0.2", AddressKind.IPV4, { 8, 8, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "10.0.0.0/8", "10.0.0.5", "CF-Connecting-IP", "1.1.1.1", "CF-Connecting-IP", "9.9.9.9", AddressKind.IPV4, { 10, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { true, true, "10.0.0.0/8", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "", "", AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } },
    { false, true, "", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "", "", AddressKind.IPV4, { 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 } }
};

fn void test_lean_addresses_ipv4_parse() @test
{
    foreach (idx, v : LEAN_ADDRESSES_IPV4_VECTORS)
    {
        AddressKey? actual = parse_the_ipv4_text_into_the_key(v.input);
        if (v.expected_ok)
        {
            if (try actual_key = actual)
            {
                test::@check(actual_key.kind == v.expected_kind, "ipv4_parse kind mismatch at vector %d", (int)idx);
                foreach (b_idx, eb : v.expected_bytes)
                {
                    test::@check(actual_key.address_bytes[b_idx] == eb, "ipv4_parse byte mismatch at vector %d", (int)idx);
                }
            }
            else
            {
                test::@check(false, "ipv4_parse expected ok at vector %d", (int)idx);
            }
        }
        else
        {
            if (try actual)
            {
                test::@check(false, "ipv4_parse expected error at vector %d", (int)idx);
            }
        }
    }
}

fn void test_lean_addresses_ipv6_parse() @test
{
    foreach (idx, v : LEAN_ADDRESSES_IPV6_VECTORS)
    {
        AddressKey? actual = parse_the_ipv6_text_into_the_key(v.input);
        if (v.expected_ok)
        {
            if (try actual_key = actual)
            {
                test::@check(actual_key.kind == v.expected_kind, "ipv6_parse kind mismatch at vector %d", (int)idx);
                foreach (b_idx, eb : v.expected_bytes)
                {
                    test::@check(actual_key.address_bytes[b_idx] == eb, "ipv6_parse byte mismatch at vector %d", (int)idx);
                }
            }
            else
            {
                test::@check(false, "ipv6_parse expected ok at vector %d", (int)idx);
            }
        }
        else
        {
            if (try actual)
            {
                test::@check(false, "ipv6_parse expected error at vector %d", (int)idx);
            }
        }
    }
}

fn void test_lean_addresses_parse_address() @test
{
    foreach (idx, v : LEAN_ADDRESSES_PARSE_ADDR_VECTORS)
    {
        AddressKey? actual = parse_the_address(v.input);
        if (v.expected_ok)
        {
            if (try actual_key = actual)
            {
                test::@check(actual_key.kind == v.expected_kind, "parse_address kind mismatch at vector %d", (int)idx);
                foreach (b_idx, eb : v.expected_bytes)
                {
                    test::@check(actual_key.address_bytes[b_idx] == eb, "parse_address byte mismatch at vector %d", (int)idx);
                }
            }
            else
            {
                test::@check(false, "parse_address expected ok at vector %d", (int)idx);
            }
        }
        else
        {
            if (try actual)
            {
                test::@check(false, "parse_address expected error at vector %d", (int)idx);
            }
        }
    }
}

fn void test_lean_addresses_public_unicast() @test
{
    foreach (idx, v : LEAN_ADDRESSES_PUBLIC_VECTORS)
    {
        AddressKey key = {
            .address_bytes = v.address_bytes,
            .kind = v.kind,
        };
        bool actual = check_if_the_address_is_public_unicast(&key);
        test::@check(actual == v.expected_public, "public_unicast mismatch at vector %d", (int)idx);
    }
}

fn void test_lean_addresses_bucket_key() @test
{
    foreach (idx, v : LEAN_ADDRESSES_BUCKET_VECTORS)
    {
        AddressKey caller = {
            .address_bytes = v.caller_bytes,
            .kind = v.caller_kind,
        };
        AddressKey actual;
        build_the_bucket_key(&caller, &actual);
        test::@check(actual.kind == v.expected_kind, "bucket_key kind mismatch at vector %d", (int)idx);
        foreach (b_idx, eb : v.expected_bytes)
        {
            test::@check(actual.address_bytes[b_idx] == eb, "bucket_key byte mismatch at vector %d", (int)idx);
        }
    }
}

fn void test_lean_addresses_proxy_parse() @test
{
    foreach (idx, v : LEAN_ADDRESSES_PROXY_PARSE_VECTORS)
    {
        the_trusted_proxy_entrys.clear();
        bool ok = read_one_trusted_proxy_entry(v.input);
        test::@check(ok == v.expected_ok, "proxy_parse ok mismatch at vector %d", (int)idx);
        if (ok)
        {
            int entry_count = 0;
            foreach (entry : the_trusted_proxy_entrys)
            {
                entry_count += 1;
                test::@check(entry.kind == v.expected_kind, "proxy_parse kind mismatch at vector %d", (int)idx);
                test::@check(entry.prefix_bit_count == v.expected_prefix_bits, "proxy_parse prefix mismatch at vector %d", (int)idx);
                foreach (b_idx, eb : v.expected_bytes)
                {
                    test::@check(entry.address_bytes[b_idx] == eb, "proxy_parse byte mismatch at vector %d", (int)idx);
                }
            }
            test::@check(entry_count == 1, "proxy_parse count mismatch at vector %d", (int)idx);
        }
    }
    the_trusted_proxy_entrys.clear();
}

fn void test_lean_addresses_proxy_match() @test
{
    foreach (idx, v : LEAN_ADDRESSES_PROXY_MATCH_VECTORS)
    {
        AddressKey addr = {
            .address_bytes = v.addr_bytes,
            .kind = v.addr_kind,
        };
        TrustedProxyEntry proxy = {
            .address_bytes = v.proxy_bytes,
            .kind = v.proxy_kind,
            .prefix_bit_count = v.prefix_bit_count,
        };
        bool actual = check_if_the_address_is_under_the_proxy_entry(&addr, &proxy);
        test::@check(actual == v.expected_match, "proxy_match mismatch at vector %d", (int)idx);
    }
}

fn void test_lean_addresses_xff_rightmost_public() @test
{
    foreach (idx, v : LEAN_ADDRESSES_XFF_VECTORS)
    {
        AddressKey? actual = get_the_rightmost_public_address_from_the_forwardeds(v.input);
        if (v.expected_ok)
        {
            if (try actual_key = actual)
            {
                test::@check(actual_key.kind == v.expected_kind, "xff_rightmost_public kind mismatch at vector %d", (int)idx);
                foreach (b_idx, eb : v.expected_bytes)
                {
                    test::@check(actual_key.address_bytes[b_idx] == eb, "xff_rightmost_public byte mismatch at vector %d", (int)idx);
                }
            }
            else
            {
                test::@check(false, "xff_rightmost_public expected ok at vector %d", (int)idx);
            }
        }
        else
        {
            if (try actual)
            {
                test::@check(false, "xff_rightmost_public expected error at vector %d", (int)idx);
            }
        }
    }
}

fn void test_lean_addresses_render_key() @test
{
    @pool()
    {
        foreach (idx, v : LEAN_ADDRESSES_RENDER_VECTORS)
        {
            AddressKey key = {
                .address_bytes = v.address_bytes,
                .kind = v.kind,
            };
            String? rendered = render_the_address_key(tmem, &key);
            if (v.expected_ok)
            {
                if (try actual_text = rendered)
                {
                    test::@check(actual_text == v.expected_text, "render_key text mismatch at vector %d", (int)idx);
                }
                else
                {
                    test::@check(false, "render_key expected ok at vector %d", (int)idx);
                }
            }
            else
            {
                if (try rendered)
                {
                    test::@check(false, "render_key expected error at vector %d", (int)idx);
                }
            }
        }
    };
}

fn void test_lean_addresses_peer_may_name() @test
{
    foreach (idx, v : LEAN_ADDRESSES_PEER_MAY_NAME_VECTORS)
    {
        the_trusted_proxy_entrys.clear();
        if (v.proxy_text.len > 0)
        {
            test::@check(read_one_trusted_proxy_entry(v.proxy_text), "peer_may_name setup proxy parse at vector %d", (int)idx);
        }
        bool actual = check_if_the_peer_may_name_the_caller(v.peer_text);
        test::@check(actual == v.expected_allowed, "peer_may_name mismatch at vector %d", (int)idx);
    }
    the_trusted_proxy_entrys.clear();
}

fn void test_lean_addresses_caller_address() @test
{
    foreach (idx, v : LEAN_ADDRESSES_CALLER_VECTORS)
    {
        the_trusted_proxy_entrys.clear();
        if (v.proxy_text.len > 0)
        {
            test::@check(read_one_trusted_proxy_entry(v.proxy_text), "caller setup proxy parse at vector %d", (int)idx);
        }
        HeaderPair[2] pairs;
        int pair_count = 0;
        if (v.h1_name.len > 0)
        {
            pairs[pair_count] = { .name = v.h1_name, .header_value = v.h1_value };
            pair_count += 1;
        }
        if (v.h2_name.len > 0)
        {
            pairs[pair_count] = { .name = v.h2_name, .header_value = v.h2_value };
            pair_count += 1;
        }
        Request request = { .header_pairs = pairs[:pair_count] };
        Request* req_ptr = null;
        if (v.has_request)
        {
            req_ptr = &request;
        }
        AddressKey actual = find_the_caller_address(v.trust_proxy, req_ptr, v.peer_text);
        test::@check(actual.kind == v.expected_kind, "caller kind mismatch at vector %d", (int)idx);
        foreach (b_idx, eb : v.expected_bytes)
        {
            test::@check(actual.address_bytes[b_idx] == eb, "caller byte mismatch at vector %d", (int)idx);
        }
    }
    the_trusted_proxy_entrys.clear();
}

