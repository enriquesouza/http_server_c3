module foundation::http;

import std::core::string;
import std::os::env;

fn String read_the_caller_text_with_the_edge_header(bool trusts_the_forwarded_name, String peer_address, String edge_address)
{
	HeaderPair[1] header_pair_list = { { .name = "cf-connecting-ip", .header_value = edge_address } };
	Request request = {
		.method = "GET",
		.target_path = "/v1/items",
		.http_version = HttpVersion.HTTP_1_1,
		.header_pairs = header_pair_list[:1],
		.peer_address = peer_address,
		.trusts_the_forwarded_name = trusts_the_forwarded_name,
	};
	return read_the_caller_address_of_the_request(&request);
}

fn String read_the_caller_text_without_a_forwarded_name(bool trusts_the_forwarded_name, String peer_address)
{
	Request request = {
		.method = "GET",
		.target_path = "/v1/items",
		.http_version = HttpVersion.HTTP_1_1,
		.peer_address = peer_address,
		.trusts_the_forwarded_name = trusts_the_forwarded_name,
	};
	return read_the_caller_address_of_the_request(&request);
}

fn void theCallerAddressTextFollowsTheTrustedProxyList() @test
{
	env::set_var("HTTP_SERVER_TRUSTED_PROXIES", "203.0.113.7");
	read_the_trusted_proxy_list_from_the_environment(true);
	String trusted_text = read_the_caller_text_with_the_edge_header(true, "203.0.113.7", "8.8.4.9");
	assert(trusted_text == "8.8.4.9", "a trusted proxy may name the caller");
	String forged_text = read_the_caller_text_with_the_edge_header(true, "203.0.113.8", "8.8.4.9");
	assert(forged_text == "203.0.113.8", "an untrusted peer cannot name the caller");
	String private_text = read_the_caller_text_with_the_edge_header(true, "203.0.113.7", "10.0.0.9");
	assert(private_text == "203.0.113.7", "a private address in the forwarded name is refused");
	String plain_text = read_the_caller_text_with_the_edge_header(false, "203.0.113.7", "8.8.4.9");
	assert(plain_text == "203.0.113.7", "a request that does not trust proxies answers the peer");
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(true);
	String empty_list_text = read_the_caller_text_with_the_edge_header(true, "8.8.8.8", "1.1.1.1");
	assert(empty_list_text == "8.8.8.8", "an empty proxy list never lets a public peer name the caller");
	String loopback_text = read_the_caller_text_with_the_edge_header(true, "127.0.0.1", "1.1.1.1");
	assert(loopback_text == "1.1.1.1", "an empty proxy list keeps the loopback posture");
	String bare_text = read_the_caller_address_of_the_request(null);
	assert(bare_text == "", "no request answers the empty bucket");
	String six_text = read_the_caller_text_without_a_forwarded_name(false, "2001:db8::1");
	assert(six_text == "2001:db8:0:0:0:0:0:1", "an ipv6 peer answers in a text the address parser reads back");
	String name_text = read_the_caller_text_without_a_forwarded_name(false, "not-an-address");
	assert(name_text == "", "a peer that is not an address answers the empty bucket");
	env::clear_var("HTTP_SERVER_TRUSTED_PROXIES");
	read_the_trusted_proxy_list_from_the_environment(false);
}
