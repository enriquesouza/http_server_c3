module foundation::http;


import std::collections::maybe;
import std::math;


fn long keep_the_result_limit_within_range(Maybe{long} requested_limit, long default_limit, long maximum_limit)
{
	long ceiling_limit = math::max(maximum_limit, 1L);
	long chosen_limit  = requested_limit.get() ?? default_limit;
	return math::clamp(chosen_limit, 1L, ceiling_limit);
}

fn bool check_if_there_are_more_results(long fetched_count, long limit)
{
	return fetched_count > limit;
}
