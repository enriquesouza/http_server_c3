module foundation::http;


import std::collections::list;
import std::core::array;
import std::core::mem;

const int ROUTER_MAXIMUM_ROUTE_COUNT     = 192;
const int ROUTER_MAXIMUM_ALLOWED_METHODS = 8;

alias RouteHandler = fn void(Request* request, HttpResponse* response);

enum RouteMatchKind : int
{
	FOUND,
	METHOD_NOT_ALLOWED,
	NOT_FOUND,
}

struct RouteMatch
{
	RouteMatchKind kind;
	RouteHandler handler_function;
	RateLimiter* rate_limiter;
	long* path_number;
	int* path_number_parse_failure_parameter_index;
	String* path_number_parse_failure_segment;
	String[ROUTER_MAXIMUM_ALLOWED_METHODS] allowed_methods;
	int allowed_method_count;
}

struct RouteRow
{
	String method;
	String pattern;
	RouteHandler handler_function;
	RateLimiter* rate_limiter;
	String[REQUEST_MAXIMUM_PATH_PART_COUNT] pattern_segments;
	int pattern_segment_count;
	int pattern_literal_segment_count;
}

struct Router
{
	int route_count;
	RouteRow[ROUTER_MAXIMUM_ROUTE_COUNT] route_rows;
	List{any} provided_states;
}

fn Router* create_the_router()
{
	Router* router = mem::new(Router);
	router.route_count = 0;
	router.provided_states.init(mem);
	return router;
}

fn void dispose_the_router(Router* router)
{
	if (router == null)
	{
		return;
	}
	foreach (&route_row : router.route_rows[:router.route_count])
	{
		route_row.method.free(mem);
		route_row.pattern.free(mem);
	}
	if (router.provided_states.is_initialized())
	{
		router.provided_states.free();
	}
	mem::free(router);
}

fn void Router.provide(&self, any dependency)
{
	if (dependency.ptr == null)
	{
		return;
	}
	if (!self.provided_states.is_initialized())
	{
		self.provided_states.init(mem);
	}
	foreach (&entry : self.provided_states.array_view())
	{
		if (entry.type == dependency.type)
		{
			*entry = dependency;
			return;
		}
	}
	self.provided_states.push(dependency);
}

fn void provide_on_the_router(Router* router, any dependency)
{
	if (router == null)
	{
		return;
	}
	router.provide(dependency);
}

fn bool read_the_number_segment(String segment, long* out_number) @private
{
	if (try parsed = read_the_whole_number_from_the_text_span(segment))
	{
		*out_number = parsed;
		return true;
	}
	return false;
}

fn bool check_if_the_segment_is_a_parameter(String segment) @private
{
	return segment.len >= 3 && segment[0] == '{' && segment[^1] == '}';
}

fn bool check_if_the_segment_matches(
	String pattern_segment,
	String path_segment,
	RouteMatch* out_match,
	int parameter_index
) @private
{
	if (path_segment.len == 0)
	{
		return false;
	}
	if (pattern_segment == "{number}")
	{
		long segment_number = 0;
		bool was_parsed     = read_the_number_segment(path_segment, &segment_number);
		if (was_parsed)
		{
			long* path_number_slot = @tclone(segment_number);
			out_match.path_number = path_number_slot;
		}
		else if (out_match.path_number_parse_failure_segment == null)
		{
			int* parameter_index_slot = @tclone(parameter_index);
			out_match.path_number_parse_failure_parameter_index = parameter_index_slot;
			String* segment_slot = @tclone(path_segment);
			out_match.path_number_parse_failure_segment = segment_slot;
		}
		return true;
	}
	if (check_if_the_segment_is_a_parameter(pattern_segment))
	{
		return true;
	}
	return pattern_segment == path_segment;
}

fn void clear_the_route_match_slots(RouteMatch* out_match) @private
{
	out_match.path_number = null;
	out_match.path_number_parse_failure_parameter_index = null;
	out_match.path_number_parse_failure_segment = null;
}

fn bool check_if_the_pattern_matches(
	RouteRow* route_row,
	String[] segments,
	int segment_count,
	RouteMatch* out_match,
	int* out_literal_segment_count
) @private
{
	if (route_row.pattern_segment_count != segment_count)
	{
		return false;
	}
	clear_the_route_match_slots(out_match);
	int parameter_index = 0;
	foreach (segment_index, path_segment : segments[:segment_count])
	{
		if (!check_if_the_segment_matches(route_row.pattern_segments[segment_index], path_segment, out_match, parameter_index))
		{
			return false;
		}
		if (check_if_the_segment_is_a_parameter(route_row.pattern_segments[segment_index]))
		{
			parameter_index = parameter_index + 1;
		}
	}
	*out_literal_segment_count = route_row.pattern_literal_segment_count;
	return true;
}

fn bool check_if_the_method_matches(RouteRow* route_row, Request* request) @private
{
	if (route_row.method == request.method)
	{
		return true;
	}
	if (request.method == "HEAD" && route_row.method == "GET")
	{
		return true;
	}
	return false;
}

fn void take_note_of_the_allowed_method(RouteMatch* out_match, String method) @private
{
	if (array::contains(out_match.allowed_methods[:out_match.allowed_method_count], method))
	{
		return;
	}
	if (out_match.allowed_method_count >= ROUTER_MAXIMUM_ALLOWED_METHODS)
	{
		return;
	}
	out_match.allowed_methods[out_match.allowed_method_count] = method;
	out_match.allowed_method_count = out_match.allowed_method_count + 1;
}

fn bool register_on_the_router(
	Router* router,
	String method,
	String pattern,
	RouteHandler handler_function,
	RateLimiter* rate_limiter
)
{
	if (router == null || router.route_count >= ROUTER_MAXIMUM_ROUTE_COUNT)
	{
		return false;
	}
	RouteRow* route_row = &router.route_rows[router.route_count];
	route_row.method = method.copy(mem);
	route_row.pattern = pattern.copy(mem);
	route_row.handler_function = handler_function;
	route_row.rate_limiter = rate_limiter;
	String[REQUEST_MAXIMUM_PATH_PART_COUNT] split_segments;
	int? split_segment_count = split_the_path_into_segments(route_row.pattern, split_segments[0..]);
	if (catch split_segment_count)
	{
		route_row.method.free(mem);
		route_row.pattern.free(mem);
		return false;
	}
	route_row.pattern_segment_count = split_segment_count;
	int literal_segment_count = 0;
	foreach (segment_index, segment : split_segments[:split_segment_count])
	{
		route_row.pattern_segments[segment_index] = segment;
		if (!check_if_the_segment_is_a_parameter(segment))
		{
			literal_segment_count = literal_segment_count + 1;
		}
	}
	route_row.pattern_literal_segment_count = literal_segment_count;
	router.route_count = router.route_count + 1;
	return true;
}

fn RouteHandler find_the_route_for_the_request(Router* router, Request* request, RouteMatch* out_match)
{
	if (router == null || request == null || out_match == null)
	{
		return null;
	}
	out_match.kind = RouteMatchKind.NOT_FOUND;
	out_match.handler_function = null;
	out_match.rate_limiter = null;
	clear_the_route_match_slots(out_match);
	out_match.allowed_method_count = 0;
	String[] segments           =  request.path_parts[:request.path_part_count];
	int segment_count            =  request.path_part_count;
	int most_literal_segment_count = -1;
	bool did_the_path_match_some_row =  false;
	RouteRow* chosen_route_row    =  null;
	RouteMatch candidate_match   =  { .kind = RouteMatchKind.NOT_FOUND };
	foreach (&route_row : router.route_rows[:router.route_count])
	{
		if (route_row.pattern_segment_count != segment_count)
		{
			continue;
		}
		int literal_segment_count = 0;
		if (!check_if_the_pattern_matches(route_row, segments, segment_count, &candidate_match, &literal_segment_count))
		{
			continue;
		}
		did_the_path_match_some_row = true;
		if (literal_segment_count < most_literal_segment_count)
		{
			continue;
		}
		if (literal_segment_count > most_literal_segment_count)
		{
			most_literal_segment_count = literal_segment_count;
			*out_match = candidate_match;
			out_match.allowed_method_count = 0;
			chosen_route_row = null;
		}
		take_note_of_the_allowed_method(out_match, route_row.method);
		if (out_match.rate_limiter == null)
		{
			out_match.rate_limiter = route_row.rate_limiter;
		}
		if (chosen_route_row == null && check_if_the_method_matches(route_row, request))
		{
			chosen_route_row = route_row;
			out_match.path_number = candidate_match.path_number;
			out_match.path_number_parse_failure_parameter_index = candidate_match.path_number_parse_failure_parameter_index;
			out_match.path_number_parse_failure_segment = candidate_match.path_number_parse_failure_segment;
		}
	}
	if (!did_the_path_match_some_row)
	{
		return null;
	}
	if (chosen_route_row == null)
	{
		out_match.kind = RouteMatchKind.METHOD_NOT_ALLOWED;
		return null;
	}
	out_match.kind = RouteMatchKind.FOUND;
	out_match.allowed_method_count = 0;
	out_match.handler_function = chosen_route_row.handler_function;
	out_match.rate_limiter = chosen_route_row.rate_limiter;
	fill_the_route_values(request, chosen_route_row);
	request.provided_states = router.provided_states.array_view();
	return out_match.handler_function;
}

fn void fill_the_route_values(Request* request, RouteRow* route_row) @private
{
	request.route_value_count = 0;
	foreach (index, pattern_segment : route_row.pattern_segments[:route_row.pattern_segment_count])
	{
		if (check_if_the_segment_is_a_parameter(pattern_segment))
		{
			request.route_value_slots[request.route_value_count] = {
				.name = pattern_segment[1:pattern_segment.len - 2],
				.value = request.path_parts[index],
			};
			request.route_value_count = request.route_value_count + 1;
		}
	}
}


fn String? find_the_route_value(Request* request, String name) @private
{
	if (request == null)
	{
		return REQUEST_ABSENT~;
	}
	foreach (route_value : request.route_value_slots[:request.route_value_count])
	{
		if (route_value.name == name)
		{
			return route_value.value;
		}
	}
	return REQUEST_ABSENT~;
}

fn bool parse_the_route_number(Request* request, String name, String missing_name, HttpResponse* response, long* out_number)
{
	if (out_number != null)
	{
		*out_number = 0;
	}
	long* parsed = path{long*}(request, name);
	if (parsed == null)
	{
		write_the_not_found_error_to_the_response(response, missing_name);
		return false;
	}
	*out_number = *parsed;
	return true;
}