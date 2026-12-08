module foundation::http;

import sql;


struct ApplicationState
{
    sql::Pool* connection_pool;
    String database_url;
    RateLimiter* authentication_rate_limiter;
    RateLimiter* api_rate_limiter;
    StaticFiles* static_files;
}

struct RateLimiter
{
    PermitTable permit_table;
}
