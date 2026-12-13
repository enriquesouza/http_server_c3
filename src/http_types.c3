module foundation::http;


struct RateLimiter
{
    PermitTable permit_table;
}
