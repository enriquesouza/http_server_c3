module foundation::http;


import std::core::mem;
import std::core::string;
import std::io;
import std::io::file;
import std::io::path;

excuse
{
    STATIC_PHOTO_PATH_REFUSED,
}


const String HTTP_PHOTOS_PATH_PREFIX_TEXT = "/fotos/";

const sz STATIC_MAXIMUM_PATH_BYTE_COUNT = 1024;
const long STATIC_MAXIMUM_FILE_BYTE_COUNT = 16 * 1024 * 1024;
const sz STATIC_READ_BLOCK_BYTE_COUNT = 64 * 1024;

const String STATIC_CACHE_CONTROL_IMMUTABLE_TEXT = "public, max-age=31536000, immutable";
const String STATIC_CACHE_CONTROL_MISS_TEXT = "public, max-age=60";

const String STATIC_PHOTO_MISS_SUBJECT_TEXT = "photo";


struct StaticFiles
{
    String photo_root;
}

fn StaticFiles* create_the_static_files(String photo_root)
{
    if (photo_root.len == 0)
    {
        return null;
    }
    StaticFiles* static_files = mem::new(StaticFiles);
    static_files.photo_root = photo_root.copy(mem);
    return static_files;
}

fn void dispose_the_static_files(StaticFiles* static_files)
{
    if (static_files == null)
    {
        return;
    }
    static_files.photo_root.free(mem);
    mem::free(static_files);
}

fn bool check_if_the_segment_is_safe_to_serve(String segment) @private
{
    if (segment.len == 0 || segment[0] == '.')
    {
        return false;
    }
    foreach (segment_byte : segment)
    {
        if (segment_byte.is_cntrl() || segment_byte == '%' || segment_byte == '\\')
        {
            return false;
        }
    }
    return true;
}

fn String? build_the_photo_file_path(StaticFiles* static_files, String target_path) @private
{
    if (!target_path.starts_with(HTTP_PHOTOS_PATH_PREFIX_TEXT))
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    String relative_path = target_path[HTTP_PHOTOS_PATH_PREFIX_TEXT.len..];
    if (relative_path.len == 0 || static_files.photo_root.len + 1 + relative_path.len + 4 > STATIC_MAXIMUM_PATH_BYTE_COUNT)
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    foreach (segment : relative_path.tsplit("/"))
    {
        if (!check_if_the_segment_is_safe_to_serve(segment))
        {
            return STATIC_PHOTO_PATH_REFUSED~;
        }
    }
    return string::tformat("%s/%s", static_files.photo_root.trim_right("/"), relative_path);
}

fn String find_the_photo_content_type(String photo_path) @private
{
    if (photo_path.ends_with(".jpg") || photo_path.ends_with(".jpeg"))
    {
        return "image/jpeg";
    }
    if (photo_path.ends_with(".png"))
    {
        return "image/png";
    }
    if (photo_path.ends_with(".webp"))
    {
        return "image/webp";
    }
    if (photo_path.ends_with(".gif"))
    {
        return "image/gif";
    }
    if (photo_path.ends_with(".avif"))
    {
        return "image/avif";
    }
    if (photo_path.ends_with(".svg"))
    {
        return "image/svg+xml";
    }
    return "application/octet-stream";
}

fn File? open_the_guarded_photo_file(String photo_path) @private
{
    if (path::is_link((Path)photo_path) || !file::is_file(photo_path))
    {
        return io::FILE_NOT_FOUND~;
    }
    return file::open(photo_path, "rb");
}

fn File? open_the_best_variant(String original_path, String accepted_encoding, String* out_encoding) @private
{
    *out_encoding = "";
    if (check_if_the_accepted_encoding_wants_the_coding(accepted_encoding, "br"))
    {
        if (try twin_file = open_the_guarded_photo_file(string::tformat("%s.br", original_path)))
        {
            *out_encoding = "br";
            return twin_file;
        }
    }
    if (check_if_the_accepted_encoding_wants_the_coding(accepted_encoding, "gzip"))
    {
        if (try twin_file = open_the_guarded_photo_file(string::tformat("%s.gz", original_path)))
        {
            *out_encoding = "gzip";
            return twin_file;
        }
    }
    return open_the_guarded_photo_file(original_path);
}

fn bool copy_the_file_into_the_response(File* photo_file, HttpResponse* response) @private
{
    long? file_size = photo_file.size();
    if (catch file_size)
    {
        return false;
    }
    if (file_size > STATIC_MAXIMUM_FILE_BYTE_COUNT)
    {
        return false;
    }
    long remaining = STATIC_MAXIMUM_FILE_BYTE_COUNT - (long)response.body_buffer.len();
    if (remaining < 0)
    {
        return false;
    }
    LimitReader limit_reader;
    limit_reader.init(photo_file, remaining + 1);
    char[STATIC_READ_BLOCK_BYTE_COUNT] read_block_bytes;
    long? copied = io::copy_to(&limit_reader, &response.body_buffer, read_block_bytes[..]);
    if (catch copied)
    {
        return false;
    }
    return copied <= remaining;
}

fn void write_the_photo_miss_response(HttpResponse* response) @private
{
    write_the_header_to_the_response(response, "cache-control", STATIC_CACHE_CONTROL_MISS_TEXT);
    write_the_not_found_error_to_the_response(response, STATIC_PHOTO_MISS_SUBJECT_TEXT);
}

fn void serve_the_static_file(StaticFiles* static_files, Request* request, HttpResponse* response)
{
    if (request == null || response == null)
    {
        return;
    }
    if (static_files == null)
    {
        write_the_photo_miss_response(response);
        return;
    }
    String? photo_file_path = build_the_photo_file_path(static_files, request.target_path);
    if (catch photo_file_path)
    {
        write_the_photo_miss_response(response);
        return;
    }
    String served_encoding = "";
    File? photo_file = open_the_best_variant(photo_file_path, get_the_header(request, "accept-encoding"), &served_encoding);
    if (catch photo_file)
    {
        write_the_photo_miss_response(response);
        return;
    }
    clear_the_body_of_the_response(response);
    bool was_copied = copy_the_file_into_the_response(&photo_file, response);
    (void)photo_file.close();
    if (!was_copied)
    {
        clear_the_body_of_the_response(response);
        write_the_photo_miss_response(response);
        return;
    }
    response.status = HTTP_STATUS_OK;
    write_the_header_to_the_response(response, "cache-control", STATIC_CACHE_CONTROL_IMMUTABLE_TEXT);
    write_the_header_to_the_response(response, "content-type", find_the_photo_content_type(photo_file_path));
    if (served_encoding.len > 0)
    {
        write_the_header_to_the_response(response, "content-encoding", served_encoding);
        write_the_header_to_the_response(response, "vary", "accept-encoding");
    }
}
