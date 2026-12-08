module foundation::http;


import std::core::ascii;
import std::core::dstring;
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
const long STATIC_MAXIMUM_FILE_BYTE_COUNT = 64 * 1024 * 1024;
const sz STATIC_READ_BLOCK_BYTE_COUNT = 64 * 1024;

const String STATIC_CACHE_CONTROL_IMMUTABLE_TEXT = "public, max-age=31536000, immutable";
const String STATIC_CACHE_CONTROL_MISS_TEXT = "public, max-age=60";

const AsciiCharset STATIC_OWS_SET = ascii::@create_set(" \t");

const String STATIC_PHOTO_MISS_SUBJECT_TEXT = "photo";


alias StaticHeaderWriteFn = fn void(HttpResponse* response, String name, String value);
alias StaticBodyAppendFn = fn bool(HttpResponse* response, String bytes);
alias StaticStatusWriteFn = fn void(HttpResponse* response, int status);
alias StaticBodyClearFn = fn void(HttpResponse* response);
alias StaticMissEnvelopeFn = fn void(HttpResponse* response, String frozen_subject);

struct StaticFileResponseSeam
{
    StaticHeaderWriteFn write_the_header;
    StaticBodyAppendFn append_the_body_bytes;
    StaticStatusWriteFn write_the_status;
    StaticBodyClearFn clear_the_body;
    StaticMissEnvelopeFn write_the_photo_miss_envelope;
}


fn bool check_if_the_path_is_safe_to_serve(String relative_path) @private
{
    foreach (char current_byte : relative_path)
    {
        if (current_byte.is_cntrl() || current_byte == '%' || current_byte == '\\')
        {
            return false;
        }
    }
    return true;
}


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

fn String? build_the_photo_file_path(StaticFiles* static_files, Request* request) @private
{
    String target_path = request.target_path;
    sz root_byte_count = static_files.photo_root.len;
    if (root_byte_count == 0)
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    sz relative_path_byte_index = HTTP_PHOTOS_PATH_PREFIX_TEXT.len;
    if (relative_path_byte_index >= target_path.len)
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    String relative_path = target_path[relative_path_byte_index..];
    if (relative_path.len == 0)
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    if (!check_if_the_path_is_safe_to_serve(relative_path))
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    if (root_byte_count + 1 + relative_path.len + 4 > STATIC_MAXIMUM_PATH_BYTE_COUNT)
    {
        return STATIC_PHOTO_PATH_REFUSED~;
    }
    DString path_builder = dstring::temp();
    path_builder.appendf("%s", static_files.photo_root);
    if (static_files.photo_root[root_byte_count - 1] != '/')
    {
        path_builder.appendf("/");
    }
    sz written_segment_count = 0;
    Splitter segment_splitter = relative_path.tokenize_all("/");
    while (try String segment = segment_splitter.next())
    {
        if (segment.len == 0 || segment == "..")
        {
            return STATIC_PHOTO_PATH_REFUSED~;
        }
        if (written_segment_count > 0)
        {
            path_builder.appendf("/");
        }
        path_builder.appendf("%s", segment);
        written_segment_count = written_segment_count + 1;
    }
    return path_builder.str_view();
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

fn bool check_if_the_encoding_is_accepted(String accepted_encoding, String encoding_name) @private
{
    if (accepted_encoding.len == 0)
    {
        return false;
    }
    foreach (String entry : accepted_encoding.tsplit(","))
    {
        String[] entry_parts = entry.tsplit(";");
        String candidate_encoding = entry_parts[0].trim_charset(STATIC_OWS_SET);
        if (candidate_encoding.len != encoding_name.len || candidate_encoding.compare_to_ignore_case(encoding_name) != 0)
        {
            continue;
        }
        foreach (String parameter_part : entry_parts[1..])
        {
            String parameter = parameter_part.trim_charset(STATIC_OWS_SET);
            if (!parameter.starts_with("q="))
            {
                continue;
            }
            if (try double q_value = parameter[2..].to_double())
            {
                return q_value > 0.0;
            }
            return false;
        }
        return true;
    }
    return false;
}

fn File? open_the_guarded_photo_file(String photo_path) @private
{
    if (path::is_link((Path)photo_path) || !file::is_file(photo_path))
    {
        return io::FILE_NOT_FOUND~;
    }
    return file::open(photo_path, "rb");
}

fn File? open_the_best_variant(String original_path, String accepted_encoding, String* out_encodings) @private
{
    if (check_if_the_encoding_is_accepted(accepted_encoding, "br"))
    {
        File? twin_file = open_the_guarded_photo_file(string::tformat("%s%s", original_path, ".br"));
        if (try twin_file)
        {
            *out_encodings = "br";
            return twin_file;
        }
    }
    if (check_if_the_encoding_is_accepted(accepted_encoding, "gzip"))
    {
        File? twin_file = open_the_guarded_photo_file(string::tformat("%s%s", original_path, ".gz"));
        if (try twin_file)
        {
            *out_encodings = "gzip";
            return twin_file;
        }
    }
    *out_encodings = "";
    return open_the_guarded_photo_file(original_path);
}

fn bool copy_the_file_into_the_response(File* photo_file, HttpResponse* response, StaticFileResponseSeam seam) @private
{
    if (try file_size = photo_file.size())
    {
        if (file_size > STATIC_MAXIMUM_FILE_BYTE_COUNT)
        {
            return false;
        }
    }
    else
    {
        return false;
    }
    if (seam.append_the_body_bytes == null)
    {
        return false;
    }
    char[STATIC_READ_BLOCK_BYTE_COUNT] read_block_bytes;
    while (true)
    {
        sz read_byte_count;
        if (try count = photo_file.read(read_block_bytes[..]))
        {
            read_byte_count = count;
        }
        else
        {
            return false;
        }
        if (read_byte_count == 0)
        {
            return true;
        }
        if (!seam.append_the_body_bytes(response, (String)read_block_bytes[:read_byte_count]))
        {
            return false;
        }
    }
}

fn void write_the_photo_miss_response(HttpResponse* response, StaticFileResponseSeam seam) @private
{
    if (seam.write_the_header != null)
    {
        seam.write_the_header(response, "cache-control", STATIC_CACHE_CONTROL_MISS_TEXT);
    }
    if (seam.write_the_photo_miss_envelope != null)
    {
        seam.write_the_photo_miss_envelope(response, STATIC_PHOTO_MISS_SUBJECT_TEXT);
    }
}

fn bool serve_the_static_file(StaticFiles* static_files, Request* request, HttpResponse* response, StaticFileResponseSeam seam)
{
    if (static_files == null || request == null || response == null)
    {
        return false;
    }
    String photo_file_path;
    if (try path = build_the_photo_file_path(static_files, request))
    {
        photo_file_path = path;
    }
    else
    {
        write_the_photo_miss_response(response, seam);
        return false;
    }
    String served_encoding = "";
    File photo_file;
    if (try opened = open_the_best_variant(photo_file_path, get_the_header(request, "accept-encoding"), &served_encoding))
    {
        photo_file = opened;
    }
    else
    {
        write_the_photo_miss_response(response, seam);
        return false;
    }
    bool was_copied = copy_the_file_into_the_response(&photo_file, response, seam);
    (void)photo_file.close();
    if (!was_copied)
    {
        if (seam.clear_the_body != null)
        {
            seam.clear_the_body(response);
        }
        write_the_photo_miss_response(response, seam);
        return false;
    }
    if (seam.write_the_header != null)
    {
        seam.write_the_header(response, "cache-control", STATIC_CACHE_CONTROL_IMMUTABLE_TEXT);
        seam.write_the_header(response, "content-type", find_the_photo_content_type(photo_file_path));
        if (served_encoding.len > 0)
        {
            seam.write_the_header(response, "content-encoding", served_encoding);
            seam.write_the_header(response, "vary", "accept-encoding");
        }
    }
    if (seam.write_the_status != null)
    {
        seam.write_the_status(response, 200);
    }
    return true;
}
