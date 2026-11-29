#include "json.hpp"

#include <flint/fmpz.h>
#include <flint/fmpq.h>

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <cstring>

#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "rational.hpp"

namespace js {

Value Value::integer_text(const std::string& decimal) {
    Value v;
    v.k = Kind::Int;
    // canonical: optional '-', no leading zeros, "-0" -> "0"
    std::string s = decimal;
    bool neg = !s.empty() && s[0] == '-';
    size_t i = neg ? 1 : 0;
    while (i + 1 < s.size() && s[i] == '0') i++;
    std::string digits = s.substr(i);
    if (digits == "0") neg = false;
    v.num = (neg ? "-" : "") + digits;
    return v;
}

long long Value::as_i64() const {
    if (k != Kind::Int) throw py::TypeError("expected int");
    errno = 0;
    char* end = nullptr;
    long long x = std::strtoll(num.c_str(), &end, 10);
    if (errno == ERANGE || *end != '\0') throw py::OverflowError("int too large for 64-bit arithmetic: " + num);
    return x;
}

double Value::as_double() const {
    if (k == Kind::Float) return f;
    if (k == Kind::Bool) return b ? 1.0 : 0.0;
    if (k == Kind::Int) {
        py::Q q = py::Q::from_integer_string(num);
        return q.to_double();
    }
    throw py::TypeError("expected a number");
}

const std::string& Value::as_str() const {
    if (k != Kind::Str) throw py::TypeError("expected str");
    return s;
}

bool Value::contains(const std::string& key) const {
    if (k != Kind::Object) throw py::TypeError("not a dict");
    return std::find(keys.begin(), keys.end(), key) != keys.end();
}

const Value* Value::get(const std::string& key) const {
    if (k != Kind::Object) throw py::TypeError("not a dict");
    for (size_t i = 0; i < keys.size(); i++) if (keys[i] == key) return &vals[i];
    return nullptr;
}

const Value& Value::at(const std::string& key) const {
    const Value* p = get(key);
    if (!p) throw py::KeyError("'" + key + "'");
    return *p;
}

Value& Value::at(const std::string& key) {
    return const_cast<Value&>(static_cast<const Value*>(this)->at(key));
}

void Value::set(const std::string& key, const Value& value) {
    if (k != Kind::Object) throw py::TypeError("not a dict");
    for (size_t i = 0; i < keys.size(); i++) if (keys[i] == key) { vals[i] = value; return; }
    keys.push_back(key);
    vals.push_back(value);
}

void Value::erase(const std::string& key) {
    if (k != Kind::Object) throw py::TypeError("not a dict");
    for (size_t i = 0; i < keys.size(); i++) if (keys[i] == key) {
        keys.erase(keys.begin() + i);
        vals.erase(vals.begin() + i);
        return;
    }
    throw py::KeyError("'" + key + "'");
}

const Value& Value::at(long i) const {
    if (k != Kind::Array) throw py::TypeError("not a list");
    long n = (long)arr.size();
    if (i < 0) i += n;
    if (i < 0 || i >= n) throw py::IndexError("list index out of range");
    return arr[i];
}

Value& Value::at(long i) { return const_cast<Value&>(static_cast<const Value*>(this)->at(i)); }

size_t Value::size() const {
    if (k == Kind::Array) return arr.size();
    if (k == Kind::Object) return keys.size();
    if (k == Kind::Str) {
        size_t n = 0;  // code points
        for (unsigned char c : s) if ((c & 0xC0) != 0x80) n++;
        return n;
    }
    throw py::TypeError("object has no len()");
}

// ---------------------------------------------------------------- parser
// Mirrors CPython 3.14's _json scanner (Modules/_json.c): the same grammar, the same error
// messages and the same error positions (code points, with line and column as JSONDecodeError
// reports them). Hooks run when the object or constant is complete, as object_pairs_hook and
// parse_constant do.

namespace {

struct Parser {
    const std::string& t;
    const ParseOptions& o;
    size_t n;
    Parser(const std::string& text, const ParseOptions& opt) : t(text), o(opt), n(text.size()) {}

    // JSONDecodeError(msg, doc, pos): "msg: line L column C (char P)", P in code points.
    [[noreturn]] void fail(const std::string& what, size_t pos) const {
        size_t cp = 0, line = 1, last_newline_cp = 0;
        bool have_newline = false;
        for (size_t k = 0; k < pos && k < n; k++) {
            unsigned char c = t[k];
            if ((c & 0xC0) != 0x80) {
                if (c == '\n') { line++; last_newline_cp = cp; have_newline = true; }
                cp++;
            }
        }
        size_t col = have_newline ? cp - last_newline_cp : cp + 1;
        throw py::JSONDecodeError(what + ": line " + std::to_string(line) + " column " + std::to_string(col) + " (char " + std::to_string(cp) + ")");
    }
    [[noreturn]] void hook_fail(const std::string& message) const {
        if (o.hook_assertion) throw py::AssertionError(message);
        throw py::ValueError(message);
    }
    static bool is_ws(char c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r'; }
    static bool is_digit(char c) { return c >= '0' && c <= '9'; }
    size_t skip_ws(size_t idx) const { while (idx < n && is_ws(t[idx])) idx++; return idx; }

    static void put_utf8(std::string& out, uint32_t cp) {
        if (cp < 0x80) out.push_back((char)cp);
        else if (cp < 0x800) { out.push_back((char)(0xC0 | (cp >> 6))); out.push_back((char)(0x80 | (cp & 0x3F))); }
        else if (cp < 0x10000) {
            out.push_back((char)(0xE0 | (cp >> 12))); out.push_back((char)(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back((char)(0x80 | (cp & 0x3F)));
        } else {
            out.push_back((char)(0xF0 | (cp >> 18))); out.push_back((char)(0x80 | ((cp >> 12) & 0x3F)));
            out.push_back((char)(0x80 | ((cp >> 6) & 0x3F))); out.push_back((char)(0x80 | (cp & 0x3F)));
        }
    }
    // Four hex digits at t[from..from+4); error position err_pos.
    uint32_t hex4(size_t from, size_t err_pos) const {
        uint32_t v = 0;
        for (size_t j = from; j < from + 4; j++) {
            char c = t[j];
            v <<= 4;
            if (c >= '0' && c <= '9') v |= c - '0';
            else if (c >= 'a' && c <= 'f') v |= c - 'a' + 10;
            else if (c >= 'A' && c <= 'F') v |= c - 'A' + 10;
            else fail("Invalid \\uXXXX escape", err_pos);
        }
        return v;
    }
    // scanstring_unicode(pystr, end = index after the opening quote, strict=True). Positions are bytes
    // here; the byte just after each ASCII character is the next character in code-point terms too,
    // because every position tested below is at an ASCII boundary.
    std::string scan_string(size_t end, size_t& next_end) const {
        const size_t begin = end - 1, len = n;
        std::string out;
        while (true) {
            size_t next = end;
            char c = 0;
            for (; next < len; next++) {
                c = t[next];
                if (c == '"' || c == '\\') break;
                if ((unsigned char)c <= 0x1f) fail("Invalid control character at", next);
            }
            if (!(c == '"' || c == '\\') || next >= len) fail("Unterminated string starting at", begin);
            out.append(t, end, next - end);
            next++;
            if (c == '"') { end = next; break; }
            if (next == len) fail("Unterminated string starting at", begin);
            c = t[next];
            if (c != 'u') {
                end = next + 1;
                switch (c) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    default: fail("Invalid \\escape", end - 2);
                }
            } else {
                next++;
                end = next + 4;
                if (end >= len) fail("Invalid \\uXXXX escape", next - 1);
                uint32_t cp = hex4(next, end - 5);
                next = end;
                // Surrogate pair
                if (cp >= 0xD800 && cp <= 0xDBFF && end + 6 < len && t[next] == '\\' && t[next + 1] == 'u') {
                    end += 6;
                    uint32_t c2 = hex4(next + 2, end - 5);
                    if (c2 >= 0xDC00 && c2 <= 0xDFFF) cp = 0x10000 + ((cp - 0xD800) << 10) + (c2 - 0xDC00);
                    else end -= 6;
                }
                put_utf8(out, cp);
            }
        }
        next_end = end;
        return out;
    }
    // _match_number_unicode
    Value number(size_t start, size_t& next_idx) const {
        const size_t end_idx = n - 1;
        size_t idx = start;
        if (t[idx] == '-') {
            idx++;
            if (idx > end_idx) fail("Expecting value", start);
        }
        if (t[idx] >= '1' && t[idx] <= '9') {
            idx++;
            while (idx <= end_idx && is_digit(t[idx])) idx++;
        } else if (t[idx] == '0') {
            idx++;
        } else {
            fail("Expecting value", start);
        }
        bool is_float = false;
        if (idx < end_idx && t[idx] == '.' && is_digit(t[idx + 1])) {
            is_float = true;
            idx += 2;
            while (idx <= end_idx && is_digit(t[idx])) idx++;
        }
        if (idx < end_idx && (t[idx] == 'e' || t[idx] == 'E')) {
            size_t e_start = idx;
            idx++;
            if (idx < end_idx && (t[idx] == '-' || t[idx] == '+')) idx++;
            while (idx <= end_idx && is_digit(t[idx])) idx++;
            if (is_digit(t[idx - 1])) is_float = true;
            else idx = e_start;
        }
        next_idx = idx;
        std::string text = t.substr(start, idx - start);
        if (is_float) return Value::real(std::strtod(text.c_str(), nullptr));
        size_t digits = text.size() - (text[0] == '-' ? 1 : 0);
        if (digits > 4300)
            throw py::ValueError("Exceeds the limit (4300 digits) for integer string conversion: value has " + std::to_string(digits) +
                                 " digits; use sys.set_int_max_str_digits() to increase the limit");
        return Value::integer_text(text);
    }
    Value constant(const char* word, double value, size_t idx, size_t& next_idx) const {
        if (o.reject_constants) hook_fail(o.constant_formatter ? o.constant_formatter(word) : o.constant_message + ": " + word);
        next_idx = idx + std::strlen(word);
        return Value::real(value);
    }
    // The pairs hook of the object: duplicate keys raise, or the last value wins at the first position.
    Value make_object(std::vector<std::pair<std::string, Value>>& pairs) const {
        Value obj = Value::object();
        for (auto& kv : pairs) {
            bool seen = false;
            for (size_t j = 0; j < obj.keys.size(); j++)
                if (obj.keys[j] == kv.first) {
                    if (o.reject_duplicate_keys)
                        hook_fail(o.duplicate_formatter ? o.duplicate_formatter(kv.first) : o.duplicate_message + ": " + kv.first);
                    obj.vals[j] = kv.second;
                    seen = true;
                    break;
                }
            if (!seen) { obj.keys.push_back(kv.first); obj.vals.push_back(kv.second); }
        }
        return obj;
    }
    // scan_once_unicode
    Value scan_once(size_t idx, size_t& next_idx, int depth) const {
        if (idx >= n) fail("Expecting value", idx);
        char c = t[idx];
        if (c == '"') {
            std::string s = scan_string(idx + 1, next_idx);
            return Value::str(s);
        }
        if (c == '{' || c == '[') {
            // CPython stops by stack size (about 60,000 levels); the port stops at 10,000 and rejects.
            if (depth > 10000) throw py::RuntimeError("maximum recursion depth exceeded while decoding a JSON document");
            return c == '{' ? parse_object(idx + 1, next_idx, depth + 1) : parse_array(idx + 1, next_idx, depth + 1);
        }
        if (c == 'n' && idx + 3 < n && t.compare(idx, 4, "null") == 0) { next_idx = idx + 4; return Value(); }
        if (c == 't' && idx + 3 < n && t.compare(idx, 4, "true") == 0) { next_idx = idx + 4; return Value::boolean(true); }
        if (c == 'f' && idx + 4 < n && t.compare(idx, 5, "false") == 0) { next_idx = idx + 5; return Value::boolean(false); }
        if (c == 'N' && idx + 2 < n && t.compare(idx, 3, "NaN") == 0) return constant("NaN", std::nan(""), idx, next_idx);
        if (c == 'I' && idx + 7 < n && t.compare(idx, 8, "Infinity") == 0) return constant("Infinity", INFINITY, idx, next_idx);
        if (c == '-' && idx + 8 < n && t.compare(idx, 9, "-Infinity") == 0) return constant("-Infinity", -INFINITY, idx, next_idx);
        return number(idx, next_idx);
    }
    Value parse_object(size_t idx, size_t& next_idx, int depth) const {
        const size_t end_idx = n - 1;
        std::vector<std::pair<std::string, Value>> pairs;
        idx = skip_ws(idx);
        if (idx > end_idx || t[idx] != '}') {
            while (true) {
                if (idx > end_idx || t[idx] != '"') fail("Expecting property name enclosed in double quotes", idx);
                size_t after;
                std::string key = scan_string(idx + 1, after);
                idx = skip_ws(after);
                if (idx > end_idx || t[idx] != ':') fail("Expecting ':' delimiter", idx);
                idx = skip_ws(idx + 1);
                size_t after_value;
                Value v = scan_once(idx, after_value, depth);
                pairs.emplace_back(std::move(key), std::move(v));
                idx = skip_ws(after_value);
                if (idx <= end_idx && t[idx] == '}') break;
                if (idx > end_idx || t[idx] != ',') fail("Expecting ',' delimiter", idx);
                size_t comma_idx = idx;
                idx = skip_ws(idx + 1);
                if (idx <= end_idx && t[idx] == '}') fail("Illegal trailing comma before end of object", comma_idx);
            }
        }
        next_idx = idx + 1;
        return make_object(pairs);
    }
    Value parse_array(size_t idx, size_t& next_idx, int depth) const {
        const size_t end_idx = n - 1;
        Value arr = Value::array();
        idx = skip_ws(idx);
        if (idx > end_idx || t[idx] != ']') {
            while (true) {
                size_t after_value;
                arr.arr.push_back(scan_once(idx, after_value, depth));
                idx = skip_ws(after_value);
                if (idx <= end_idx && t[idx] == ']') break;
                if (idx > end_idx || t[idx] != ',') fail("Expecting ',' delimiter", idx);
                size_t comma_idx = idx;
                idx = skip_ws(idx + 1);
                if (idx <= end_idx && t[idx] == ']') fail("Illegal trailing comma before end of array", comma_idx);
            }
        }
        next_idx = idx + 1;
        return arr;
    }
};

// Python str.decode('utf-8', errors) for the bytes of a file: strict, or 'surrogatepass' (encoded
// surrogates accepted, as json.loads(bytes) decodes). Raises UnicodeDecodeError with CPython's text.
void check_utf8(const std::string& s, bool surrogatepass) {
    const size_t n = s.size();
    auto cont = [&](size_t k) { return ((unsigned char)s[k] & 0xC0) == 0x80; };
    auto bad = [&](size_t start, size_t end, const char* reason) {
        char buf[200];
        if (end == start + 1)
            std::snprintf(buf, sizeof buf, "'utf-8' codec can't decode byte 0x%02x in position %zu: %s", (unsigned char)s[start], start, reason);
        else
            std::snprintf(buf, sizeof buf, "'utf-8' codec can't decode bytes in position %zu-%zu: %s", start, end - 1, reason);
        throw py::UnicodeDecodeError(buf);
    };
    size_t i = 0;
    while (i < n) {
        unsigned char ch = s[i];
        if (ch < 0x80) { i++; continue; }
        if (ch < 0xC2) bad(i, i + 1, "invalid start byte");
        if (ch < 0xE0) {
            if (n - i < 2) bad(i, n, "unexpected end of data");
            if (!cont(i + 1)) bad(i, i + 1, "invalid continuation byte");
            i += 2;
            continue;
        }
        if (ch < 0xF0) {
            auto second_bad = [&](unsigned char c2) { return c2 < 0xA0 ? ch == 0xE0 : (ch == 0xED && !surrogatepass); };  // strict: encoded surrogates
            if (n - i < 3) {
                if (n - i < 2) bad(i, n, "unexpected end of data");
                unsigned char c2 = s[i + 1];
                if (!cont(i + 1) || second_bad(c2)) bad(i, i + 1, "invalid continuation byte");
                if (ch == 0xED && c2 >= 0xA0) bad(i, i + 1, "invalid continuation byte");  // surrogatepass cannot complete it
                bad(i, n, "unexpected end of data");
            }
            unsigned char c2 = s[i + 1];
            if (!cont(i + 1)) bad(i, i + 1, "invalid continuation byte");
            if (ch == 0xE0 && c2 < 0xA0) bad(i, i + 1, "invalid continuation byte");
            if (ch == 0xED && c2 >= 0xA0) {
                // An encoded surrogate: the strict decoder rejects it; the surrogatepass handler accepts a
                // complete three-byte form and otherwise re-raises that first error.
                if (!surrogatepass || !cont(i + 2)) bad(i, i + 1, "invalid continuation byte");
                i += 3;
                continue;
            }
            if (!cont(i + 2)) bad(i, i + 2, "invalid continuation byte");
            i += 3;
            continue;
        }
        if (ch < 0xF5) {
            auto second_bad = [&](unsigned char c2) { return c2 < 0x90 ? ch == 0xF0 : (ch == 0xF4 && c2 >= 0x90); };
            if (n - i < 4) {
                if (n - i < 2) bad(i, n, "unexpected end of data");
                unsigned char c2 = s[i + 1];
                if (!cont(i + 1) || second_bad(c2)) bad(i, i + 1, "invalid continuation byte");
                if (n - i < 3) bad(i, n, "unexpected end of data");
                if (!cont(i + 2)) bad(i, i + 2, "invalid continuation byte");
                bad(i, n, "unexpected end of data");
            }
            unsigned char c2 = s[i + 1];
            if (!cont(i + 1) || second_bad(c2)) bad(i, i + 1, "invalid continuation byte");
            if (!cont(i + 2)) bad(i, i + 2, "invalid continuation byte");
            if (!cont(i + 3)) bad(i, i + 3, "invalid continuation byte");
            i += 4;
            continue;
        }
        bad(i, i + 1, "invalid start byte");
    }
}

}  // namespace

// json.loads(str) on the text of a file read with read_text() or open(): strict UTF-8 first, then
// the BOM rule of json.loads, then the scanner.
Value parse(const std::string& text, const ParseOptions& opt) {
    check_utf8(text, false);
    if (text.size() >= 3 && (unsigned char)text[0] == 0xEF && (unsigned char)text[1] == 0xBB && (unsigned char)text[2] == 0xBF)
        throw py::JSONDecodeError("Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)");
    Parser p(text, opt);
    size_t idx = p.skip_ws(0), end;
    Value v = p.scan_once(idx, end, 0);
    end = p.skip_ws(end);
    if (end != text.size()) p.fail("Extra data", end);
    return v;
}

// json.loads(bytes) on read_bytes(): the encoding is detected, a UTF-8 BOM is dropped, surrogates
// encoded in UTF-8 are accepted. UTF-16 and UTF-32 texts are not supported and are rejected.
Value parse_bytes(const std::string& bytes, const ParseOptions& opt) {
    auto starts = [&](const char* p, size_t k) { return bytes.size() >= k && bytes.compare(0, k, p, k) == 0; };
    if (starts("\xFF\xFE\x00\x00", 4) || starts("\x00\x00\xFE\xFF", 4) || starts("\xFF\xFE", 2) || starts("\xFE\xFF", 2))
        throw py::ValueError("UTF-16 and UTF-32 JSON texts are not supported by the C++ port");
    if (bytes.size() >= 4 && (bytes[0] == 0 || bytes[1] == 0)) throw py::ValueError("UTF-16 and UTF-32 JSON texts are not supported by the C++ port");
    if (bytes.size() == 2 && (bytes[0] == 0 || bytes[1] == 0)) throw py::ValueError("UTF-16 and UTF-32 JSON texts are not supported by the C++ port");
    std::string text = starts("\xEF\xBB\xBF", 3) ? bytes.substr(3) : bytes;
    // utf-8-sig decodes the bytes after the BOM, so error positions count from there.
    check_utf8(text, true);
    // json.loads(bytes) skips the str BOM check: a second BOM is just an unexpected character.
    Parser p(text, opt);
    size_t idx = p.skip_ws(0), end;
    Value v = p.scan_once(idx, end, 0);
    end = p.skip_ws(end);
    if (end != text.size()) p.fail("Extra data", end);
    return v;
}

Value parse_strict_bytes(const std::string& bytes) {
    ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    return parse_bytes(bytes, o);
}

Value parse_strict(const std::string& text) {
    ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    return parse(text, o);
}

// ---------------------------------------------------------------- dumper

namespace {

void escape(std::string& out, const std::string& s) {
    out.push_back('"');
    size_t i = 0;
    while (i < s.size()) {
        unsigned char c = s[i];
        uint32_t cp;
        int len;
        if (c < 0x80) { cp = c; len = 1; }
        else if ((c & 0xE0) == 0xC0) { cp = c & 0x1F; len = 2; }
        else if ((c & 0xF0) == 0xE0) { cp = c & 0x0F; len = 3; }
        else { cp = c & 0x07; len = 4; }
        for (int j = 1; j < len && i + j < s.size(); j++) cp = (cp << 6) | (s[i + j] & 0x3F);
        i += len;
        char buf[16];
        switch (cp) {
            case '"': out += "\\\""; continue;
            case '\\': out += "\\\\"; continue;
            case '\n': out += "\\n"; continue;
            case '\r': out += "\\r"; continue;
            case '\t': out += "\\t"; continue;
            case '\b': out += "\\b"; continue;
            case '\f': out += "\\f"; continue;
            default: break;
        }
        if (cp >= 0x20 && cp <= 0x7E) { out.push_back((char)cp); continue; }
        if (cp >= 0x10000) {
            uint32_t v = cp - 0x10000;
            std::snprintf(buf, sizeof buf, "\\u%04x\\u%04x", 0xD800 | (v >> 10), 0xDC00 | (v & 0x3FF));
        } else {
            std::snprintf(buf, sizeof buf, "\\u%04x", cp);
        }
        out += buf;
    }
    out.push_back('"');
}

void dump_rec(std::string& out, const Value& v, const DumpOptions& o, int level) {
    const char* item_sep = o.compact ? "," : (o.indent >= 0 ? "," : ", ");
    const char* key_sep = o.compact ? ":" : ": ";
    auto newline = [&](int lvl) {
        if (o.indent >= 0) { out.push_back('\n'); out.append((size_t)lvl * o.indent, ' '); }
    };
    switch (v.k) {
        case Kind::Null: out += "null"; return;
        case Kind::Bool: out += v.b ? "true" : "false"; return;
        case Kind::Int: out += v.num; return;
        case Kind::Float:
            if (std::isnan(v.f) || std::isinf(v.f)) {
                if (!o.allow_nan) throw py::ValueError("Out of range float values are not JSON compliant: " + py::float_repr(v.f));
                out += std::isnan(v.f) ? "NaN" : (v.f > 0 ? "Infinity" : "-Infinity");
            } else {
                out += py::float_repr(v.f);
            }
            return;
        case Kind::Str: escape(out, v.s); return;
        case Kind::Array:
            if (v.arr.empty()) { out += "[]"; return; }
            out.push_back('[');
            for (size_t i = 0; i < v.arr.size(); i++) {
                if (i) out += item_sep;
                newline(level + 1);
                dump_rec(out, v.arr[i], o, level + 1);
            }
            newline(level);
            out.push_back(']');
            return;
        case Kind::Object: {
            if (v.keys.empty()) { out += "{}"; return; }
            std::vector<size_t> order(v.keys.size());
            for (size_t i = 0; i < order.size(); i++) order[i] = i;
            if (o.sort_keys) std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) { return v.keys[a] < v.keys[b]; });
            out.push_back('{');
            for (size_t n = 0; n < order.size(); n++) {
                if (n) out += item_sep;
                newline(level + 1);
                escape(out, v.keys[order[n]]);
                out += key_sep;
                dump_rec(out, v.vals[order[n]], o, level + 1);
            }
            newline(level);
            out.push_back('}');
            return;
        }
    }
}

}  // namespace

std::string dump(const Value& v, const DumpOptions& o) {
    std::string out;
    dump_rec(out, v, o, 0);
    return out;
}

// ---------------------------------------------------------------- Python ==

namespace {
bool numeric(const Value& v) { return v.k == Kind::Bool || v.k == Kind::Int || v.k == Kind::Float; }
}

bool equal(const Value& a, const Value& b) {
    if (numeric(a) && numeric(b)) {
        if (a.k == Kind::Float || b.k == Kind::Float) {
            if (a.k == Kind::Float && b.k == Kind::Float) return a.f == b.f;
            const Value& fl = a.k == Kind::Float ? a : b;
            const Value& in = a.k == Kind::Float ? b : a;
            if (!std::isfinite(fl.f)) return false;
            py::Q x = in.k == Kind::Bool ? py::Q(in.b ? 1L : 0L) : py::Q::from_integer_string(in.num);
            return py::eq(x, fl.f);
        }
        std::string x = a.k == Kind::Bool ? (a.b ? "1" : "0") : a.num;
        std::string y = b.k == Kind::Bool ? (b.b ? "1" : "0") : b.num;
        return x == y;
    }
    if (a.k != b.k) return false;
    switch (a.k) {
        case Kind::Null: return true;
        case Kind::Str: return a.s == b.s;
        case Kind::Array:
            if (a.arr.size() != b.arr.size()) return false;
            for (size_t i = 0; i < a.arr.size(); i++) if (!equal(a.arr[i], b.arr[i])) return false;
            return true;
        case Kind::Object:
            if (a.keys.size() != b.keys.size()) return false;
            for (size_t i = 0; i < a.keys.size(); i++) {
                const Value* other = b.get(a.keys[i]);
                if (!other || !equal(a.vals[i], *other)) return false;
            }
            return true;
        default: return false;
    }
}

// repr() of a str: quote choice and escapes as CPython. ASCII is exact. For non-ASCII characters the
// Unicode "printable" table is approximated by the blocks of control, format, separator, surrogate and
// private-use characters; unassigned code points are printed raw where Python escapes them.
static bool cp_printable(uint32_t cp) {
    if (cp < 0x20 || cp == 0x7f) return false;
    if (cp < 0x7f) return true;
    if (cp <= 0xA0 || cp == 0xAD) return false;
    if ((cp >= 0x600 && cp <= 0x605) || cp == 0x61C || cp == 0x6DD || cp == 0x70F || cp == 0x1680 || cp == 0x180E) return false;
    if ((cp >= 0x2000 && cp <= 0x200F) || (cp >= 0x2028 && cp <= 0x202F) || (cp >= 0x205F && cp <= 0x206F) || cp == 0x3000) return false;
    if (cp >= 0xD800 && cp <= 0xDFFF) return false;
    if ((cp >= 0xE000 && cp <= 0xF8FF) || cp == 0xFEFF || (cp >= 0xFFF9 && cp <= 0xFFFB) || cp == 0xFFFE || cp == 0xFFFF) return false;
    if (cp >= 0xF0000) return false;
    return true;
}

std::string py_repr_str(const std::string& s) {
    bool has_single = s.find('\'') != std::string::npos, has_double = s.find('"') != std::string::npos;
    char q = (has_single && !has_double) ? '"' : '\'';
    std::string out(1, q);
    size_t i = 0;
    while (i < s.size()) {
        unsigned char c = s[i];
        if (c < 0x80) {
            i++;
            if (c == (unsigned char)q || c == '\\') { out.push_back('\\'); out.push_back((char)c); }
            else if (c == '\n') out += "\\n";
            else if (c == '\r') out += "\\r";
            else if (c == '\t') out += "\\t";
            else if (c < 0x20 || c == 0x7f) { char b[8]; std::snprintf(b, sizeof b, "\\x%02x", c); out += b; }
            else out.push_back((char)c);
            continue;
        }
        uint32_t cp;
        size_t len;
        if ((c & 0xE0) == 0xC0) { cp = c & 0x1F; len = 2; }
        else if ((c & 0xF0) == 0xE0) { cp = c & 0x0F; len = 3; }
        else { cp = c & 0x07; len = 4; }
        for (size_t j = 1; j < len && i + j < s.size(); j++) cp = (cp << 6) | (s[i + j] & 0x3F);
        if (cp_printable(cp)) out.append(s, i, len);
        else {
            char b[16];
            if (cp < 0x100) std::snprintf(b, sizeof b, "\\x%02x", cp);
            else if (cp < 0x10000) std::snprintf(b, sizeof b, "\\u%04x", cp);
            else std::snprintf(b, sizeof b, "\\U%08x", cp);
            out += b;
        }
        i += len;
    }
    out.push_back(q);
    return out;
}

std::string py_repr(const Value& v) {
    switch (v.k) {
        case Kind::Null: return "None";
        case Kind::Bool: return v.b ? "True" : "False";
        case Kind::Int: return v.num;
        case Kind::Float: return py::float_repr(v.f);
        case Kind::Str: return py_repr_str(v.s);
        case Kind::Array: {
            std::string out = "[";
            for (size_t i = 0; i < v.arr.size(); i++) out += (i ? ", " : "") + py_repr(v.arr[i]);
            return out + "]";
        }
        case Kind::Object: {
            std::string out = "{";
            for (size_t i = 0; i < v.keys.size(); i++) out += (i ? ", " : "") + py_repr_str(v.keys[i]) + ": " + py_repr(v.vals[i]);
            return out + "}";
        }
    }
    return "";
}

}  // namespace js
