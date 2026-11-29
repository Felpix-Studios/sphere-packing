#include "d4common.hpp"

#include <cstdio>
#include <iostream>

#include <cstdlib>

#include "pyerr.hpp"
#include "util.hpp"

namespace d4 {

void fail(const std::string& msg) {
    std::cout << "FAIL: " << msg << std::endl;
    throw SystemExit{1};
}

void exit_message(const std::string& msg) {
    std::cout.flush();
    std::cerr << msg << std::endl;
    throw SystemExit{1};
}

std::string py_repr(const std::string& s) {
    bool has_single = s.find('\'') != std::string::npos;
    bool has_double = s.find('"') != std::string::npos;
    char quote = (has_single && !has_double) ? '"' : '\'';
    std::string out(1, quote);
    for (unsigned char c : s) {
        if (c == (unsigned char)quote || c == '\\') { out.push_back('\\'); out.push_back((char)c); }
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else if (c < 0x20 || c == 0x7f) { char b[8]; std::snprintf(b, sizeof b, "\\x%02x", c); out += b; }
        else out.push_back((char)c);
    }
    out.push_back(quote);
    return out;
}

std::string type_name(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Null: return "NoneType";
        case js::Kind::Bool: return "bool";
        case js::Kind::Int: return "int";
        case js::Kind::Float: return "float";
        case js::Kind::Str: return "str";
        case js::Kind::Array: return "list";
        case js::Kind::Object: return "dict";
    }
    return "object";
}

namespace {
js::Value strict_loads_impl(const std::string& payload, bool bytes) {
    js::ParseOptions opt;
    opt.reject_duplicate_keys = true;
    opt.reject_constants = true;
    opt.duplicate_message = "duplicate JSON field";
    opt.constant_message = "nonfinite JSON constant";
    try {
        return bytes ? js::parse_bytes(payload, opt) : js::parse(payload, opt);
    } catch (const py::ValueError& e) {
        std::string m = e.what();
        const std::string dup = "duplicate JSON field: ";
        const std::string con = "nonfinite JSON constant: ";
        if (m.compare(0, dup.size(), dup) == 0)
            throw py::ValueError("duplicate JSON field " + py_repr(m.substr(dup.size())));
        if (m.compare(0, con.size(), con) == 0)
            throw py::ValueError("nonfinite JSON constant " + m.substr(con.size()));
        throw;
    }
}
}  // namespace

js::Value strict_json_loads(const std::string& payload) { return strict_loads_impl(payload, false); }
js::Value strict_json_loads_bytes(const std::string& payload) { return strict_loads_impl(payload, true); }

std::string package_root() {
    const char* env = std::getenv("D4_PKG_ROOT");
    if (env && *env) return util::resolve(env);
    std::string dir = util::self_exe_dir();
    for (int i = 0; i < 4; i++) dir = util::parent(dir);   // bin -> d4base -> cpp -> verify -> package
    return util::resolve(dir);
}

std::vector<std::string> splitlines(const std::string& text) {
    std::vector<std::string> lines;
    std::string cur;
    size_t i = 0;
    auto push = [&] { lines.push_back(cur); cur.clear(); };
    while (i < text.size()) {
        unsigned char c = (unsigned char)text[i];
        if (c == '\r') {
            push();
            i += (i + 1 < text.size() && text[i + 1] == '\n') ? 2 : 1;
        } else if (c == '\n' || c == '\v' || c == '\f' || (c >= 0x1c && c <= 0x1e)) {
            push();
            i++;
        } else if (c == 0xC2 && i + 1 < text.size() && (unsigned char)text[i + 1] == 0x85) {        // U+0085
            push();
            i += 2;
        } else if (c == 0xE2 && i + 2 < text.size() && (unsigned char)text[i + 1] == 0x80 &&
                   ((unsigned char)text[i + 2] == 0xA8 || (unsigned char)text[i + 2] == 0xA9)) {    // U+2028, U+2029
            push();
            i += 3;
        } else {
            cur.push_back((char)c);
            i++;
        }
    }
    if (!cur.empty()) push();
    return lines;
}

py::Q fraction_of_int(const js::Value& v) { return py::Q::from_integer_string(v.num); }

namespace {

// str.strip() for ASCII whitespace (Python also strips non-ASCII whitespace; such input is
// rejected later by Fraction parsing in the C++ port, see rational.cpp).
std::string strip(const std::string& s) {
    auto is_space = [](unsigned char c) { return c == ' ' || (c >= 9 && c <= 13) || (c >= 0x1c && c <= 0x1f); };
    size_t i = 0, j = s.size();
    while (i < j && is_space((unsigned char)s[i])) i++;
    while (j > i && is_space((unsigned char)s[j - 1])) j--;
    return s.substr(i, j - i);
}

std::string lower_ascii(std::string s) {
    for (char& c : s)
        if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
    return s;
}

}  // namespace

py::Q parse_exact_rational(const js::Value& val, const std::string& name) {
    if (val.is_bool()) fail(name + ": boolean not allowed");
    if (val.is_int()) return fraction_of_int(val);
    if (val.is_str()) {
        std::string s = strip(val.s);
        std::string low = lower_ascii(s);
        if (s.empty() || low.find("nan") != std::string::npos || low.find("inf") != std::string::npos)
            fail(name + ": invalid rational string " + py_repr(val.s));
        try {
            return py::Q::parse(s);
        } catch (const py::Exception& exc) {
            fail(name + ": cannot parse rational " + py_repr(val.s) + ": " + exc.what());
        }
    }
    fail(name + ": expected int or rational string, got " + type_name(val));
}

}  // namespace d4
