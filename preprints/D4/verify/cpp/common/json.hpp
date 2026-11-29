// JSON values with Python json-module semantics.
//   parse: json.loads rules (int vs float by the presence of a fraction or exponent,
//          NaN/Infinity/-Infinity accepted unless rejected, duplicate keys keep the first
//          position and the last value unless rejected, strict control characters).
//   dump:  json.dumps layout (indent, separators, sort_keys, ensure_ascii=True, float repr,
//          allow_nan).
//   equal: Python ==, so 1 == 1.0 == True and dict order does not matter.
// Integers keep their exact decimal text, so values beyond 64 bits survive a round trip.
#pragma once
#include <cstdint>
#include <functional>
#include <string>
#include <vector>

namespace js {

enum class Kind { Null, Bool, Int, Float, Str, Array, Object };

struct Value {
    Kind k = Kind::Null;
    bool b = false;
    std::string num;                 // Int: canonical decimal text
    double f = 0.0;                  // Float
    std::string s;                   // Str (UTF-8)
    std::vector<Value> arr;          // Array
    std::vector<std::string> keys;   // Object keys, insertion order
    std::vector<Value> vals;         // Object values

    Value() = default;
    static Value null() { return Value(); }
    static Value boolean(bool x) { Value v; v.k = Kind::Bool; v.b = x; return v; }
    static Value integer(long long x) { Value v; v.k = Kind::Int; v.num = std::to_string(x); return v; }
    static Value integer_text(const std::string& decimal);
    static Value real(double x) { Value v; v.k = Kind::Float; v.f = x; return v; }
    static Value str(const std::string& x) { Value v; v.k = Kind::Str; v.s = x; return v; }
    static Value array() { Value v; v.k = Kind::Array; return v; }
    static Value object() { Value v; v.k = Kind::Object; return v; }

    bool is_null() const { return k == Kind::Null; }
    bool is_bool() const { return k == Kind::Bool; }
    bool is_int() const { return k == Kind::Int; }     // Python `type(x) is int`
    bool is_float() const { return k == Kind::Float; }
    bool is_str() const { return k == Kind::Str; }
    bool is_array() const { return k == Kind::Array; }
    bool is_object() const { return k == Kind::Object; }
    bool is_number() const { return k == Kind::Int || k == Kind::Float; }  // type(x) in (int, float)

    long long as_i64() const;        // TypeError unless Int; OverflowError beyond 64 bits
    double as_double() const;        // Int or Float, Python float(x) (OverflowError for huge ints)
    const std::string& as_str() const;

    // Object access. at() raises KeyError like dict[key].
    bool contains(const std::string& key) const;
    const Value& at(const std::string& key) const;
    Value& at(const std::string& key);
    const Value* get(const std::string& key) const;   // dict.get(key) -> nullptr for missing
    void set(const std::string& key, const Value& value);  // d[key] = value
    void erase(const std::string& key);
    // Array access. at(i) raises IndexError; negative indices count from the end.
    const Value& at(long i) const;
    Value& at(long i);
    void push(const Value& v) { arr.push_back(v); }
    size_t size() const;             // len(x) for Array, Object, Str
};

struct ParseOptions {
    bool reject_duplicate_keys = false;   // object_pairs_hook that raises on a repeated key
    bool reject_constants = false;        // parse_constant that raises on NaN/Infinity
    bool hook_assertion = false;          // the Python hooks use `assert`: raise AssertionError instead of ValueError
    std::string duplicate_message = "duplicate JSON field";
    std::string constant_message = "nonfinite JSON number";
    // Optional exact message builders; when set they replace "<message>: <key or token>".
    std::function<std::string(const std::string& key)> duplicate_formatter;
    std::function<std::string(const std::string& token)> constant_formatter;
};
Value parse(const std::string& text, const ParseOptions& opt = ParseOptions());
Value parse_strict(const std::string& text);   // both rejections on
// json.loads(bytes) on read_bytes(): BOM dropped, surrogatepass decoding, no UTF-16/32 (rejected).
// parse() is json.loads(str) on text read with read_text() or open(): strict UTF-8, a BOM is an error.
Value parse_bytes(const std::string& bytes, const ParseOptions& opt = ParseOptions());
Value parse_strict_bytes(const std::string& bytes);

struct DumpOptions {
    int indent = -1;              // -1: None
    bool sort_keys = false;
    bool allow_nan = true;
    bool compact = false;         // separators=(',', ':')
};
std::string dump(const Value& v, const DumpOptions& opt = DumpOptions());
inline std::string dump_indent2(const Value& v) { DumpOptions o; o.indent = 2; return dump(v, o); }

bool equal(const Value& a, const Value& b);   // Python ==

// repr() of the Python object json.loads would build for v (None, True, 1.5, 'x', [..], {..}).
std::string py_repr(const Value& v);

// repr() of a Python str (UTF-8 in, ASCII-safe escapes as CPython prints them).
std::string py_repr_str(const std::string& s);

}  // namespace js
