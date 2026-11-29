// JSON helpers for the graph steps: reading receipts, Fraction(x) of a decoded value, building
// outputs, and the Python print/exit conventions of the step scripts.
#pragma once
#include <string>
#include <vector>

#include "json.hpp"
#include "pyint.hpp"
#include "rational.hpp"
#include "util.hpp"

namespace d4g {

inline js::Value read_json(const std::string& path) { return js::parse(util::read_file(path)); }       // json.loads(path.read_bytes())
inline js::Value read_json_strict(const std::string& path) { return js::parse_strict(util::read_file(path)); }

// Fraction(x) for a decoded JSON value: int, str or float (a bool is an int, as in Python).
inline py::Q fraction_of(const js::Value& v) {
    if (v.is_int()) return py::Q::from_integer_string(v.num);
    if (v.is_str()) return py::Q::parse(v.s);
    if (v.is_float()) return py::Q::from_double(v.f);
    if (v.is_bool()) return py::Q(v.b ? 1 : 0);
    throw py::TypeError("argument should be a string or a Rational instance");
}

// Python truth value of a decoded JSON value
inline bool truthy(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Null: return false;
        case js::Kind::Bool: return v.b;
        case js::Kind::Int: return v.num != "0";
        case js::Kind::Float: return v.f != 0.0;
        case js::Kind::Str: return !v.s.empty();
        case js::Kind::Array: return !v.arr.empty();
        case js::Kind::Object: return !v.keys.empty();
    }
    return false;
}

namespace jv {
inline js::Value i(i64 x) { return js::Value::integer(x); }
inline js::Value s(const std::string& x) { return js::Value::str(x); }
inline js::Value b(bool x) { return js::Value::boolean(x); }
inline js::Value ints(const std::vector<i64>& v) {
    js::Value a = js::Value::array();
    for (i64 x : v) a.push(i(x));
    return a;
}
inline js::Value null() { return js::Value::null(); }
inline js::Value obj() { return js::Value::object(); }
inline js::Value arr() { return js::Value::array(); }
}  // namespace jv

// json.dumps(value, indent=2) followed by print's newline
inline std::string dumps2(const js::Value& v) { return js::dump_indent2(v) + "\n"; }

// Python floor division of rationals that are integers, as bigints through fmpz.
py::Q floordiv_q(const py::Q& a, const py::Q& b);   // a // b for Fractions
py::Q q_of_big(const std::string& decimal);          // Fraction(int(decimal))
bool q_fits_i64(const py::Q& q);
i64 q_to_i64(const py::Q& q);                        // int(q) for an integer-valued Fraction, OverflowError otherwise

}  // namespace d4g
