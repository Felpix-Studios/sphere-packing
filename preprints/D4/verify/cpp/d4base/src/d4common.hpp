// D4-local helpers shared by the steps 1 to 5 ports: SystemExit, Python repr of a str, type
// names for error messages, the strict JSON loader of verify_order_stat.py.
#pragma once
#include <string>
#include <vector>

#include "json.hpp"
#include "rational.hpp"

namespace d4 {

// sys.exit(code) / raise SystemExit(code)
struct SystemExit {
    int code;
};

// print(f"FAIL: {msg}", flush=True); raise SystemExit(1)
[[noreturn]] void fail(const std::string& msg);

// raise SystemExit(msg): the message goes to stderr, the exit status is 1
[[noreturn]] void exit_message(const std::string& msg);

// repr() of a str (ASCII exact; other code points are kept when printable)
std::string py_repr(const std::string& s);

// type(x).__name__ of a decoded JSON value
std::string type_name(const js::Value& v);

// verify_order_stat.strict_json_loads: duplicate fields and NaN/Infinity constants raise
// ValueError with Python's messages.
js::Value strict_json_loads(const std::string& payload);          // json.loads(str): a str payload (command-line argument)
js::Value strict_json_loads_bytes(const std::string& payload);    // json.loads(bytes): the payload of read_bytes()

// verify_order_stat.parse_exact_rational: int or rational string only; fails through fail().
py::Q parse_exact_rational(const js::Value& val, const std::string& name);

// The package root (the folder that holds data/ and verify/): D4_PKG_ROOT if set, else four levels
// above the running binary (verify/cpp/d4base/bin/NAME), the layout of the shipped package.
std::string package_root();

// Python str.splitlines() on UTF-8 text
std::vector<std::string> splitlines(const std::string& text);

// Fraction(x) for an int value of a decoded JSON document (type(x) is int).
py::Q fraction_of_int(const js::Value& v);

}  // namespace d4
