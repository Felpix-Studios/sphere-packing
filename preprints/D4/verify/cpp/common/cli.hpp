// Process entry helpers shared by the C++ programs.
#pragma once
#include <cstdio>
#include <functional>
#include <iostream>
#include <string>

#include "json.hpp"
#include "pyerr.hpp"
#include "rational.hpp"
#include "util.hpp"

namespace cli {

// Python SystemExit(message): message to stderr, exit status 1.
struct SystemExit : std::runtime_error {
    int code;
    explicit SystemExit(const std::string& m, int c = 1) : std::runtime_error(m), code(c) {}
};

// Run body as a Python script would run: an uncaught exception prints its last traceback line
// ("AssertionError: message") to stderr and exits 1.
inline int run_main(const std::function<int()>& body) {
    try {
        return body();
    } catch (const SystemExit& e) {
        if (e.what()[0]) std::cerr << e.what() << std::endl;
        return e.code;
    } catch (const py::Exception& e) {
        std::cerr << e.type_name() << ": " << e.what() << std::endl;
        return 1;
    } catch (const std::exception& e) {
        std::cerr << "Exception: " << e.what() << std::endl;
        return 1;
    }
}

// The package root: bin/ is verify/cpp/bin, so three levels up.
inline std::string package_root() { return util::resolve(util::join(util::self_exe_dir(), "../../..")); }
inline std::string bin_dir() { return util::self_exe_dir(); }

// The C++ analog of Python -O: a build with NDEBUG defined.
inline bool optimized_build() {
#ifdef NDEBUG
    return true;
#else
    return false;
#endif
}

// Fraction(x) for a JSON value: int, str (Fraction grammar), float (exact), bool (0 or 1).
inline py::Q fraction(const js::Value& v) {
    if (v.is_int()) return py::Q::from_integer_string(v.num);
    if (v.is_str()) return py::Q::parse(v.s);
    if (v.is_float()) return py::Q::from_double(v.f);
    if (v.is_bool()) return py::Q(v.b ? 1L : 0L);
    throw py::TypeError("argument should be a string or a Rational instance");
}

}  // namespace cli
