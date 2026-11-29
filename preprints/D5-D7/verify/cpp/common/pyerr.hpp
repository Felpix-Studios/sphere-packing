// Exceptions that mirror the Python classes the checkers raise and catch.
// The C++ inheritance matches Python's, so `catch (ArithmeticError&)` also catches
// OverflowError, ZeroDivisionError and FloatingPointError, as `except ArithmeticError` does.
#pragma once
#include <stdexcept>
#include <string>

#include "platform.hpp"

namespace py {

struct Exception : std::runtime_error {
    explicit Exception(const std::string& m) : std::runtime_error(m) {}
    virtual const char* type_name() const { return "Exception"; }
};
struct ValueError : Exception {
    explicit ValueError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "ValueError"; }
};
struct UnicodeDecodeError : ValueError {
    explicit UnicodeDecodeError(const std::string& m) : ValueError(m) {}
    const char* type_name() const override { return "UnicodeDecodeError"; }
};
// json.decoder.JSONDecodeError, a ValueError.
struct JSONDecodeError : ValueError {
    explicit JSONDecodeError(const std::string& m) : ValueError(m) {}
    const char* type_name() const override { return "json.decoder.JSONDecodeError"; }
};
struct ArithmeticError : Exception {
    explicit ArithmeticError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "ArithmeticError"; }
};
struct OverflowError : ArithmeticError {
    explicit OverflowError(const std::string& m) : ArithmeticError(m) {}
    const char* type_name() const override { return "OverflowError"; }
};
struct ZeroDivisionError : ArithmeticError {
    explicit ZeroDivisionError(const std::string& m) : ArithmeticError(m) {}
    const char* type_name() const override { return "ZeroDivisionError"; }
};
struct FloatingPointError : ArithmeticError {
    explicit FloatingPointError(const std::string& m) : ArithmeticError(m) {}
    const char* type_name() const override { return "FloatingPointError"; }
};
struct AssertionError : Exception {
    explicit AssertionError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "AssertionError"; }
};
struct KeyError : Exception {
    explicit KeyError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "KeyError"; }
};
struct TypeError : Exception {
    explicit TypeError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "TypeError"; }
};
struct IndexError : Exception {
    explicit IndexError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "IndexError"; }
};
struct RuntimeError : Exception {
    explicit RuntimeError(const std::string& m) : Exception(m) {}
    const char* type_name() const override { return "RuntimeError"; }
};

// Python `assert cond, msg`. Never compiled out: it does not depend on NDEBUG.
inline void require(bool condition, const std::string& message = std::string()) {
    if (!condition) throw AssertionError(message);
}

}  // namespace py
