// C++ port of verify/D5/polynomial_nonpositivity.py (byte copy in verify/D6): the fresh,
// hash-bound, outward proof that every tail B-polynomial is nonpositive on the sorted PSD
// angular domain. As in Python, the pinned C++ core verify/D5/polynomial_core.cpp is compiled
// afresh once per process with the same compiler arguments and loaded (dlopen here, ctypes
// there), and every record prove() returns is kept in an in-process registry that the guard
// in condition T compares against.
#pragma once
#include <functional>
#include <string>
#include <vector>

#include "arbx.hpp"
#include "json.hpp"
#include "tensor.hpp"

namespace polylemma {

using py::Arb;
using py::Block;
using py::Q;
using py::QT3;
using py::T3;

extern const char* VERSION;        // 'fresh-outward-polynomial-cap-v1'
extern const char* EXPECTED_CORE;  // pinned SHA-256 of verify/D5/polynomial_core.cpp

// The checker-module functions prove() takes from its namespace argument.
struct Namespace {
    std::function<QT3(const Block&, long)> build_RB_monomial_3d;
    std::function<std::pair<T3, double>(const QT3&, const Q&, const Q&, const Q&, const Q&, const Q&, const Q&)> convert;
    std::function<double(const Arb&)> arb_upper_f64, arb_lower_f64;
    std::function<Arb(const Q&)> frac_to_arb;
    std::function<double(const Q&)> fraction_upper_f64;  // D6 only
};

// Throws py::AssertionError exactly where the Python assert statements fire.
js::Value prove(const Namespace& V, long dim, const Arb& R, const Arb& R_sq, const std::vector<Q>& shells,
                const std::vector<long>& degs, const std::vector<Block>& Bs);
std::string exact_input_digest(long dim, const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<Block>& Bs);
// _PROVED[digest] of the dimension's helper module, or nullptr.
const js::Value* proved(long dim, const std::string& digest);
// SHA-256 of this module's source on disk (the helper_sha256 field) and the value embedded at
// build time (the guard's pin).
std::string helper_sha256_on_disk();
const char* helper_sha256_pinned();
std::string core_path(long dim);   // verify/D{dim}/polynomial_core.cpp
std::string core_compiler();      // compiler of the pinned core: $CXX if set, else the compiler that built the checkers
// Absolute path of the package root (the folder holding data/ and verify/), from the binary's location.
std::string package_root();

// C++ guard analog of the Python -O check: a build with NDEBUG defined is refused.
bool built_with_ndebug();

// _require_polynomial_lemma of verify_d{5,6}_bonferroni.py. Returns the guard record (the
// cap is 0.0); throws ValueError("Condition (T_polynomial) FAILED: lemma guard: ...").
// optimized: the lemma came from a run in which the lemma's own checks are stripped (the
// guard controls' -O probe).
js::Value require_lemma(const js::Value& lemma, long dim, const std::vector<Q>& shells, const std::vector<long>& degs,
                        const std::vector<Block>& Bs, bool optimized);

}  // namespace polylemma
