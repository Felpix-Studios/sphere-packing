// C++ port of verify/replay/canonical_T_components.py (D5 exact dyadic partition of T) and of
// verify/replay/run_T_components_cached_d5_portable.py (exact LRU memo of the pair cap and its
// equivalence tests). Records keep the Python field names. Where a Python record names a Python
// source file (verifier, worker_driver, wrapper_path), the C++ record names the C++ source file
// that has the same role, with its SHA-256:
//   verify_d5_bonferroni.py                  -> verify/cpp/D5/d5.cpp
//   canonical_T_components.py                -> verify/cpp/replay/canon5.cpp
//   run_T_components_cached_d5_portable.py   -> verify/cpp/replay/canon5.cpp (same file)
#pragma once
#include <array>
#include <string>
#include <vector>

#include "../D5/d5.hpp"
#include "../common/json.hpp"

namespace canon5 {

using py::Arb;
using py::Block;
using py::Q;
using Box = std::array<Q, 6>;

std::string sha(const std::string& path);
std::string digest(const js::Value& value);              // sha256(json.dumps(v, sort_keys, compact, allow_nan=False))
void dump_atomic(const std::string& path, const js::Value& value);  // indent=2, sort_keys, allow_nan=False, + "\n"
js::Value strict_json(const std::string& path);           // duplicate keys and NaN/Infinity rejected (replay_fresh_D5_partition messages)
js::Value audit_json(const std::string& path);            // the same with the auditor's assertion messages

std::string verifier_path();       // C++ source with the role of verify_d5_bonferroni.py
std::string worker_driver_path();  // C++ source with the role of canonical_T_components.py

struct Inputs {
    js::Value data;
    Q rho;
    std::vector<Q> shells;
    std::vector<long> degs;
    std::vector<Block> Bs;
};
Inputs parse_inputs(const std::string& certificate);
Box root_bounds(const Q& shell);
int widest(const Box& b);
Box split_bounds(const Box& b, int axis, int side);
bool verify_cover(const js::Value& leaves, const std::vector<Box>& roots);
js::Value canonical_guard();       // install_component_function's record (C++ analog)
js::Value radius_readonly_guard(); // radius_readonly_guard's record (C++ analog)
d5::Component component_of(const js::Value& row);

// read_manifest(directory): returns the manifest and its SHA-256, after rehashing the
// certificate, verifier and worker driver and rechecking the exact cover.
std::pair<js::Value, std::string> read_manifest(const std::string& directory);
void validate_component(const js::Value& result, const js::Value& row, const js::Value& manifest, const std::string& partition_hash);

// cache.tests(verifier, out, rho): pure memo equivalence tests, written to out.
void cache_tests(const std::string& out, const Q& rho);
// cache.run_components(...): the shared-queue worker for one lane, memo on, records with
// exact_memoization.
void run_components(const std::string& directory, long lane, long lanes, const std::string& test_receipt);
// C.aggregate(directory)
void aggregate(const std::string& directory);

extern const std::vector<long> HEAVY_FIRST;

}  // namespace canon5
