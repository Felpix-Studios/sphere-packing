// Step 25: check_d4_census_rule_proofs.py with the 17 prove() functions of the producer modules it runs.
//
// What this is. The Python copies verify/graph into a temporary folder, edits two producer files there, imports the
// producer modules and calls prove() of 17 rules; each prove() writes a receipt that only the status string of the returned
// dictionary leaves (a trace of the Python shows that no receipt is read for anything except hashes that go into other
// receipts). This C++ is a reimplementation of that text. It checks every mathematical assertion of each prove() and the
// helper modules (covers, type systems, integer Farkas certificates, graph CNFs, arithmetic and exhaustive small-graph
// controls), runs cadical and drat-trim on the nine shipped formulas, compares the CNF text that the builders write with the
// shipped formulas byte for byte, and prints what the Python prints (the status strings, the rows, the replay lines).
//
// Pins: the 82 Python files that the Python executed are listed with their SHA-256 in pins25.inc, for the record. Earlier
// versions of the package shipped those files, and this C++ was written as a port of exactly that text. The files are gone,
// so the run no longer reads or hashes them. Receipt fields that hashed those sources, and the receipts themselves, are not
// reproduced. The shipped inputs that the receipts hash (proof texts, compiled C++ sources) must still be readable.
//
// Differences from the Python, all stricter or neutral:
//  - the temporary receipts are not written and their source-hash fields are not rebuilt;
//  - a JSON number is compared to a count with Python's == (so 8.0 equals 8, as in the Python), but where the Python needs
//    `type(x) is int` (dual rows and weights) or uses the value as a list index (case numbers, permutations) the C++ needs an int;
//    a negative case index, which Python would take from the end of the list, is rejected;
//  - t13_W288_typed: prove_case of cases 22 and 23 runs once, on the case of the cover (the Python also runs it on the same
//    case read from t13_W288_three_anchor_cases_explore.json; the C++ first requires the two to have equal canonical JSON);
//  - the compiler is $CXX or the first of g++, c++, clang++ on PATH; rup_check and triangle_one_neighbor_controls are compiled
//    into the scratch folder on every use except rup_check, which is compiled once;
//  - the argument list is the Python's: `step25 [--second-checker] [RULE ...]`.
#include <algorithm>
#include <array>
#include <cctype>
#include <cmath>
#include <iostream>
#include <set>

#include "bank.hpp"
#include "cnf25.hpp"
#include "fsx.hpp"
#include "jx.hpp"
#include "proc.hpp"
#include "s25.hpp"
#include "sat.hpp"
#include "steps.hpp"

namespace d4g {
namespace s25 {

#define CK(...) ::py::require(static_cast<bool>((__VA_ARGS__)), std::string("assertion failed: ") + #__VA_ARGS__)

namespace {

// Former path and SHA-256 of each Python file that this port reimplements. A record only: nothing reads the table at run time.
struct Pin {
    const char* rel;
    const char* sha;
};
[[maybe_unused]] const Pin PINS[] = {
#include "pins25.inc"
};

// SHA-256 of the Python producer files that the receipt d4_t13_W288_six_graphs_independent_audit.json lists in input_sha256. The
// files are gone. The check compares the digest that the receipt records with the digest that the file had.
struct FormerDigest {
    const char* name;
    const char* sha;
};
const FormerDigest FORMER_W288_INPUTS[] = {
    {"t13_W288_typed_cnf.py", "ee56506cfac6c60946fc23248137382677a1e473d0409cdbba47e54fce2b64d4"},
    {"t13_W288_typed_cnf_v2.py", "a2126ef51529ed7b120245646d32cb4269fee91e2266f483fb432e09788ee753"},
    {"t13_W288_neighbor_constraints.py", "926be0f8c4cc88e3ad042e44828b7e34573410b498edfe48a28530bb0f7503a3"},
    {"t13_W288_neighbor_constraints_explore.py", "cbe9a0b719cc4dc700d50c7dfc5a84b4ab0643728f82e02064b058498ff833f4"},
    {"t9_W289_cnf.py", "5830d4bac3a722f16ce0fd3a4b77f0a9c5088de3da532c2f46456bfb64be95fa"},
};

// True when the digest that the receipt records for a producer file equals the digest that the former file had. A name that is not
// in the table is refused.
bool former_w288_digest_matches(const std::string& name, const js::Value& recorded) {
    for (const FormerDigest& f : FORMER_W288_INPUTS)
        if (name == f.name) return js::equal(recorded, jv::s(f.sha));
    return false;
}

const char* const D6 = "83085c80f236de8395b57de7f1fb2da148f4396c62d88f607f2586dc9a9b38b4";
const char* const D7 = "20f8ae028a681203f6e6925726b1ca16cba4b54e1cc74674bcab063493d1e1a0";
const char* const D8 = "6170ffb5977311192103945994c61a05428d1508d66a827d30ab0bb86066f5a4";

using Profile = std::vector<i64>;
Profile prof(std::initializer_list<std::pair<int, int>> parts) {
    Profile p;
    for (const auto& [d, n] : parts)
        for (int i = 0; i < n; ++i) p.push_back(d);
    return p;
}

std::string sha(const std::string& s) { return util::sha256_hex(s); }
std::string canonical(const js::Value& v) {
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    return js::dump(v, o);
}
js::Value read_json_file(const std::string& path) { return js::parse(util::read_file(path)); }

// the file is read (hashed) by the Python for a receipt field: it must exist and be readable
void touch(const Ctx& C, std::initializer_list<const char*> names) {
    for (const char* n : names) (void)util::sha256_file(C.data(n));
}

std::vector<i64> int_list(const js::Value& v) {
    if (!v.is_array()) throw py::TypeError("expected a list");
    std::vector<i64> out;
    for (const js::Value& e : v.arr) {
        if (!e.is_int()) throw py::TypeError("expected an int");
        out.push_back(e.as_i64());
    }
    return out;
}
size_t case_ix(const js::Value& v, size_t n) {
    if (!v.is_int()) throw py::TypeError("case index is not an int");
    i64 i = v.as_i64();
    if (i < 0 || (size_t)i >= n) throw py::IndexError("case index out of range");
    return (size_t)i;
}
bool eq_ints(const js::Value& v, const std::vector<i64>& want) { return js::equal(v, jv::ints(want)); }
js::Value cases_of(const js::Value& certs) {
    js::Value out = jv::arr();
    if (!certs.is_array()) throw py::TypeError("certificates is not a list");
    for (const js::Value& e : certs.arr) out.push(e.at("case"));
    return out;
}
std::vector<i64> without(const std::vector<i64>& ids, const std::vector<i64>& drop) {
    std::vector<i64> out;
    for (i64 i : ids)
        if (std::find(drop.begin(), drop.end(), i) == drop.end()) out.push_back(i);
    return out;
}
js::Value counts_json(const OrderedCounter& c) {
    js::Value o = jv::obj();
    for (const auto& [k, v] : c.items) o.set(k, jv::i(v));
    return o;
}

// min(v for (m, a, e), v in table.lower.items() if (m, a) == (n, 4))
i64 q4(const Lower& L, int n) { return q_floor(L, n, 4); }

// ---------------------------------------------------------------------------------------
// triangle_incidence_rule.generic_neighborhood_controls

void generic_neighborhood_controls() {
    i64 count = 0, checks = 0;
    for (int n = 3; n <= 6; ++n) {
        std::vector<std::pair<int, int>> edges;
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b) edges.push_back({a, b});
        std::vector<std::array<int, 3>> triples;
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c) triples.push_back({a, b, c});
        for (i64 mask = 0; mask < (1LL << edges.size()); ++mask) {
            std::vector<i64> adj(n, 0);
            for (size_t j = 0; j < edges.size(); ++j)
                if (mask >> j & 1) {
                    adj[edges[j].first] |= 1LL << edges[j].second;
                    adj[edges[j].second] |= 1LL << edges[j].first;
                }
            std::vector<i64> triangles;
            for (const auto& t : triples)
                if ((adj[t[0]] >> t[1] & 1) && (adj[t[0]] >> t[2] & 1) && (adj[t[1]] >> t[2] & 1)) triangles.push_back((1LL << t[0]) | (1LL << t[1]) | (1LL << t[2]));
            i64 T = (i64)triangles.size();
            std::vector<i64> tv(n, 0);
            for (int v = 0; v < n; ++v)
                for (i64 t : triangles) tv[v] += (t >> v & 1) ? 1 : 0;
            i64 free_mask = 0;
            for (int v = 0; v < n; ++v)
                if (tv[v] == 0) free_mask |= 1LL << v;
            for (int v = 0; v < n; ++v) {
                i64 closed = adj[v] | (1LL << v);
                i64 remaining = 0;
                for (i64 t : triangles) remaining += (t & closed) ? 0 : 1;
                i64 required = std::max<i64>(0, bit_count(adj[v]) - T - tv[v] + remaining);
                i64 actual = bit_count(adj[v] & free_mask);
                CK(actual >= required);
                ++checks;
            }
            ++count;
        }
    }
    CK(count == 33864);
    (void)checks;
}

// ---------------------------------------------------------------------------------------
// formulas, proofs, compiled helpers

std::string ensure_rup_checker(Ctx& C) {
    if (!C.rup_checker.empty()) return C.rup_checker;
    std::string out = util::join(C.scratch, "rup_check");
    ProcResult cc = run_proc({C.compiler, "-std=c++17", "-O2", C.data("rup_check.cpp"), "-o", out});
    if (cc.code != 0) throw py::RuntimeError("compiling rup_check.cpp failed: " + cc.err);
    C.rup_checker = out;
    return out;
}

// rr = subprocess.run([checker, formula, proof], capture_output=True, text=True, check=True)
// assert rr.stdout.startswith('RUP PASS ') and not rr.stderr
std::string run_rup(Ctx& C, const std::string& formula, const std::string& proof) {
    std::string checker = ensure_rup_checker(C);
    ProcResult r = run_proc({checker, formula, proof});
    if (r.code != 0) throw py::RuntimeError("rup_check exited with " + std::to_string(r.code));
    CK(r.out.compare(0, 9, "RUP PASS ") == 0 && r.err.empty());
    return r.out;
}

std::string strip(const std::string& s) {
    size_t a = 0, b = s.size();
    while (a < b && std::isspace((unsigned char)s[a])) ++a;
    while (b > a && std::isspace((unsigned char)s[b - 1])) --b;
    return s.substr(a, b - a);
}

// compile triangle_one_neighbor_controls.cpp as `binary`, run it, json.loads(stdout); assert not stderr
js::Value neighbor_controls(Ctx& C, const char* binary) {
    std::string exe = util::join(C.scratch, binary);
    ProcResult cc = run_proc({C.compiler, "-std=c++17", "-O2", C.data("triangle_one_neighbor_controls.cpp"), "-o", exe});
    if (cc.code != 0) throw py::RuntimeError("compiling triangle_one_neighbor_controls.cpp failed: " + cc.err);
    ProcResult r = run_proc({exe});
    if (r.code != 0) throw py::RuntimeError("triangle_one_neighbor_controls exited with " + std::to_string(r.code));
    CK(r.err.empty());
    return js::parse(r.out);
}

const char* const SAT_DIRS[9] = {"t12_C5_case_search", "W284_one_anchor_C5_search", "W284_two_anchor_C5_search",
                                 "t13_W288_typed_v2_case0_search", "t13_W288_typed_v2_case1_search", "t13_W288_typed_v2_case5_search",
                                 "t13_W288_typed_v2_case9_search", "t13_W288_typed_v2_case32_search", "t13_W288_typed_v2_case33_search"};

std::string sat_folder(const Ctx& C, const std::string& name) { return util::join(C.scratch, name); }

// the decompressed formula and the fresh proof in the scratch copy: problem.cnf, solver.drup
js::Value refute(Ctx& C, const std::string& name) {
    std::string folder = sat_folder(C, name);
    util::mkdirs(folder);
    std::string src = C.data(name.c_str());
    std::string formula = util::join(folder, "problem.cnf"), proof = util::join(folder, "solver.drup");
    util::write_file(formula, xz_decompress(util::read_file(util::join(src, "problem.cnf.xz"))));
    js::Value result = read_json_file(util::join(src, "result.json"));
    CK(result.at("answer").is_bool() && !result.at("answer").b);
    double start = util::now();
    SolveResult result_proof = solve_and_check(formula, proof, true, 50000);
    js::Value row = jv::obj();
    row.set("formula", jv::s(name));
    record_sat_evidence(row, result_proof);
    row.set("seconds", js::Value::real(std::round((util::now() - start) * 10.0) / 10.0));
    return row;
}

// ---------------------------------------------------------------------------------------
// the rules

const char* const PASS_Q22 = "EXACT_UNRESTRICTED_Q22_ALPHA5_ELEVEN_TRIANGLES_PASS";

std::string rule_q22_eleven(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(digest(L) == D6);
    const std::vector<std::pair<std::pair<int, int>, i64>> inputs = {{{14, 4}, 4}, {{15, 4}, 7}, {{16, 4}, 9}, {{17, 4}, 11}, {{22, 5}, 8}};
    for (const auto& [k, v] : inputs) CK(q_floor(L, k.first, k.second) == v);
    for (i64 T = 8; T <= 10; ++T) {
        CK(T < q4(L, 17));
        if (T < q4(L, 16)) continue;
        i64 budget = T - q4(L, 16);
        CK(budget <= 1 && 3 * T > 5 * budget);
        if (budget == 0) CK(5 > 4);
        else CK(T == 10 && 22 - 13 - 4 == 5 && 22 - 13 > 5 && 5 * 4 * 3 / 6 == T);
    }
    std::map<i64, i64> incidence;
    for (i64 d = 5; d < 22; ++d) incidence[d] = d <= 7 ? std::max(d - 10 + q4(L, (int)(21 - d)), d - 5) : d - 5;
    CK(incidence[5] == 4 && incidence[6] == 3 && incidence[7] == 2);
    i64 lowest = incidence.begin()->second;
    for (const auto& kv : incidence) lowest = std::min(lowest, kv.second);
    CK(lowest == 2 && 44 > 30);
    generic_neighborhood_controls();
    touch(C, {"Q22_ALPHA5_ELEVEN_TRIANGLES_PROOF.md", "TRIANGLE_INCIDENCE_PROOF.md"});
    return PASS_Q22;
}

// the case analysis shared by the E61 and E62 rules for u = 8, 11, 12 and the two rules' own u = 10 reasoning
void e6x_cases(const Ctx& C, const Cover& cov, bool e62) {
    for (const Z& z : cov.cases) {
        i64 u = z.u, h = z.h;
        const auto& adj = C.cat.levels.at(u).graphs.at(z.catalog_graph);
        CK(z.ambient == std::vector<i64>(u, 5));
        if (u == 8) {
            std::vector<i64> triples;
            for (i64 I : z.independent)
                if (bit_count(I) == 3) triples.push_back(I);
            std::map<i64, std::vector<i64>> allowed;
            for (const auto& [I, ys] : z.allowed) allowed[I] = ys;
            CK(triples.size() == 8);
            for (i64 I : triples) CK(allowed.at(I) == std::vector<i64>({6}));
            std::vector<std::array<i64, 3>> extension;
            for (i64 a = 0; a < u; ++a)
                for (i64 b = a + 1; b < u; ++b) {
                    if (adj[a] >> b & 1) continue;
                    i64 found = -1;
                    for (i64 I : triples)
                        if ((I >> a & 1) && (I >> b & 1)) { found = I; break; }
                    if (found < 0) throw py::RuntimeError("StopIteration");
                    extension.push_back({a, b, found});
                }
            CK(extension.size() == 16 && sum(z.ext) == 16 && 16 > h && h == 14);
        } else if (u == 10) {
            CK(h == 12 && z.ext == std::vector<i64>(10, 2));
            if (!e62) CK(sum(z.ext) == 20);
            for (i64 m = 0; m < 13; ++m) {
                if (m < 5) CK(4 * m < 20);
                else if (m > 5) CK(m + 4 * (12 - m) < 33);
                else if (!e62) {
                    i64 four_count = 33 - m - 3 * (12 - m), degree_upper = 6 * m + 5 * four_count + 7 * (12 - m - four_count);
                    CK(four_count == 2 * m - 3 && degree_upper == 90 - 5 * m && degree_upper < 72);
                } else {
                    CK(m == 5 && m + 4 * (12 - m) == 33);
                    CK(6 * m + 6 * (12 - m) == 72 && 72 < 124 - 50 && 124 - 50 == 74);
                }
            }
        } else if (u == 11) {
            std::vector<i64> want = {1};
            want.insert(want.end(), 10, 2);
            std::vector<i64> ext = z.ext;
            std::sort(ext.begin(), ext.end());
            CK(h == 11 && ext == want);
            CK((20 + 3) / 4 == 5 && 5 + 4 * (11 - 5) == 29 && 29 < 33);
        } else {
            std::vector<i64> want(4, 1);
            want.insert(want.end(), 8, 2);
            std::vector<i64> ext = z.ext;
            std::sort(ext.begin(), ext.end());
            CK(u == 12 && h == 10 && ext == want);
            CK((16 + 3) / 4 == 4 && 4 + 4 * (10 - 4) == 28 && 28 < 33);
        }
    }
}

std::string rule_e61_t11(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(C.floors[21] == 54 && 61 - C.floors[21] == 7);
    CK(digest(L) == D6);
    CK(q4(L, 14) == 4 && q4(L, 15) == 7 && q4(L, 16) == 9 && q4(L, 17) == 11 && q4(L, 18) == 14);
    CK(5 - 11 + q4(L, 16) > 11 - q4(L, 16) && 22 * 6 > 2 * 61);
    CK(5 * 2 < 3 * 11 && 22 - 13 > 8);
    CK(11 - lower_at(L, 21, 5, 61 - 5) == 4 && 11 - lower_at(L, 21, 5, 61 - 6) == 3 && 11 - lower_at(L, 21, 5, 61 - 7) == 2);
    catalog_verify(C.cat);
    Cover cov = cover_e61(C, L);
    e6x_cases(C, cov, false);
    touch(C, {"E61_T11_FREEPART_PROOF.md", "alpha4_triangle_free_catalog.json", "TRIANGLE_INCIDENCE_PROOF.md"});
    return "EXACT_E61_T11_FREEPART_EXCLUSION_PASS";
}

std::string rule_e62_t11(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(C.floors[21] == 54 && 62 - C.floors[21] == 8);
    CK(digest(L) == D6);
    CK(q4(L, 14) == 4 && q4(L, 15) == 7 && q4(L, 16) == 9 && q4(L, 17) == 11 && q4(L, 18) == 14);
    CK(5 - 11 + q4(L, 16) > 11 - q4(L, 16) && 22 * 6 > 2 * 62);
    CK(11 - q4(L, 16) == 2 && 11 - lower_at(L, 21, 5, 62 - 6) == 4 && 11 - lower_at(L, 21, 5, 62 - 7) == 3 && 11 - lower_at(L, 21, 5, 62 - 8) == 2);
    catalog_verify(C.cat);
    Cover cov = cover_e61(C, L);
    e6x_cases(C, cov, true);
    touch(C, {"E62_T11_FREEPART_PROOF.md", "E61_T11_FREEPART_PROOF.md", "alpha4_triangle_free_catalog.json", "TRIANGLE_INCIDENCE_PROOF.md"});
    return "EXACT_E62_T11_FREEPART_EXCLUSION_PASS";
}

void t12_certificate(const Ctx& C, const Cover& cov, const Lower& L, size_t i, const Profile& profile, const js::Value& e, Kind kind) {
    Z z = enrich_t12(C, cov.cases.at(i), profile);
    TypeSystem S = constraints_t12(z, L, cov.Q, kind);
    check_dense_certificate(e, sha(canonical_z(z)), sha(canonical_system(S)), S.types.size(), S.A, S.b);
}

std::string rule_frontier(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(digest(L) == D6);
    CK(C.floors[20] == 48 && C.floors[21] == 54 && lower_at(L, 21, 5, 54) == 9);
    CK(q4(L, 17) == 11 && q4(L, 16) == 9);
    CK(61 - 14 < 48 && 12 - 9 == 3 && 12 - 11 < 3 && 4 * (7 - 3) == 16);
    CK(5 * 3 < 3 * 12 && 22 - 10 > 5 + 2 * 3 && 4 - 12 - 1 + 11 == 2);
    catalog_verify(C.cat);
    Cover cov = cover_t12(C, L, 10);
    assert_cover_frontier(cov);
    const std::vector<Profile> zero = {prof({{6, 16}, {5, 2}, {4, 4}}), prof({{6, 17}, {4, 5}}), prof({{7, 1}, {6, 14}, {5, 3}, {4, 4}}),
                                       prof({{7, 1}, {6, 15}, {5, 1}, {4, 5}}), prof({{7, 2}, {6, 13}, {5, 2}, {4, 5}}),
                                       prof({{7, 2}, {6, 14}, {4, 6}}), prof({{7, 3}, {6, 11}, {5, 3}, {4, 5}}), prof({{7, 3}, {6, 12}, {5, 1}, {4, 6}})};
    for (const Profile& p : zero) CK(eligible_cases(cov, p, Kind::Frontier).empty());
    js::Value dj = read_json_file(C.data("t12_frontier_exact_duals.json"));
    const js::Value& duals = dj.at("certificates");
    CK(duals.is_array() && duals.arr.size() == 6);
    const std::vector<std::pair<std::string, Profile>> linear = {{"three_sevens_five_fives", prof({{7, 3}, {6, 10}, {5, 5}, {4, 4}})},
                                                                 {"two_sevens_four_fives", prof({{7, 2}, {6, 12}, {5, 4}, {4, 4}})}};
    std::set<std::pair<std::string, i64>> seen;
    for (const auto& [name, profile] : linear) {
        std::vector<i64> ids = eligible_cases(cov, profile, Kind::Frontier);
        CK(ids == (name == "three_sevens_five_fives" ? std::vector<i64>({0, 1, 11, 15, 20}) : std::vector<i64>({0})));
        for (i64 i : ids) {
            std::pair<std::string, i64> key = {name, i};
            CK(!seen.count(key));
            seen.insert(key);
            std::vector<const js::Value*> entries;
            for (const js::Value& e : duals.arr) {
                const js::Value& pn = e.at("profile_name");
                const js::Value& cs = e.at("case");
                if (pn.is_str() && pn.s == name && js::equal(cs, jv::i(i))) entries.push_back(&e);
            }
            CK(entries.size() == 1);
            t12_certificate(C, cov, L, (size_t)i, profile, *entries[0], Kind::Frontier);
        }
    }
    CK(seen.size() == 6);
    touch(C, {"T12_FRONTIER_PROOF.md", "alpha4_triangle_free_catalog.json", "t12_frontier_exact_duals.json", "TRIANGLE_INCIDENCE_PROOF.md"});
    return "EXACT_T12_FRONTIER_EXCLUSIONS_PASS";
}

std::string rule_three_anchor(Ctx& C) {
    const Lower& L = C.t6.lower;
    const Profile PROFILE = prof({{7, 3}, {6, 9}, {5, 7}, {4, 3}});
    CK(digest(L) == D6);
    catalog_verify(C.cat);
    Cover cov = cover_t12(C, L, 10);
    assert_cover_frontier(cov);
    std::vector<i64> ids = eligible_cases(cov, PROFILE, Kind::Frontier);
    js::Value data = read_json_file(C.data("t12_three_anchor_exact_duals.json"));
    CK(eq_ints(data.at("degrees"), PROFILE) && eq_ints(data.at("case_ids"), ids) && ids.size() == 246);
    const js::Value& entries = data.at("certificates");
    CK(js::equal(cases_of(entries), jv::ints(ids)));
    for (size_t k = 0; k < ids.size(); ++k) t12_certificate(C, cov, L, (size_t)ids[k], PROFILE, entries.arr.at(k), Kind::Frontier);
    touch(C, {"T12_THREE_ANCHOR_W286_PROOF.md", "T12_FRONTIER_PROOF.md", "alpha4_triangle_free_catalog.json", "t12_three_anchor_exact_duals.json"});
    return "EXACT_T12_W286_THREE_ANCHOR_EXCLUSION_PASS";
}

std::string rule_k4_direct(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(digest(L) == D6);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    CK(lower_at(L, 21, 5, 54) == 9 && lower_at(L, 21, 5, 55) == 8);
    CK(q4(L, 15) == 7 && q4(L, 16) == 9 && q4(L, 17) == 11);
    i64 rows = 0, biggest = 0;
    for (i64 u4 = 0; u4 < 3; ++u4)
        for (i64 u5 = 0; u5 < 3 - u4; ++u5) {
            i64 u6 = 2 - u4 - u5, n4 = u4, n6 = n4 + 4, n5 = 18 - n4 - n6;
            CK(n5 >= u5 && n6 >= u6);
            i64 upper = 2 * (n6 - u6) + 4 * u6 + 3 * u5 + u4;
            CK(upper == 14 - u6 && upper < 3 * (12 - 4));
            ++rows;
            biggest = rows == 1 ? upper : std::max(biggest, upper);
        }
    CK(rows == 6 && biggest == 14);
    touch(C, {"T12_K4_DIRECT_PROOF.md"});
    return "EXACT_T12_K4_DIRECT_EXCLUSION_PASS";
}

const std::vector<std::pair<std::string, Profile>>& next_profiles() {
    static const std::vector<std::pair<std::string, Profile>> P = {
        {"W285_two_anchor", prof({{7, 2}, {6, 11}, {5, 6}, {4, 3}})}, {"W285_three_anchor", prof({{7, 3}, {6, 8}, {5, 9}, {4, 2}})},
        {"W284_one_anchor", prof({{7, 1}, {6, 13}, {5, 5}, {4, 3}})}, {"W284_two_anchor", prof({{7, 2}, {6, 10}, {5, 8}, {4, 2}})},
        {"W284_three_anchor", prof({{7, 3}, {6, 7}, {5, 11}, {4, 1}})}};
    return P;
}

std::string rule_next_frontier(Ctx& C) {
    const Lower& L = C.t6.lower;
    const std::map<std::string, i64> COUNTS = {{"W285_two_anchor", 34}, {"W285_three_anchor", 1093}, {"W284_one_anchor", 5}, {"W284_two_anchor", 664}, {"W284_three_anchor", 821}};
    const std::vector<std::string> CNF_NAMES = {"W285_two_anchor", "W284_one_anchor", "W284_two_anchor"};
    CK(digest(L) == D6);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    CK(lower_at(L, 21, 5, 54) == 9 && lower_at(L, 21, 5, 55) == 8 && lower_at(L, 21, 5, 56) == 7 && lower_at(L, 21, 5, 57) == 7);
    catalog_verify(C.cat);
    Cover cov = cover_t12(C, L, 13);
    assert_cover_complete(cov);
    CK(cov.Q.at({15, 4}) == 7 && cov.Q.at({16, 4}) == 9 && cov.Q.at({17, 4}) == 11);
    js::Value dj = read_json_file(C.data("t12_next_frontier_exact_duals.json"));
    const js::Value& data = dj.at("profiles");
    {
        std::set<std::string> have(data.keys.begin(), data.keys.end()), want;
        for (const auto& [name, p] : next_profiles()) want.insert(name);
        CK(have == want);
    }
    i64 certificates = 0;
    for (const auto& [name, profile] : next_profiles()) {
        const js::Value& d = data.at(name);
        std::vector<i64> ids = eligible_cases(cov, profile, Kind::Complete);
        CK(eq_ints(d.at("degrees"), profile) && eq_ints(d.at("case_ids"), ids) && (i64)ids.size() == COUNTS.at(name));
        bool has_cnf = std::find(CNF_NAMES.begin(), CNF_NAMES.end(), name) != CNF_NAMES.end();
        std::vector<i64> cnf_cases = has_cnf ? std::vector<i64>({1}) : std::vector<i64>();
        CK(eq_ints(d.at("CNF_cases"), cnf_cases));
        const js::Value& certs = d.at("certificates");
        CK(js::equal(cases_of(certs), jv::ints(without(ids, cnf_cases))));
        for (const js::Value& e : certs.arr) {
            t12_certificate(C, cov, L, case_ix(e.at("case"), cov.cases.size()), profile, e, Kind::Complete);
            ++certificates;
        }
        std::cout << "T12 NEXT EXACT " << name << " " << ids.size() << "\n" << std::flush;
    }
    CK(certificates == 2614);
    if (C.second) ensure_rup_checker(C);
    for (const std::string& name : CNF_NAMES) {
        const Profile* profile = nullptr;
        for (const auto& [n, p] : next_profiles())
            if (n == name) profile = &p;
        Z z = enrich_t12(C, cov.cases.at(1), *profile);
        CK(z.u == 5 && z.ambient == std::vector<i64>(5, 5) && z.ext == std::vector<i64>(5, 3));
        CK(z.u_edges == std::vector<std::pair<i64, i64>>({{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}}));
        BuiltCnf built = build_c5_cnf(z.hdeg);
        std::string text = built.cnf.text();
        std::string original = name == "W285_two_anchor" ? "t12_C5_case_search" : name + "_C5_search";
        std::string cnf_path = util::join(C.scratch, "t12_next_" + name + ".cnf");
        util::write_file(cnf_path, text);
        std::string formula_path = util::join(sat_folder(C, original), "problem.cnf");
        CK(util::read_file(cnf_path) == util::read_file(formula_path));
        std::string replay;
        if (C.second) replay = run_rup(C, cnf_path, util::join(sat_folder(C, original), "solver.drup"));
        else replay = "producer RUP replay not run; see formula verification record\n";
        (void)util::sha256_file(util::join(C.data(original.c_str()), "problem.cnf.xz"));
        (void)util::sha256_file(util::join(C.data(original.c_str()), "result.json"));
        std::cout << "T12 NEXT " << name << " " << strip(replay) << "\n" << std::flush;
    }
    touch(C, {"T12_COMPLETE_FREEPART_PROOF.md", "T12_FRONTIER_PROOF.md", "alpha4_triangle_free_catalog.json", "t12_next_frontier_exact_duals.json", "rup_check.cpp"});
    return "EXACT_T12_NEXT_FRONTIER_EXCLUSIONS_PASS";
}

std::string rule_k4_attachments(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(digest(L) == D6);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    CK(lower_at(L, 21, 5, 54) == 9);
    CK(q4(L, 17) == 11);
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a < 4; ++a)
        for (int b = a + 1; b < 4; ++b) pairs.push_back({a, b});
    i64 maximum = 0, matchings = 0;
    for (int mask = 0; mask < (1 << pairs.size()); ++mask) {
        int incidence[4] = {0, 0, 0, 0}, chosen = 0;
        for (size_t i = 0; i < pairs.size(); ++i)
            if (mask >> i & 1) {
                ++incidence[pairs[i].first];
                ++incidence[pairs[i].second];
                ++chosen;
            }
        if (*std::max_element(incidence, incidence + 4) <= 1) {
            maximum = std::max<i64>(maximum, chosen);
            ++matchings;
        }
    }
    CK(maximum == 2 && matchings == 10);
    std::vector<i64> ks;
    for (i64 k = 0; k < 5; ++k)
        if (k == 0 || k - 1 <= 1) ks.push_back(k);
    CK(ks == std::vector<i64>({0, 1, 2}));
    touch(C, {"T13_K4_ATTACHMENTS_PROOF.md"});
    return "EXACT_T13_K4_ATTACHMENT_CAPACITY_PASS";
}

// the connected-nonadjacency argument shared by W289 and the three-fours lemma:
// seen = closure of {vertices[0]} under the nonadjacency edges among `vertices`
bool connected_through(const std::vector<i64>& vertices, const std::vector<std::pair<i64, i64>>& nonedges) {
    std::set<i64> seen = {vertices.at(0)};
    while (true) {
        std::set<i64> extra;
        for (const auto& [a, b] : nonedges) {
            if (seen.count(a)) extra.insert(b);
            if (seen.count(b)) extra.insert(a);
        }
        bool inside = true;
        for (i64 x : extra) inside = inside && seen.count(x);
        if (inside) break;
        seen.insert(extra.begin(), extra.end());
    }
    return seen == std::set<i64>(vertices.begin(), vertices.end());
}

std::string rule_w289(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(digest(L) == D6);
    catalog_verify(C.cat);
    Cover13 cov = cover_w289(C, L);
    const FloorMap& Q = cov.Q;
    CK(Q.at({17, 4}) == 11 && Q.at({16, 4}) == 9 && Q.at({13, 3}) == 11 && Q.at({14, 3}) == 14);
    CK(4 - 13 + Q.at({17, 4}) == 2 && 13 - Q.at({17, 4}) == 2);
    CK(20 < 3 * 13 && 5 + 3 * (13 - 10) < 15);
    for (size_t i = 0; i < 6; ++i) {
        const FreeCase& z = cov.cases.at(i);
        CK(z.u == 5 && z.h == 17 && z.catalog_graph == 12);
        CK(count_of(z.ambient, 5) == (i == 0 ? 0 : 1));
        std::vector<i64> vertices;
        for (i64 v = 0; v < (i64)z.ambient.size(); ++v)
            if (z.ambient[v] == 4) vertices.push_back(v);
        CK(vertices.size() >= 4);
        for (i64 v : vertices) CK(z.ext[v] == 2 && z.H_incidence_budgets[v] == 2);
        std::set<std::pair<i64, i64>> es(z.u_edges.begin(), z.u_edges.end());
        std::vector<std::pair<i64, i64>> nonedges;
        for (i64 a : vertices)
            for (i64 b : vertices)
                if (a < b && !es.count({a, b})) nonedges.push_back({a, b});
        CK(connected_through(vertices, nonedges));
        CK(Q.at({14, 3}) > 13 && 13 - Q.at({13, 3}) == 2 && vertices.size() > 3);
    }
    const FreeCase& z = cov.cases.at(6);
    TypeSystem S = type_constraints(z, L, Q);
    js::Value e = read_json_file(C.data("t13_W289_case6_exact_dual.json"));
    CK(js::equal(e.at("case"), jv::i(6)) && js::equal(e.at("variables"), jv::i((i64)S.types.size())) && S.types.size() == 168 &&
       js::equal(e.at("rows"), jv::i((i64)S.b.size())) && S.b.size() == 82);
    CK(js::equal(e.at("case_sha256"), jv::s(identity(z.to_json()))));
    CK(js::equal(e.at("matrix_sha256"), jv::s(sha(canonical_system(S)))));
    Dual D = parse_dual(e.at("dual"), S.b.size());
    CK(D.rows.size() == 15);
    CK(columns_nonneg_dense(D, S.types.size(), S.A));
    CK(dot_matches(dual_dot(D, S.b), e.at("b_dot_dual"), false) && js::equal(e.at("b_dot_dual"), jv::i(-10)));
    touch(C, {"T13_W289_FREEPART_PROOF.md", "alpha4_triangle_free_catalog.json", "t13_W289_case6_exact_dual.json", "TRIANGLE_INCIDENCE_PROOF.md"});
    return "EXACT_T13_W289_FREEPART_EXCLUSION_PASS";
}

// c5_t12_freepart_rule.prove(table)
void c5_t12_prove(Ctx& C, const Lower& L) {
    CK(digest(L) == D6);
    CK(q_floor(L, 13, 3) == 11 && q_floor(L, 14, 3) == 14 && q4(L, 15) == 7 && q4(L, 16) == 9 && q4(L, 17) == 11);
    CK(lower_at(L, 21, 5, 54) == 9 && lower_at(L, 21, 5, 55) == 8);
    CK(2 + q_floor(L, 13, 3) > 12 && q_floor(L, 14, 3) > 12);
    CK(15 - 5 == 10);
    for (i64 m = 11; m < 18; ++m) CK(m + 4 * (17 - m) < 36);
    CK(36 - 10 == 26 && 4 * 4 + 3 * 3 < 26);
    std::map<i64, i64> local_caps;
    for (i64 d : {4, 5, 6}) local_caps[d] = 12 - q4(L, (int)(21 - d)) - (d - 2) + 2;
    CK(local_caps == std::map<i64, i64>({{4, 1}, {5, 2}, {6, 3}}));
    CK(std::max({local_caps[4], local_caps[5], local_caps[6]}) < 4);
    CK(comb(5 - 1, 2) == 6 && 6 > 4);
    js::Value controls = neighbor_controls(C, "triangle_one_neighbor_controls");
    CK(js::equal(controls.at("status"), jv::s("EXACT_TRIANGLE_ONE_NEIGHBOR_CONTROLS_PASS")) && js::equal(controls.at("graphs"), jv::i(32768)));
    const js::Value& nc = controls.at("neighbor_checks");
    CK(nc.is_number() && ((nc.is_int() && nc.num != "0" && nc.num[0] != '-') || (nc.is_float() && nc.f > 0)));
    touch(C, {"C5_T12_FREEPART_PROOF.md", "TRIANGLE_ONE_NEIGHBOR_PROOF.md", "triangle_one_neighbor_controls.cpp"});
}

std::string rule_w283(Ctx& C) {
    const Lower& L = C.t6.lower;
    const std::vector<std::pair<std::string, Profile>> PROFILES = {
        {"W283_zero_anchor", prof({{6, 15}, {5, 4}, {4, 3}})}, {"W283_one_anchor", prof({{7, 1}, {6, 12}, {5, 7}, {4, 2}})},
        {"W283_two_anchor", prof({{7, 2}, {6, 9}, {5, 10}, {4, 1}})}, {"W283_three_anchor", prof({{7, 3}, {6, 6}, {5, 13}})}};
    const std::vector<i64> COUNTS = {1, 188, 803, 279};
    // t12_W283_type_reduction.verify
    CK(digest(L) == D6);
    catalog_verify(C.cat);
    Cover cov = cover_t12(C, L, 13);
    assert_cover_complete(cov);
    CK(cov.Q.at({17, 4}) == 11 && cov.Q.at({16, 4}) == 9);
    CK(4 - 12 - (12 - cov.Q.at({17, 4})) + cov.Q.at({17, 4}) == 2);
    CK(13 * (5 - 12 + cov.Q.at({16, 4})) + 6 * 1 + 3 * 2 == 38 && 38 > 36);
    js::Value dj = read_json_file(C.data("t12_W283_exact_duals.json"));
    const js::Value& data = dj.at("profiles");
    {
        std::set<std::string> have(data.keys.begin(), data.keys.end()), want;
        for (const auto& [name, p] : PROFILES) want.insert(name);
        CK(have == want);
    }
    i64 checked = 0;
    for (size_t k = 0; k < PROFILES.size(); ++k) {
        const auto& [name, profile] = PROFILES[k];
        std::vector<i64> ids;
        for (i64 i = 0; i < (i64)cov.cases.size(); ++i)
            if (count_of(cov.cases[i].ambient, 4) <= count_of(profile, 4) && count_of(cov.cases[i].ambient, 5) <= count_of(profile, 5)) ids.push_back(i);
        std::vector<i64> remaining = (name == "W283_one_anchor" || name == "W283_two_anchor") ? std::vector<i64>({1}) : std::vector<i64>();
        const js::Value& d = data.at(name);
        CK(eq_ints(d.at("degrees"), profile) && eq_ints(d.at("case_ids"), ids) && (i64)ids.size() == COUNTS[k] && eq_ints(d.at("remaining_graph_cases"), remaining));
        const js::Value& certs = d.at("certificates");
        CK(js::equal(cases_of(certs), jv::ints(without(ids, remaining))));
        for (const js::Value& e : certs.arr) {
            t12_certificate(C, cov, L, case_ix(e.at("case"), cov.cases.size()), profile, e, Kind::Complete);
            ++checked;
        }
    }
    CK(checked == 1269);
    touch(C, {"T12_W283_TYPE_REDUCTION.md", "T12_COMPLETE_FREEPART_PROOF.md", "t12_W283_exact_duals.json", "alpha4_triangle_free_catalog.json"});
    // c5_t12_freepart_rule.prove(table, ...)
    c5_t12_prove(C, L);
    return "EXACT_T12_W283_ALL_PROFILES_EXCLUSION_PASS";
}

std::string rule_w288_easy(Ctx& C) {
    const Lower& L = C.t6.lower;
    CK(digest(L) == D6);
    CK(C.floors[20] == 48 && C.floors[21] == 54 && lower_at(L, 21, 5, 54) == 9);
    FloorMap Q = minima(L);
    CK(Q.at({17, 4}) == 11 && Q.at({16, 4}) == 9 && Q.at({15, 4}) == 7 && Q.at({14, 3}) == 14 && Q.at({13, 3}) == 11);
    catalog_verify(C.cat);
    OrderedCounter counts;
    std::vector<std::array<i64, 2>> keep;
    std::vector<i64> keep_ext;
    for (int u = 1; u <= 6; ++u) {
        i64 h = 22 - u;
        const auto& graphs = C.cat.levels.at(u).graphs;
        for (i64 gi = 0; gi < (i64)graphs.size(); ++gi) {
            const auto& adj = graphs[gi];
            ++counts["graphs"];
            std::vector<i64> ext;
            for (unsigned x : adj) ext.push_back(4 - bit_count(x));
            bool bad = false;
            for (i64 k : ext)
                if (!(0 <= k && k <= 2)) bad = true;
            if (bad) { ++counts["degree_rejected"]; continue; }
            bool rejected = false;
            for (unsigned I = 1; I < (1u << u) && !rejected; ++I) {
                bool independent = true;
                for (int v = 0; v < u && independent; ++v)
                    if ((I >> v & 1) && (adj[v] & I)) independent = false;
                if (!independent) continue;
                i64 r = 0, mx = 0, sm = 0;
                bool first = true;
                for (int v = 0; v < u; ++v)
                    if (I >> v & 1) {
                        r += ext[v] > 0 ? 1 : 0;
                        sm += ext[v];
                        if (first || ext[v] > mx) mx = ext[v];
                        first = false;
                    }
                i64 a = bit_count(I), w = std::min<i64>(3, r);
                bool any = false;
                for (i64 y = mx; y <= std::min(h, sm); ++y)
                    if ((r == 0 ? 0 : floordiv(y + w - 1, w)) + Q.at({(int)(h - y), (int)(5 - a)}) <= 13 && (a != 4 || h - y <= 4)) any = true;
                if (!any) { ++counts["union_rejected"]; rejected = true; }
            }
            if (!rejected) {
                keep.push_back({u, gi});
                keep_ext = ext;
                ++counts["survives_cover"];
            }
        }
    }
    CK(counts_equal(counts, {{"graphs", 58}, {"degree_rejected", 49}, {"union_rejected", 8}, {"survives_cover", 1}}));
    CK(keep.size() == 1 && keep[0][0] == 5 && keep[0][1] == 12 && keep_ext == std::vector<i64>(5, 2));
    const auto& adj = C.cat.levels.at(5).graphs.at(12);
    std::vector<std::pair<i64, i64>> nonedges;
    for (i64 a = 0; a < 5; ++a)
        for (i64 b = a + 1; b < 5; ++b)
            if (!(adj[a] >> b & 1)) nonedges.push_back({a, b});
    {
        std::set<i64> seen = {0};
        while (true) {
            std::set<i64> more;
            for (const auto& [a, b] : nonedges) {
                if (seen.count(b)) more.insert(a);
                if (seen.count(a)) more.insert(b);
            }
            bool inside = true;
            for (i64 x : more) inside = inside && seen.count(x);
            if (inside) break;
            seen.insert(more.begin(), more.end());
        }
        CK(seen.size() == 5 && Q.at({14, 3}) > 13 && 13 - Q.at({13, 3}) == 2);
    }
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a < 4; ++a)
        for (int b = a + 1; b < 4; ++b) pairs.push_back({a, b});
    std::vector<std::array<std::pair<int, int>, 2>> perfect;
    for (size_t i = 0; i < pairs.size(); ++i)
        for (size_t j = i + 1; j < pairs.size(); ++j) {
            const auto &p = pairs[i], &q = pairs[j];
            if (p.first != q.first && p.first != q.second && p.second != q.first && p.second != q.second) perfect.push_back({p, q});
        }
    CK(perfect.size() == 3);
    for (const auto& matching : perfect) {
        std::map<int, int> partner;
        for (const auto& [a, b] : matching) { partner[a] = b; partner[b] = a; }
        CK(partner.size() == 4);
        for (int i = 0; i < 4; ++i) {
            std::set<int> rest = {0, 1, 2, 3};
            rest.erase(i);
            rest.erase(partner.at(i));
            CK(rest.size() == 2);
        }
    }
    i64 d5 = 13 - Q.at({16, 4}) - 4, d6 = 13 - Q.at({15, 4}) - 4, d62 = 13 - Q.at({15, 4}) - 5, d4 = 13 - Q.at({17, 4});
    CK(d5 == 0 && d6 == 2 && d62 == 1 && d4 == 2);
    CK(6 * 2 + 2 * 1 + 4 * 2 == 22 && 3 * (13 - 4 - 2) == 21);
    CK(4 * 2 + 2 * 1 + 2 * 1 + 4 * 2 < 21);
    CK(6 * 2 + 2 * 1 + 2 * 2 + 2 * 1 < 21);
    i64 neighborhood_pairs = 0;
    for (size_t i = 0; i < pairs.size(); ++i)
        for (size_t j = i + 1; j < pairs.size(); ++j) {
            std::set<int> un = {pairs[i].first, pairs[i].second, pairs[j].first, pairs[j].second};
            int common = (pairs[i].first == pairs[j].first) + (pairs[i].first == pairs[j].second) + (pairs[i].second == pairs[j].first) + (pairs[i].second == pairs[j].second);
            CK(un.size() >= 3 && common <= 1);
            ++neighborhood_pairs;
        }
    CK(neighborhood_pairs == 15);
    touch(C, {"T13_W288_EASY_PROFILES.md", "T13_W289_FREEPART_PROOF.md", "T13_K4_ATTACHMENTS_PROOF.md", "alpha4_triangle_free_catalog.json"});
    return "EXACT_T13_W288_TWO_PROFILES_EXCLUSION_PASS";
}

// t13_W288_three_fours_rule.prove_case (case 22)
void three_fours_case(const FreeCase& z, const FloorMap& Q) {
    CK(z.T == 13 && z.u == 5 && z.h == 17);
    std::set<std::pair<i64, i64>> es(z.u_edges.begin(), z.u_edges.end());
    CK(es.size() == 5);
    for (i64 v = 0; v < 5; ++v) {
        i64 deg = 0;
        for (const auto& e : es) deg += (e.first == v || e.second == v) ? 1 : 0;
        CK(deg == 2);
    }
    std::vector<i64> fours;
    for (i64 v = 0; v < (i64)z.ambient.size(); ++v)
        if (z.ambient[v] == 4) fours.push_back(v);
    CK(fours.size() == 3);
    for (i64 v : fours) CK(z.ext[v] == 2 && z.H_incidence_budgets[v] == 2);
    std::vector<std::pair<i64, i64>> nonedges;
    for (size_t i = 0; i < fours.size(); ++i)
        for (size_t j = i + 1; j < fours.size(); ++j)
            if (!es.count({fours[i], fours[j]})) nonedges.push_back({fours[i], fours[j]});
    CK(connected_through(fours, nonedges));
    CK(Q.at({17, 4}) == 11 && Q.at({14, 3}) == 14 && Q.at({13, 3}) == 11 && Q.at({9, 2}) == 12);
    i64 placements = 0;
    for (std::array<int, 2> b : {std::array<int, 2>{2, 3}, std::array<int, 2>{3, 2}})
        for (std::array<int, 2> c : {std::array<int, 2>{4, 5}, std::array<int, 2>{5, 4}}) {
            std::set<int> t1 = {0, b[0], c[0]}, t2 = {1, b[1], c[1]}, un = t1;
            un.insert(t2.begin(), t2.end());
            CK(un.size() == 6 && t1.size() == 3 && t2.size() == 3);
            for (int pa = 0; pa < 3; ++pa)
                for (int pb = pa + 1; pb < 3; ++pb) {
                    std::set<int> removed = {2 * pa, 2 * pa + 1, 2 * pb, 2 * pb + 1};
                    bool hit1 = false, hit2 = false;
                    for (int x : t1) hit1 = hit1 || removed.count(x);
                    for (int x : t2) hit2 = hit2 || removed.count(x);
                    CK(hit1 && hit2);
                    std::set<int> rest = {0, 1, 2, 3, 4, 5};
                    for (int x : removed) rest.erase(x);
                    CK(rest.size() == 2);
                }
            ++placements;
        }
    CK(placements == 4 && 13 - 4 >= 9 && 12 > 13 - 2);
}

// t13_W288_residual_one_triangle_rule.prove_case (case 23)
void residual_case(const FreeCase& z, const FloorMap& Q) {
    CK(z.T == 13 && z.u == 5 && z.h == 17);
    CK(z.ambient == std::vector<i64>({5, 4, 5, 4, 4}));
    std::set<std::pair<i64, i64>> es(z.u_edges.begin(), z.u_edges.end());
    CK(es == std::set<std::pair<i64, i64>>({{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}}));
    CK(!es.count({3, 4}) && es.count({1, 3}) && es.count({1, 4}));
    for (i64 v : {1, 3, 4}) CK(z.ext[v] == 2 && z.H_incidence_budgets[v] == 2);
    CK(Q.at({8, 2}) == 8 && Q.at({9, 2}) == 12 && Q.at({12, 3}) == 8 && Q.at({14, 3}) == 14 && Q.at({17, 4}) == 11);
    for (i64 d = 0; d < 4; ++d) CK(12 - d >= 9);
    CK(5 - 1 >= 4);
    CK(11 - Q.at({8, 2}) - 4 + 2 == 1);
    std::vector<i64> mult3;
    for (i64 m = 1; m < 14; ++m)
        if (m % 3 == 0) mult3.push_back(m);
    CK(mult3 == std::vector<i64>({3, 6, 9, 12}));
    CK(3 - 1 < 4 && 4 * (4 - 1 - (6 - 1 - 4)) / 2 == 4 && 4 > 1);
    CK(9 / 3 < Q.at({9, 2}) && 9 < 13 && 12 / 3 < Q.at({12, 3}));
    std::vector<std::pair<int, int>> all_edges;
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b) all_edges.push_back({a, b});
    i64 checked = 0;
    cnfb::combos(0, (int)all_edges.size(), 3, [&](const std::vector<int>& removed_ix) {
        int hit[6] = {0, 0, 0, 0, 0, 0};
        for (int ix : removed_ix) { ++hit[all_edges[ix].first]; ++hit[all_edges[ix].second]; }
        for (int v = 0; v < 6; ++v)
            if (hit[v] != 1) return;
        std::set<int> removed(removed_ix.begin(), removed_ix.end());
        bool present[6][6] = {};
        int degree[6] = {0, 0, 0, 0, 0, 0};
        for (int ix = 0; ix < (int)all_edges.size(); ++ix)
            if (!removed.count(ix)) {
                present[all_edges[ix].first][all_edges[ix].second] = present[all_edges[ix].second][all_edges[ix].first] = true;
                ++degree[all_edges[ix].first];
                ++degree[all_edges[ix].second];
            }
        std::vector<std::array<int, 3>> triangles;
        for (int a = 0; a < 6; ++a)
            for (int b = a + 1; b < 6; ++b)
                for (int c = b + 1; c < 6; ++c)
                    if (present[a][b] && present[a][c] && present[b][c]) triangles.push_back({a, b, c});
        for (int v = 0; v < 6; ++v) CK(degree[v] == 4);
        CK(triangles.size() == 8);
        for (int v = 0; v < 6; ++v) {
            int inside = 0;
            for (const auto& t : triangles) inside += (t[0] == v || t[1] == v || t[2] == v) ? 1 : 0;
            CK(inside == 4);
        }
        ++checked;
    });
    CK(checked == 15);
}

std::string rule_w288_typed(Ctx& C) {
    const Lower& L = C.t6.lower;
    const std::vector<int> CNF_CASES = {0, 1, 5, 9, 32, 33};
    CK(digest(L) == D6);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    catalog_verify(C.cat);
    Cover13 cov = cover_w288(C, L);
    const std::vector<FreeCase>& cases = cov.cases;
    const FloorMap& Q = cov.Q;
    CK(counts_equal(cov.counts, {{"assignments", 15789}, {"degree_rejected", 9097}, {"union_rejected", 6485}, {"cases", 207}}));
    {
        js::Value file = read_json_file(C.data("t13_W288_three_anchor_cases_explore.json"));
        CK(canonical(cases_json(cases)) == canonical(file.at("cases")));
    }
    CK(Q.at({17, 4}) == 11 && Q.at({16, 4}) == 9 && Q.at({15, 4}) == 7);
    CK(lower_at(L, 21, 5, 54) == 9 && lower_at(L, 21, 5, 55) == 8);
    CK(4 - 13 + Q.at({17, 4}) == 2 && 13 - Q.at({17, 4}) == 2);
    CK(5 * 2 + 17 == 27 && 27 < 39 && 5 * 4 < 39);
    CK(std::max({13 - Q.at({17, 4}), 13 - Q.at({16, 4}), 13 - lower_at(L, 21, 5, 55), 13 - lower_at(L, 21, 5, 54)}) < 6);
    js::Value basic = read_json_file(C.data("t13_W288_exact_duals.json"));
    js::Value flow = read_json_file(C.data("t13_W288_edgeflow_exact_duals.json"));
    CK(js::equal(basic.at("cover_counts"), counts_json(cov.counts)) && basic.at("certificates").is_array() && basic.at("certificates").arr.size() == 170);
    {
        std::vector<i64> all = int_list(cases_of(basic.at("certificates")));
        std::vector<i64> rest = int_list(basic.at("remaining_graph_cases"));
        all.insert(all.end(), rest.begin(), rest.end());
        std::sort(all.begin(), all.end());
        std::vector<i64> want(207);
        for (i64 i = 0; i < 207; ++i) want[i] = i;
        CK(all == want);
    }
    for (const js::Value& cert : basic.at("certificates").arr) {
        const FreeCase& z = cases.at(case_ix(cert.at("case"), cases.size()));
        ScalarSystem S = neighbor_constraints(z, L, Q);
        CK(js::equal(cert.at("removed_types"), jv::ints(S.removed)) && js::equal(cert.at("variables"), jv::i((i64)S.types.size())) &&
           js::equal(cert.at("rows"), jv::i((i64)S.b.size())));
        CK(js::equal(cert.at("case_sha256"), jv::s(identity(z.to_json()))));
        CK(js::equal(cert.at("matrix_sha256"), jv::s(sha(canonical_scalar_system(S)))));
        Dual D = parse_dual(cert.at("dual"), S.b.size());
        CK(columns_nonneg_dense(D, S.types.size(), S.A));
        CK(dot_matches(dual_dot(D, S.b), cert.at("b_dot_dual"), true));
    }
    CK(js::equal(flow.at("input_cases"), basic.at("remaining_graph_cases")) && flow.at("certificates").is_array() && flow.at("certificates").arr.size() == 12);
    {
        std::vector<i64> all = int_list(cases_of(flow.at("certificates")));
        std::vector<i64> rest = int_list(flow.at("remaining_graph_cases"));
        all.insert(all.end(), rest.begin(), rest.end());
        std::sort(all.begin(), all.end());
        CK(eq_ints(basic.at("remaining_graph_cases"), all));
    }
    for (const js::Value& cert : flow.at("certificates").arr) {
        const FreeCase& z = cases.at(case_ix(cert.at("case"), cases.size()));
        FlowSystem F = flow_constraints(z, L, Q);
        size_t n = F.types.size() + F.pairs.size();
        CK(js::equal(cert.at("types"), jv::i((i64)F.types.size())) && js::equal(cert.at("variables"), jv::i((i64)n)) && js::equal(cert.at("rows"), jv::i((i64)F.rhs.size())));
        CK(js::equal(cert.at("case_sha256"), jv::s(identity(z.to_json()))));
        CK(js::equal(cert.at("matrix_sha256"), jv::s(sha(canonical_flow_system(F)))));
        Dual D = parse_dual(cert.at("dual"), F.rhs.size());
        CK(columns_nonneg_sparse(D, n, F.rows));
        CK(dot_matches(dual_dot(D, F.rhs), cert.at("b_dot_dual"), true));
    }
    js::Value maps = read_json_file(C.data("t13_W288_typed_case_maps_explore.json"));
    const js::Value& map_entries = maps.at("maps");
    CK(map_entries.is_array());
    {
        js::Value map_cases = jv::arr();
        for (const js::Value& e : map_entries.arr) map_cases.push(e.at("case"));
        CK(js::equal(map_cases, basic.at("remaining_graph_cases")));
    }
    std::map<size_t, size_t> verified;
    for (const js::Value& entry : map_entries.arr) {
        size_t cid = case_ix(entry.at("case"), cases.size()), rid = case_ix(entry.at("representative"), cases.size());
        std::vector<i64> perm = int_list(entry.at("map"));
        const FreeCase& s = cases[cid];
        const FreeCase& t = cases[rid];
        i64 u = s.u;
        std::vector<i64> sorted_perm = perm, identity_perm;
        std::sort(sorted_perm.begin(), sorted_perm.end());
        for (i64 v = 0; v < u; ++v) identity_perm.push_back(v);
        CK(sorted_perm == identity_perm && s.u == t.u);
        auto convert = [&](i64 mask) {
            i64 r = 0;
            for (i64 v = 0; v < u; ++v)
                if (mask >> v & 1) r += 1LL << perm[v];
            return r;
        };
        std::set<std::pair<i64, i64>> mapped;
        for (const auto& [a, b] : s.u_edges) mapped.insert({std::min(perm[a], perm[b]), std::max(perm[a], perm[b])});
        CK(mapped == std::set<std::pair<i64, i64>>(t.u_edges.begin(), t.u_edges.end()));
        auto same = [&](const std::vector<i64>& sv, const std::vector<i64>& tv) {
            for (i64 v = 0; v < u; ++v)
                if (sv.at(v) != tv.at(perm[v])) return false;
            return true;
        };
        CK(same(s.ambient, t.ambient) && same(s.ext, t.ext) && same(s.degrees_U, t.degrees_U) && same(s.H_incidence_budgets, t.H_incidence_budgets));
        std::set<i64> sind, tind(t.independent.begin(), t.independent.end());
        for (i64 m : s.independent) sind.insert(convert(m));
        CK(sind == tind);
        std::map<i64, std::vector<i64>> sal, tal;
        for (const auto& [m, ys] : s.allowed_unions) sal[convert(m)] = ys;
        for (const auto& [m, ys] : t.allowed_unions) tal[m] = ys;
        CK(sal == tal);
        CK(s.h == t.h && s.hdeg == t.hdeg && s.T == t.T && s.alphaH == t.alphaH && s.eh == t.eh);
        verified[cid] = rid;
    }
    {
        std::set<i64> reps;
        for (const auto& kv : verified) reps.insert((i64)kv.second);
        CK(eq_ints(maps.at("representatives"), std::vector<i64>(reps.begin(), reps.end())));
    }
    std::vector<i64> remaining;
    {
        std::set<i64> rem;
        for (i64 i : int_list(flow.at("remaining_graph_cases"))) rem.insert((i64)verified.at((size_t)i));
        remaining.assign(rem.begin(), rem.end());
    }
    CK(remaining == std::vector<i64>({0, 1, 5, 9, 22, 23, 32, 33}));
    // the two analytic cases (t13_W288_three_fours_rule.prove, t13_W288_residual_one_triangle_rule.prove)
    {
        js::Value file = read_json_file(C.data("t13_W288_three_anchor_cases_explore.json"));
        CK(canonical(cases_json(cases)) == canonical(file.at("cases")));   // the modules read these cases from the file
    }
    three_fours_case(cases.at(22), Q);
    residual_case(cases.at(23), Q);
    {
        js::Value controls = neighbor_controls(C, "residual_one_triangle_controls");
        CK(js::equal(controls.at("status"), jv::s("EXACT_TRIANGLE_ONE_NEIGHBOR_CONTROLS_PASS")) && js::equal(controls.at("graphs"), jv::i(32768)) &&
           js::equal(controls.at("neighbor_checks"), jv::i(116280)));
    }
    // the six graph cases: formulas, the completed independent RUP receipt, the stored replay logs
    js::Value certified;
    {
        std::string prior = util::read_file(C.root("d4_t13_W288_six_graphs_independent_audit.json"));
        CK(sha(prior) == "230c8f00b414432254613ef9fb2c329e8bd9b80902c1f99145f87a5083b45e61");
        certified = js::parse(prior);
    }
    CK(js::equal(certified.at("status"), jv::s("INDEPENDENT_T13_W288_SIX_GRAPH_REFUTATIONS_PASS")));
    const js::Value& replays = certified.at("fresh_RUP_replays");
    {
        js::Value rc = jv::arr();
        CK(replays.is_array());
        for (const js::Value& z : replays.arr) rc.push(z.at("case"));
        CK(eq_ints(rc, std::vector<i64>(CNF_CASES.begin(), CNF_CASES.end())));
    }
    {
        const js::Value& ins = certified.at("input_sha256");
        CK(ins.is_object());
        for (size_t k = 0; k < ins.keys.size(); ++k) {
            const std::string& name = ins.keys[k];
            if (name.size() > 3 && name.compare(name.size() - 3, 3, ".py") == 0) CK(former_w288_digest_matches(name, ins.vals[k]));
            else CK(js::equal(ins.vals[k], jv::s(util::sha256_file(C.data(name.c_str())))));
        }
    }
    if (C.second) ensure_rup_checker(C);
    for (int cid : CNF_CASES) {
        BuiltCnf built = build_w288_cnf(cases.at(cid), L, Q);
        std::string text = built.cnf.text();
        std::string path = util::join(C.scratch, "w288_case" + std::to_string(cid) + ".cnf");
        util::write_file(path, text);
        std::string original = "t13_W288_typed_v2_case" + std::to_string(cid) + "_search";
        CK(util::read_file(path) == util::read_file(util::join(sat_folder(C, original), "problem.cnf")));
        const js::Value* known = nullptr;
        for (const js::Value& z : replays.arr)
            if (js::equal(z.at("case"), jv::i(cid))) { known = &z; break; }
        if (!known) throw py::RuntimeError("StopIteration");
        CK(js::equal(known->at("cnf_sha256"), jv::s(sha(util::read_file(path)))));
        CK(js::equal(known->at("variables"), jv::i(built.cnf.nv)) && js::equal(known->at("clauses"), jv::i((i64)built.cnf.clauses.size())) &&
           js::equal(known->at("types"), jv::i((i64)built.types.size())));
        std::string prior_log = util::join(C.root("t13_W288_independent_graphs"), ("case" + std::to_string(cid) + ".rup.log").c_str());
        std::string log_text = util::read_file(prior_log);
        CK(js::equal(known->at("replay_log_sha256"), jv::s(sha(log_text))));
        CK(js::equal(known->at("rup"), jv::s(strip(log_text))) && known->at("rup").s.compare(0, 9, "RUP PASS ") == 0);
        std::string replay_text = log_text;
        if (C.second) replay_text = run_rup(C, path, util::join(sat_folder(C, original), "solver.drup"));
        (void)util::sha256_file(util::join(C.data(original.c_str()), "problem.cnf.xz"));
        std::cout << "T13 W288 graph case " << cid << " " << strip(replay_text) << "\n" << std::flush;
    }
    {
        std::vector<i64> all(CNF_CASES.begin(), CNF_CASES.end());
        all.push_back(22);
        all.push_back(23);
        std::sort(all.begin(), all.end());
        CK(all == remaining);
    }
    touch(C, {"T13_W288_TYPED_PROOF.md", "alpha4_triangle_free_catalog.json", "rup_check.cpp", "TRIANGLE_ONE_NEIGHBOR_PROOF.md", "T13_W288_THREE_FOURS_PROOF.md",
              "T13_W288_RESIDUAL_ONE_TRIANGLE_PROOF.md", "triangle_one_neighbor_controls.cpp", "t13_W288_exact_duals.json", "t13_W288_edgeflow_exact_duals.json"});
    return "EXACT_T13_W288_THREE_ANCHOR_EXCLUSION_PASS";
}

// e62_t12_eight_fours_rule.prove
std::string rule_e62_t12(Ctx& C) {
    const Lower& L = C.t7.lower;
    CK(digest(L) == D7);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    FloorMap Q = minima(L);
    OrderedCounter count;
    i64 rejects = 0, transcript = 0, kept = 0;
    for (int u = 1; u < 10; ++u) {
        i64 h = 22 - u;
        const auto& graphs = C.cat.levels.at(u).graphs;
        for (const auto& adj : graphs) {
            std::vector<i64> ds;
            for (unsigned a : adj) ds.push_back(bit_count(a));
            std::vector<unsigned> inds;
            for (unsigned s = 1; s < (1u << u); ++s) {
                bool ok = true;
                for (int v = 0; v < u && ok; ++v)
                    if ((s >> v & 1) && (adj[v] & s)) ok = false;
                if (ok) inds.push_back(s);
            }
            for (i64 five = -1; five < u; ++five) {
                std::vector<i64> ambient(u, 4);
                if (five >= 0) ambient[five] = 5;
                if (count_of(ambient, 4) > 8) continue;
                ++count["assignments"];
                std::vector<i64> ext(u), bud(u);
                for (int v = 0; v < u; ++v) {
                    ext[v] = ambient[v] - ds[v];
                    bud[v] = 12 - Q.at({(int)(21 - ambient[v]), 4});
                }
                bool bad = false;
                for (int v = 0; v < u; ++v)
                    if (ext[v] < 0 || ext[v] > bud[v]) bad = true;
                if (bad) { ++count["degree_rejected"]; ++transcript; continue; }
                bool rejected = false;
                for (unsigned I : inds) {
                    i64 a = bit_count(I), r = 0, mx = 0, sm = 0;
                    bool first = true;
                    for (int v = 0; v < u; ++v)
                        if (I >> v & 1) {
                            r += ext[v] > 0 ? 1 : 0;
                            sm += ext[v];
                            if (first || ext[v] > mx) mx = ext[v];
                            first = false;
                        }
                    bool any = false;
                    i64 w = std::min<i64>(3, r);
                    for (i64 y = mx; y <= std::min(h, sm); ++y) {
                        i64 hit = r == 0 ? 0 : floordiv(y + w - 1, w);
                        if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 12 && (a != 4 || h - y <= 4)) { any = true; break; }
                    }
                    if (!any) { ++count["union_rejected"]; ++rejects; ++transcript; rejected = true; break; }
                }
                if (!rejected) { ++kept; ++transcript; ++count["kept"]; }
            }
        }
    }
    CK(Q.at({17, 4}) == 11 && Q.at({16, 4}) == 9 && Q.at({9, 2}) == 13 && Q.at({13, 3}) == 13);
    CK(lower_at(L, 21, 5, 54) == 9 && lower_at(L, 21, 5, 55) == 8 && lower_at(L, 21, 5, 56) == 7);
    CK(1 + 4 - 2 > 1 && 4 * 1 + 3 < 36);
    std::map<i64, i64> caps = {{4, 12 - Q.at({17, 4})}, {5, 12 - Q.at({16, 4})}, {6, 12 - lower_at(L, 21, 5, 56)}, {7, 12 - lower_at(L, 21, 5, 55)}, {8, 12 - lower_at(L, 21, 5, 54)}};
    CK(caps == std::map<i64, i64>({{4, 1}, {5, 3}, {6, 5}, {7, 4}, {8, 3}}));
    i64 biggest = 0;
    for (const auto& kv : caps) biggest = std::max(biggest, kv.second);
    CK(biggest < 6);
    CK(counts_equal(count, {{"assignments", 5146}, {"degree_rejected", 4945}, {"union_rejected", 201}}));
    CK(rejects == 201 && transcript == 5146 && kept == 0);
    catalog_verify(C.cat);
    touch(C, {"E62_T12_EIGHT_FOURS_PROOF.md", "alpha4_triangle_free_catalog.json", "TRIANGLE_ONE_NEIGHBOR_PROOF.md"});
    return "EXACT_E62_T12_EIGHT_FOURS_EXCLUSION_PASS";
}

std::string rule_w282(Ctx& C) {
    const Lower& L = C.t8.lower;
    const std::vector<std::pair<std::string, Profile>> PROFILES = {{"S8_W282_zero_anchor", prof({{6, 14}, {5, 6}, {4, 2}})},
                                                                   {"S8_W282_one_anchor", prof({{7, 1}, {6, 11}, {5, 9}, {4, 1}})},
                                                                   {"S8_W282_two_anchor", prof({{7, 2}, {6, 8}, {5, 12}})}};
    const i64 EXPECTED[3] = {26, 627, 278};
    CK(digest(L) == D8);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    Cover cov = cover_t12(C, L, 13);
    assert_cover_seed8(cov);
    const FloorMap& Q = cov.Q;
    CK(Q.at({15, 4}) == 7 && Q.at({16, 4}) == 9 && Q.at({17, 4}) == 11);
    CK(1 + 4 - 2 > 1);
    CK(12 * (5 - (12 - Q.at({16, 4}))) + 2 * (7 - 5) + 8 == 36);
    CK(12 - Q.at({15, 4}) - 6 + 2 == 1 && 6 * (6 - 1 - (8 - 1 - 6)) / 2 == 12 && 12 > 1);
    {
        std::vector<std::pair<int, int>> all_edges;
        for (int a = 0; a < 8; ++a)
            for (int b = a + 1; b < 8; ++b) all_edges.push_back({a, b});
        i64 regular = 0;
        cnfb::combos(0, (int)all_edges.size(), 4, [&](const std::vector<int>& absent) {
            int hit[8] = {};
            for (int ix : absent) { ++hit[all_edges[ix].first]; ++hit[all_edges[ix].second]; }
            for (int v = 0; v < 8; ++v)
                if (hit[v] != 1) return;
            std::set<int> gone(absent.begin(), absent.end());
            bool present[8][8] = {};
            int degree[8] = {};
            for (int ix = 0; ix < (int)all_edges.size(); ++ix)
                if (!gone.count(ix)) {
                    present[all_edges[ix].first][all_edges[ix].second] = present[all_edges[ix].second][all_edges[ix].first] = true;
                    ++degree[all_edges[ix].first];
                    ++degree[all_edges[ix].second];
                }
            int inside[8] = {};
            for (int a = 0; a < 8; ++a)
                for (int b = a + 1; b < 8; ++b)
                    for (int c = b + 1; c < 8; ++c)
                        if (present[a][b] && present[a][c] && present[b][c]) { ++inside[a]; ++inside[b]; ++inside[c]; }
            for (int v = 0; v < 8; ++v) CK(degree[v] == 6 && inside[v] == 12);
            ++regular;
        });
        CK(regular == 105);
    }
    catalog_verify(C.cat);
    js::Value dj = read_json_file(C.data("t12_W282_seed8_exact_duals.json"));
    const js::Value& data = dj.at("profiles");
    {
        std::set<std::string> have(data.keys.begin(), data.keys.end()), want;
        for (const auto& [name, p] : PROFILES) want.insert(name);
        CK(have == want);
    }
    i64 certificates = 0;
    for (size_t k = 0; k < PROFILES.size(); ++k) {
        const auto& [name, profile] = PROFILES[k];
        std::vector<i64> ids = eligible_cases(cov, profile, Kind::Seed8);
        const js::Value& d = data.at(name);
        CK(eq_ints(d.at("degrees"), profile) && eq_ints(d.at("case_ids"), ids) && (i64)ids.size() == EXPECTED[k]);
        CK(eq_ints(d.at("remaining_graph_cases"), {1}) && js::equal(cases_of(d.at("certificates")), jv::ints(without(ids, {1}))));
        for (const js::Value& e : d.at("certificates").arr) {
            t12_certificate(C, cov, L, case_ix(e.at("case"), cov.cases.size()), profile, e, Kind::Complete);
            ++certificates;
        }
        Z z = enrich_t12(C, cov.cases.at(1), profile);
        CK(z.u == 5 && z.ambient == std::vector<i64>(5, 5) && z.ext == std::vector<i64>(5, 3));
        CK(z.u_edges == std::vector<std::pair<i64, i64>>({{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}}));
    }
    CK(certificates == 928);
    c5_t12_prove(C, C.t6.lower);
    touch(C, {"T12_W282_SEED8_PROOF.md", "T12_COMPLETE_FREEPART_PROOF.md", "t12_W282_seed8_exact_duals.json", "alpha4_triangle_free_catalog.json", "TRIANGLE_ONE_NEIGHBOR_PROOF.md"});
    return "EXACT_T12_W282_THREE_PROFILES_EXCLUSION_PASS";
}

std::string rule_t14_w293(Ctx& C) {
    const Lower& L = C.t8.lower;
    const Profile PROFILE = prof({{7, 4}, {6, 11}, {5, 2}, {4, 3}, {3, 2}});
    CK(digest(L) == D8);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    FloorMap Q = minima(L);
    OrderedCounter count;
    i64 rejects = 0, transcript = 0, kept = 0;
    for (int u = 2; u < 8; ++u) {
        i64 h = 22 - u;
        const auto& graphs = C.cat.levels.at(u).graphs;
        for (const auto& adj : graphs) {
            std::vector<i64> ds;
            for (unsigned x : adj) ds.push_back(bit_count(x));
            std::vector<unsigned> inds;
            for (unsigned s = 1; s < (1u << u); ++s) {
                bool ok = true;
                for (int v = 0; v < u && ok; ++v)
                    if ((s >> v & 1) && (adj[v] & s)) ok = false;
                if (ok) inds.push_back(s);
            }
            cnfb::combos(0, u, 2, [&](const std::vector<int>& threes) {
                std::vector<int> rest;
                for (int v = 0; v < u; ++v)
                    if (v != threes[0] && v != threes[1]) rest.push_back(v);
                for (i64 nfive = std::max<i64>(0, u - 5); nfive <= std::min<i64>(2, u - 2); ++nfive)
                    cnfb::combos(0, (int)rest.size(), (int)nfive, [&](const std::vector<int>& pick) {
                        std::vector<i64> ambient(u, 4);
                        ambient[threes[0]] = ambient[threes[1]] = 3;
                        for (int ix : pick) ambient[rest[ix]] = 5;
                        CK(count_of(ambient, 3) == 2 && count_of(ambient, 4) <= 3 && count_of(ambient, 5) <= 2);
                        ++count["assignments"];
                        bool bad = false;
                        std::vector<i64> ext(u);
                        for (int v = 0; v < u; ++v) {
                            ext[v] = ambient[v] - ds[v];
                            i64 bud = 14 - Q.at({(int)(21 - ambient[v]), 4});
                            if (ext[v] < 0 || ext[v] > bud) bad = true;
                        }
                        if (bad) { ++count["degree_rejected"]; ++transcript; return; }
                        for (unsigned I : inds) {
                            i64 a = bit_count(I), r = 0, mx = 0, sm = 0;
                            bool first = true;
                            for (int v = 0; v < u; ++v)
                                if (I >> v & 1) {
                                    r += ext[v] > 0 ? 1 : 0;
                                    sm += ext[v];
                                    if (first || ext[v] > mx) mx = ext[v];
                                    first = false;
                                }
                            bool any = false;
                            i64 w = std::min<i64>(3, r);
                            for (i64 y = mx; y <= std::min(h, sm); ++y) {
                                i64 hit = r == 0 ? 0 : floordiv(y + w - 1, w);
                                if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 14) any = true;
                            }
                            if (!any) { ++count["union_rejected"]; ++rejects; ++transcript; return; }
                        }
                        ++count["kept"];
                        ++kept;
                        ++transcript;
                    });
            });
        }
    }
    CK(Q.at({18, 4}) == 14 && Q.at({17, 4}) == 11 && Q.at({16, 4}) == 9 && Q.at({9, 2}) == 13 && Q.at({13, 3}) == 14);
    CK(14 - Q.at({18, 4}) == 0 && 14 - Q.at({17, 4}) == 3 && 14 - Q.at({16, 4}) == 5);
    i64 pairs_sum = 0;
    for (i64 d : PROFILE) pairs_sum += d * (d - 1) / 2;
    CK(2 * 5 + 3 * 3 < 3 * 14 && sum(PROFILE) == 2 * 61 && pairs_sum == 293);
    CK(counts_equal(count, {{"assignments", 20808}, {"degree_rejected", 19299}, {"union_rejected", 1509}}));
    CK(rejects == 1509 && transcript == 20808 && kept == 0);
    catalog_verify(C.cat);
    touch(C, {"T14_W293_FREEPART_PROOF.md", "alpha4_triangle_free_catalog.json"});
    return "EXACT_T14_W293_FREEPART_EXCLUSION_PASS";
}

// ---------------------------------------------------------------------------------------
// structural_rules_v2.Rules and isolated_capacity_rule.Rule on the unseeded census table

struct OldQ {
    std::map<std::pair<int, int>, i64> q;
    explicit OldQ(const Lower& L) {
        for (int n = 0; n < 23; ++n)
            for (int a : {3, 4}) q[{n, a}] = q_floor(L, n, a);
    }
    i64 at(i64 n, int a) const { return q.at({(int)n, a}); }
};

bool structural_isolated(const OldQ& Q, i64 edges, const std::vector<i64>& degrees, i64 T) {
    (void)edges;
    if (degrees.size() != 22) return false;
    i64 Umax = 0;
    for (i64 d : degrees) Umax += d <= 5 ? 1 : 0;
    i64 Hmin = 22 - Umax;
    for (i64 d : degrees)
        if (Q.at(21 - d, 4) > T) return true;
    std::vector<i64> S;
    for (i64 d : degrees)
        if (Q.at(21 - d, 4) == T) S.push_back(d);
    for (i64 d : S)
        if (d + 1 > Umax) return true;
    if (Q.at(Hmin, 3) <= T) return false;
    if (S.size() > 2) return true;
    return S.size() == 2 && S[0] + S[1] > Umax;
}

bool structural_clique_bearing(const OldQ& Q, const Lower& lower, const std::vector<i64>& floors, i64 edges, const std::vector<i64>& degrees, i64 T) {
    i64 n = (i64)degrees.size();
    if (n != 22) return false;
    std::vector<i64> removed;
    for (i64 d : degrees) {
        auto it = lower.find({(int)(n - 1), 5, (int)(edges - d)});
        if (it == lower.end()) return false;
        removed.push_back(it->second);
    }
    for (i64 h = 3; h < n; ++h) {
        if (degrees[h - 2] + degrees[h - 1] + floors[n - 2] - edges < 1) continue;
        i64 removed_sum = 0;
        for (i64 i = 0; i < h; ++i) removed_sum += removed[i];
        if (removed_sum + 3 * comb(h, 3) != h * T) continue;
        std::vector<i64> sizes;
        for (i64 i = 0; i < h; ++i) sizes.push_back(degrees[i] - h + 1);
        i64 free_count = n - h - sum(sizes);
        if (*std::min_element(sizes.begin(), sizes.end()) < 0 || free_count < 0) return true;
        i64 outside = T - comb(h, 3);
        std::vector<i64> allowances;
        for (i64 i = 0; i < h; ++i) allowances.push_back(outside - Q.at(n - 1 - degrees[i], 4));
        if (*std::min_element(allowances.begin(), allowances.end()) < 0) return true;
        i64 capacity = free_count;
        for (i64 i = 0; i < h; ++i) capacity += std::min(sizes[i], allowances[i]);
        i64 required = 0;
        for (i64 i = h; i < n; ++i) required += degrees[i] >= 6 ? 1 : 0;
        if (required > capacity) return true;
    }
    return false;
}

bool structural_k4_nine(i64 edges, const std::vector<i64>& degrees, i64 T) {
    if (degrees.size() != 22 || edges != 61 || T != 9 || *std::max_element(degrees.begin(), degrees.end()) > 7 || count_of(degrees, 7) != 4) return false;
    std::vector<i64> outside(degrees.begin() + 4, degrees.end());
    i64 eligible = 0;
    for (i64 d : outside) eligible += d >= 5 ? 1 : 0;
    i64 fours = count_of(outside, 4);
    i64 capacity = 0;
    for (i64 k = 0; k < 3; ++k) capacity = std::max(capacity, eligible + k + std::min(fours, 4 * (4 - 2 * k)));
    return capacity < 16;
}

std::string rule_structural(Ctx& C) {
    const Lower& L = C.old.lower;
    OldQ Q(L);
    CK(C.floors[20] == 48 && C.floors[21] == 54);
    CK(Q.at(14, 4) == 2 && Q.at(17, 4) == 6 && Q.at(18, 4) == 8 && Q.at(19, 4) == 10);
    CK(Q.at(13, 3) == 9 && Q.at(14, 3) == 12);
    for (int e = 54; e < 58; ++e) CK(lower_at(L, 21, 5, e) >= 5);
    struct Case {
        Profile ds;
        i64 t;
    };
    const std::vector<Case> cases = {{prof({{7, 4}, {6, 14}, {4, 1}, {2, 3}}), 10},
                                     {prof({{7, 4}, {6, 11}, {4, 7}}), 8},
                                     {prof({{7, 4}, {6, 13}, {4, 1}, {3, 4}}), 9},
                                     {prof({{7, 5}, {6, 13}, {3, 1}, {2, 3}}), 11}};
    for (const Case& c : cases) {
        CK(c.ds.size() == 22 && sum(c.ds) == 122);
        CK(structural_isolated(Q, 61, c.ds, c.t) || structural_clique_bearing(Q, L, C.floors, 61, c.ds, c.t) || structural_k4_nine(61, c.ds, c.t));
    }
    touch(C, {"STRUCTURAL_RULES_V2.md"});
    return "EXACT_STRUCTURAL_RULES_V2_PASS";
}

// isolated_capacity_rule.Rule._run: the verdict only (the witness goes into a receipt)
bool allocation_excluded(const OldQ& Q, const Lower& lower, const std::vector<i64>& floors, i64 edges, const std::vector<i64>& degrees, i64 T) {
    if (degrees.size() != 22) return false;
    std::vector<i64> low;
    for (i64 d : degrees)
        if (d <= 5) low.push_back(d);
    if (low.size() > 10) return false;
    std::vector<i64> S;
    for (i64 d : low)
        if (Q.at(21 - d, 4) == T) S.push_back(d);
    if (S.empty()) return false;
    for (i64 d : degrees)
        if (Q.at(21 - d, 4) > T) return true;
    if (Q.at(22 - (i64)low.size(), 3) <= T) return false;
    if (S.size() > 2) return true;
    if (S.size() == 2 && std::min(S[0], S[1]) < 1) return true;
    i64 ns = (i64)S.size();
    i64 leaves = ns == 1 ? S[0] : sum(S) - 2;
    i64 fixed_edges = ns == 1 ? S[0] : sum(S) - 1;
    i64 minimum_U = ns + leaves;
    std::vector<i64> other = low;
    for (i64 d : S) other.erase(std::find(other.begin(), other.end(), d));
    for (i64 usize = minimum_U; usize <= (i64)low.size(); ++usize) {
        i64 h = 22 - usize;
        std::set<std::vector<i64>> seen;
        bool survives = false;
        cnfb::combos(0, (int)other.size(), (int)(usize - ns), [&](const std::vector<int>& ids) {
            if (survives) return;
            std::vector<i64> selected;
            for (int j : ids) selected.push_back(other[j]);
            std::sort(selected.begin(), selected.end());
            if (seen.count(selected)) return;
            seen.insert(selected);
            std::set<std::pair<i64, i64>> states = {{0, 0}};
            for (i64 d : selected) {
                std::vector<std::pair<i64, i64>> choices;
                for (i64 is_leaf = 0; is_leaf < 2; ++is_leaf) {
                    int alpha = (ns == 1 && is_leaf) ? 4 : 3;
                    for (i64 k = 0; k <= std::min(h, d - is_leaf); ++k)
                        if (k + Q.at(h - k, alpha) <= T) choices.push_back({is_leaf, k});
                }
                std::set<std::pair<i64, i64>> next;
                for (const auto& [used, total] : states)
                    for (const auto& [a, k] : choices)
                        if (used + a <= leaves) next.insert({used + a, total + k});
                states = next;
                if (states.empty()) break;
            }
            i64 Udegree = sum(S) + sum(selected);
            for (const auto& [used, cross] : states) {
                if (used != leaves) continue;
                i64 twice_U = Udegree - cross;
                if (twice_U < 0 || mod(twice_U, 2) != 0) continue;
                i64 EU = twice_U / 2;
                if (EU < std::max(fixed_edges, floors.at(usize)) || EU > floordiv(usize * usize, 4)) continue;
                i64 EH = edges - EU - cross;
                if (!(floors.at(h) <= EH && EH <= comb(h, 2))) continue;
                auto it = lower.find({(int)h, 4, (int)EH});
                i64 floor_bound = it == lower.end() ? 1000000000000LL : it->second;
                if (floor_bound > T) continue;
                survives = true;
                return;
            }
        });
        if (survives) return false;
    }
    return true;
}

std::string rule_isolated(Ctx& C) {
    const Lower& L = C.old.lower;
    OldQ Q(L);
    CK(Q.at(18, 4) == 8 && Q.at(19, 4) == 10);
    CK(Q.at(12, 3) == 6 && Q.at(13, 3) == 9);
    const std::vector<std::pair<Profile, i64>> profiles = {{prof({{7, 3}, {6, 13}, {5, 1}, {4, 3}, {3, 2}}), 8},
                                                           {prof({{7, 3}, {6, 12}, {5, 3}, {4, 2}, {3, 2}}), 8},
                                                           {prof({{7, 3}, {6, 13}, {4, 5}, {3, 1}}), 8},
                                                           {prof({{7, 4}, {6, 14}, {3, 2}, {2, 2}}), 10}};
    for (const auto& [ds, t] : profiles) CK(allocation_excluded(Q, L, C.floors, 61, ds, t));
    touch(C, {"ISOLATED_CAPACITY_PROOF.md"});
    return "EXACT_ISOLATED_ALLOCATION_RULE_PASS";
}

// ---------------------------------------------------------------------------------------
// the driver of check_d4_census_rule_proofs.py

struct RuleEntry {
    const char* name;
    std::string (*run)(Ctx&);
};

}  // namespace

int run(const std::vector<std::string>& args) {
    bool second = false;
    std::set<std::string> only;
    for (const std::string& a : args) {
        if (a == "--second-checker") second = true;
        else only.insert(a);
    }
    if (cadical_path().empty() || !util::is_file(drat_trim_path()) || find_compiler().empty()) {
        std::cerr << "need cadical and g++ on PATH and drat-trim via DRAT_TRIM or PATH\n";
        return 1;
    }
    Ctx C;
    C.second = second;
    TempDir scratch("d4rules");
    C.scratch = scratch.path;
    {
        std::string sat = util::join(C.scratch, "sat.cnf"), fake = util::join(C.scratch, "fake.drat");
        (void)sat;
        (void)fake;
        py::require(false_refutation_rejected(C.scratch), "drat-trim accepted a false refutation");
    }
    std::vector<js::Value> sat_rows;
    for (const char* name : SAT_DIRS) {
        std::string n = name;
        bool c5 = n.find("C5") != std::string::npos, w288 = n.find("W288") != std::string::npos;
        bool needed = only.empty() || (only.count("T12_next_frontier") && c5) || (only.count("T13_W288_typed") && w288);
        if (!needed) continue;
        js::Value row = refute(C, n);
        std::cout << js::dump(row) << "\n" << std::flush;
        sat_rows.push_back(row);
    }
    const RuleEntry RULES[17] = {{"unrestricted_q22_eleven_triangles", rule_q22_eleven},
                                 {"E61_T11_freepart", rule_e61_t11},
                                 {"T12_frontier", rule_frontier},
                                 {"T12_three_anchor_W286", rule_three_anchor},
                                 {"T12_K4_direct", rule_k4_direct},
                                 {"T12_next_frontier", rule_next_frontier},
                                 {"T13_K4_attachments", rule_k4_attachments},
                                 {"E62_T11_freepart", rule_e62_t11},
                                 {"T13_W289_freepart", rule_w289},
                                 {"T12_W283_all_profiles", rule_w283},
                                 {"T13_W288_easy", rule_w288_easy},
                                 {"T13_W288_typed", rule_w288_typed},
                                 {"E62_T12_eight_fours", rule_e62_t12},
                                 {"T12_W282_all_profiles", rule_w282},
                                 {"T14_W293_freepart", rule_t14_w293},
                                 {"structural_rules_v2 (old table)", rule_structural},
                                 {"isolated_allocation (old table)", rule_isolated}};
    std::vector<std::string> done;
    for (const RuleEntry& r : RULES) {
        if (!only.empty() && !only.count(r.name)) continue;
        double start = util::now();
        std::string status = r.run(C);
        py::require(status.compare(0, 6, "EXACT_") == 0 && status.size() >= 4 && status.compare(status.size() - 4, 4, "PASS") == 0, std::string(r.name) + ": " + status);
        js::Value row = jv::obj();
        row.set("rule", jv::s(r.name));
        row.set("status", jv::s(status));
        row.set("seconds", js::Value::real(std::round((util::now() - start) * 10.0) / 10.0));
        std::cout << js::dump(row) << "\n" << std::flush;
        done.push_back(r.name);
    }
    if (!only.empty()) {
        js::Value o = jv::obj();
        o.set("status", jv::s("PARTIAL_RUN_ONLY"));
        js::Value rules = jv::arr();
        for (const std::string& n : done) rules.push(jv::s(n));
        o.set("rules", rules);
        std::cout << js::dump(o) << "\n" << std::flush;
        return 0;
    }
    py::require(done.size() == 17 && sat_rows.size() == 9);
    js::Value fin = jv::obj();
    fin.set("status", jv::s("D4_CENSUS_RULE_PROOFS_PASS"));
    fin.set("rules", jv::i(17));
    fin.set("fresh_SAT_refutations", jv::i(9));
    fin.set("false_refutation_rejected", jv::b(true));
    fin.set("proof_checker", jv::s("drat-trim"));
    fin.set("second_checker_replay", jv::s(second ? "producer rup_check on all 9 proofs" : "not run"));
    std::cout << js::dump_indent2(fin) << "\n" << std::flush;
    return 0;
}


// ---------------------------------------------------------------------------------------
// test entries: `d4graph s25_dump WHAT` (tests/digest_controls.sh runs `former_digest`)

namespace {
std::string canonical_raw(const Z& z, bool with_allowed) {
    js::Value c = jv::obj();
    c.set("u", jv::i(z.u));
    c.set("h", jv::i(z.h));
    c.set("catalog_graph", jv::i(z.catalog_graph));
    c.set("ambient", jv::ints(z.ambient));
    c.set("ext", jv::ints(z.ext));
    c.set("degrees_U", jv::ints(z.degrees_U));
    c.set("independent", jv::ints(z.independent));
    if (with_allowed) {
        js::Value al = jv::arr();
        for (const auto& [I, ys] : z.allowed) {
            js::Value pair = jv::arr();
            pair.push(jv::i(I));
            pair.push(jv::ints(ys));
            al.push(pair);
        }
        c.set("allowed_union_sizes", al);
    }
    return canonical(c);
}

std::vector<std::string> split_ws(const std::string& line) {
    std::vector<std::string> out;
    std::string cur;
    for (char ch : line) {
        if (ch == ' ' || ch == '\t') {
            if (!cur.empty()) out.push_back(cur);
            cur.clear();
        } else cur += ch;
    }
    if (!cur.empty()) out.push_back(cur);
    return out;
}
}  // namespace

int dump(const std::vector<std::string>& args) {
    py::require(!args.empty(), "s25_dump needs an argument");
    Ctx C;
    const std::string& what = args[0];
    if (what == "cover") {
        py::require(args.size() == 2, "s25_dump cover KIND");
        const std::string& kind = args[1];
        if (kind == "e61") {
            Cover c = cover_e61(C, C.t6.lower);
            std::cout << js::dump(counts_json(c.counts)) << "\n";
            for (size_t i = 0; i < c.cases.size(); ++i) std::cout << i << " " << sha(canonical_raw(c.cases[i], true)) << "\n";
        } else if (kind == "frontier" || kind == "complete" || kind == "seed8") {
            Cover c = cover_t12(C, kind == "seed8" ? C.t8.lower : C.t6.lower, kind == "frontier" ? 10 : 13);
            std::cout << js::dump(counts_json(c.counts)) << "\n";
            for (size_t i = 0; i < c.cases.size(); ++i) std::cout << i << " " << sha(canonical_raw(c.cases[i], false)) << "\n";
        } else if (kind == "w288" || kind == "w289") {
            Cover13 c = kind == "w288" ? cover_w288(C, C.t6.lower) : cover_w289(C, C.t6.lower);
            std::cout << js::dump(counts_json(c.counts)) << "\n";
            for (size_t i = 0; i < c.cases.size(); ++i) std::cout << i << " " << identity(c.cases[i].to_json()) << "\n";
        } else throw py::ValueError("unknown cover " + kind);
        return 0;
    }
    if (what == "system") {   // stdin lines: KIND CASE d1 .. d22
        std::map<std::string, Cover> covers;
        std::string line;
        while (std::getline(std::cin, line)) {
            std::vector<std::string> tok = split_ws(line);
            if (tok.size() != 24) continue;
            const std::string& kind = tok[0];
            if (!covers.count(kind)) covers[kind] = cover_t12(C, kind == "seed8" ? C.t8.lower : C.t6.lower, kind == "frontier" ? 10 : 13);
            const Cover& cov = covers[kind];
            const Lower& L = kind == "seed8" ? C.t8.lower : C.t6.lower;
            size_t idx = (size_t)std::stoll(tok[1]);
            Profile p;
            for (size_t k = 2; k < 24; ++k) p.push_back(std::stoll(tok[k]));
            try {
                Z z = enrich_t12(C, cov.cases.at(idx), p);
                TypeSystem S = constraints_t12(z, L, cov.Q, kind == "frontier" ? Kind::Frontier : Kind::Complete);
                std::cout << kind << " " << idx << " " << sha(canonical_z(z)) << " " << sha(canonical_system(S)) << "\n";
            } catch (const std::exception&) {
                std::cout << kind << " " << idx << " ERR\n";
            }
        }
        return 0;
    }
    if (what == "w288") {   // the three systems of every case of the W288 cover
        Cover13 c = cover_w288(C, C.t6.lower);
        for (size_t i = 0; i < c.cases.size(); ++i) {
            const FreeCase& z = c.cases[i];
            ScalarSystem S = neighbor_constraints(z, C.t6.lower, c.Q);
            FlowSystem F = flow_constraints(z, C.t6.lower, c.Q);
            TypeSystem T = type_constraints(z, C.t6.lower, c.Q);
            std::cout << i << " " << identity(z.to_json()) << " " << sha(canonical_scalar_system(S)) << " " << sha(canonical_flow_system(F)) << " "
                      << sha(canonical_system(T)) << "\n";
        }
        return 0;
    }
    if (what == "w289") {
        Cover13 c = cover_w289(C, C.t6.lower);
        for (size_t i = 0; i < c.cases.size(); ++i)
            std::cout << i << " " << sha(canonical_system(type_constraints(c.cases[i], C.t6.lower, c.Q))) << "\n";
        return 0;
    }
    if (what == "cnf5") {   // stdin lines: 17 degrees
        std::string line;
        while (std::getline(std::cin, line)) {
            std::vector<std::string> tok = split_ws(line);
            if (tok.empty()) continue;
            Profile h;
            for (const std::string& t : tok) h.push_back(std::stoll(t));
            try {
                BuiltCnf b = build_c5_cnf(h);
                std::cout << sha(b.cnf.text()) << " " << b.cnf.nv << " " << b.cnf.clauses.size() << "\n";
            } catch (const std::exception&) {
                std::cout << "ERR\n";
            }
        }
        return 0;
    }
    if (what == "cnf288") {   // args: case indices
        Cover13 c = cover_w288(C, C.t6.lower);
        for (size_t k = 1; k < args.size(); ++k) {
            size_t idx = (size_t)std::stoll(args[k]);
            try {
                BuiltCnf b = build_w288_cnf(c.cases.at(idx), C.t6.lower, c.Q);
                std::cout << idx << " " << sha(b.cnf.text()) << " " << b.cnf.nv << " " << b.cnf.clauses.size() << " " << b.types.size() << "\n";
            } catch (const std::exception&) {
                std::cout << idx << " ERR\n";
            }
        }
        return 0;
    }
    if (what == "rules") {   // stdin lines: KIND EDGES T d1 .. dn   (KIND S = structural_rules_v2.exclusion, A = isolated_capacity_rule.exclusion)
        OldQ Q(C.old.lower);
        std::string line;
        while (std::getline(std::cin, line)) {
            std::vector<std::string> tok = split_ws(line);
            if (tok.size() < 4) continue;
            i64 edges = std::stoll(tok[1]), T = std::stoll(tok[2]);
            Profile d;
            for (size_t k = 3; k < tok.size(); ++k) d.push_back(std::stoll(tok[k]));
            try {
                bool r = tok[0] == "S" ? (structural_isolated(Q, edges, d, T) || structural_clique_bearing(Q, C.old.lower, C.floors, edges, d, T) || structural_k4_nine(edges, d, T))
                                       : allocation_excluded(Q, C.old.lower, C.floors, edges, d, T);
                std::cout << (r ? 1 : 0) << "\n";
            } catch (const std::exception&) {
                std::cout << "ERR\n";
            }
        }
        return 0;
    }
    if (what == "former_digest") {   // s25_dump former_digest NAME SHA: 1 when SHA is the former digest of the file NAME, else 0
        py::require(args.size() == 3, "s25_dump former_digest NAME SHA");
        std::cout << (former_w288_digest_matches(args[1], jv::s(args[2])) ? 1 : 0) << "\n";
        return 0;
    }
    throw py::ValueError("unknown s25_dump entry " + what);
}

}  // namespace s25

int step25(const std::vector<std::string>& args) { return s25::run(args); }
int s25_dump(const std::vector<std::string>& args) { return s25::dump(args); }

}  // namespace d4g
