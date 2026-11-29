// Step 22: check_d4_w287.py with the producer modules it runs (t13_W287_proof_common, profile0_rule, profile1_reduction,
// profile2_rule, emptyU_analytic_rule, refinement, the four graph CNF builders and t9_W289_cnf).
//
// Differences from the Python, all stricter or neutral:
//  - the temporary receipts (empty_freepart.json, the profile result files) are not written: nothing reads them, only
//    the returned dictionaries (checked against the shipped receipts) matter;
//  - the provenance fields of the producer's result (paths and file digests of its own sources) are not rebuilt;
//  - a bool where the Python accepts isinstance(x, int) in a dual certificate is rejected;
//  - the large dual files are streamed: the `certificates` array is parsed element by element.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <iostream>
#include <set>
#include <unordered_map>

#include "bank.hpp"
#include "cnfb.hpp"
#include "fsx.hpp"
#include "jx.hpp"
#include "paths.hpp"
#include "sat.hpp"
#include "steps.hpp"
#include "t12.hpp"

namespace d4g {

namespace {

const char* const SHARP = "fd3d925f770024e44b7f991ced3882d3e7eafd82b30d208b9a65156d79a151ad";
const char* const MIDDLE = "4c992f11420e85cf7d4386bd435e8520d12c147fe2241c7806657d01eb95c34f";
const char* const V9_DIGEST = "80c7fb4c794e4bbd4aa325e3870cb8342e077a28d5422f81b9d8bbd182ec5df5";

std::vector<i64> profile_of(int index) {
    std::vector<i64> p;
    int sevens[3] = {2, 3, 4}, sixes[3] = {13, 10, 7}, fives[3] = {2, 5, 8}, fours[3] = {5, 4, 3};
    for (int i = 0; i < sevens[index]; ++i) p.push_back(7);
    for (int i = 0; i < sixes[index]; ++i) p.push_back(6);
    for (int i = 0; i < fives[index]; ++i) p.push_back(5);
    for (int i = 0; i < fours[index]; ++i) p.push_back(4);
    return p;
}

std::map<std::string, i64> counts_of(int index) {
    if (index == 0) return {{"assignments", 2480}, {"cases", 10}, {"degree_rejected", 1838}, {"union_rejected", 632}};
    if (index == 1) return {{"assignments", 67897}, {"cases", 3949}, {"degree_rejected", 22094}, {"union_rejected", 41854}};
    return {{"assignments", 129393}, {"cases", 13677}, {"degree_rejected", 15643}, {"union_rejected", 100073}};
}

std::map<std::string, i64> as_map(const OrderedCounter& c) {
    std::map<std::string, i64> m;
    for (const auto& kv : c.items) m[kv.first] = kv.second;
    return m;
}

js::Value counter_value(const OrderedCounter& c) {
    js::Value v = jv::obj();
    for (const auto& [k, n] : c.items) v.set(k, jv::i(n));
    return v;
}

bool is_ints(const js::Value& v, const std::vector<i64>& ints) { return js::equal(v, jv::ints(ints)); }

// ---------------------------------------------------------------------------------------
// data files, streamed

std::string read_any_text(const std::string& path) {   // read_any: the .xz twin when the file itself is absent
    if (!util::exists(path) && util::is_file(path + ".xz")) return xz_decompress(util::read_file(path + ".xz"));
    return util::read_file(path);
}

// A file whose top-level member `key` is a big array: the file without that array (parsed whole) and the
// elements of the array (parsed one by one). Python's json.loads keeps the last of two equal keys, so the array
// taken is the last top-level occurrence of `key`; the rest must then hold `key` only as the empty array
// (an earlier occurrence is overridden by the replaced one). A top-level key that decodes to `key` through an escape is refused.
struct Streamed {
    js::Value rest;
    std::vector<js::Value> items;
};

Streamed read_streamed(const std::string& path, const std::string& key) {
    std::string text = read_any_text(path);
    size_t n = text.size(), i = 0;
    int depth = 0;
    size_t arr_open = std::string::npos, arr_close = std::string::npos;
    auto skip_string = [&](size_t at) {   // returns the index after the closing quote
        size_t j = at + 1;
        while (j < n && text[j] != '"') j += text[j] == '\\' ? 2 : 1;
        return j + 1;
    };
    while (i < n) {
        char c = text[i];
        if (c == '"') {
            size_t end = skip_string(i);
            if (depth == 1) {
                size_t j = end;
                while (j < n && (text[j] == ' ' || text[j] == '\n' || text[j] == '\r' || text[j] == '\t')) ++j;
                if (j < n && text[j] == ':' && end - i != key.size() + 2 && text.find('\\', i) < end) {   // a spelling with an escape
                    py::require(!js::equal(js::parse(text.substr(i, end - i)), js::Value::str(key)), "the member " + key + " is spelled with an escape");
                }
                if (j < n && text[j] == ':' && text.compare(i + 1, key.size(), key) == 0 && end == i + key.size() + 2) {
                    ++j;
                    while (j < n && (text[j] == ' ' || text[j] == '\n' || text[j] == '\r' || text[j] == '\t')) ++j;
                    if (j < n && text[j] == '[') arr_open = j;
                }
            }
            i = end;
            continue;
        }
        if (c == '{' || c == '[') ++depth;
        else if (c == '}' || c == ']') --depth;
        ++i;
    }
    if (arr_open == std::string::npos) throw py::KeyError(key);
    Streamed S;
    // elements: depth-0 pieces between commas inside the array
    size_t j = arr_open + 1;
    int d = 0;
    size_t start = std::string::npos;
    bool after_comma = false;
    while (j < n) {
        char c = text[j];
        if (c == '"') {
            if (start == std::string::npos) start = j;
            after_comma = false;
            j = skip_string(j);
            continue;
        }
        if (d == 0 && c == ']') {
            if (start == std::string::npos && after_comma) throw py::ValueError("trailing comma in the certificates array");
            if (start != std::string::npos) S.items.push_back(js::parse(text.substr(start, j - start)));
            arr_close = j;
            break;
        }
        if (d == 0 && c == ',') {
            if (start == std::string::npos) throw py::ValueError("empty element in the certificates array");
            S.items.push_back(js::parse(text.substr(start, j - start)));
            start = std::string::npos;
            after_comma = true;
            ++j;
            continue;
        }
        if (c == ' ' || c == '\n' || c == '\r' || c == '\t') {
            ++j;
            continue;
        }
        if (start == std::string::npos) start = j;
        after_comma = false;
        if (c == '{' || c == '[') ++d;
        if (c == '}' || c == ']') --d;
        ++j;
    }
    if (arr_close == std::string::npos) throw py::ValueError("unterminated certificates array");
    S.rest = js::parse(text.substr(0, arr_open) + "[]" + text.substr(arr_close + 1));
    py::require(S.rest.is_object() && S.rest.contains(key) && js::equal(S.rest.at(key), jv::arr()),
                "the file holds the member " + key + " in another place");
    return S;
}

js::Value read_any_json(const std::string& path) { return js::parse(read_any_text(path)); }

// ---------------------------------------------------------------------------------------
// canonical hashes and certificate checks (t13_W287_proof_common.scalar, edgeflow)

std::string type_text(const Type3& t) { return "[" + std::to_string(t.pat) + "," + std::to_string(t.d) + "," + std::to_string(t.t) + "]"; }

std::string string_text(const std::string& s) {   // json.dumps of an ASCII label
    js::DumpOptions o;
    o.compact = true;
    return js::dump(js::Value::str(s), o);
}

std::string canonical_scalar(const ScalarSystem& S) {   // canonical({'types': types, 'A': A, 'b': b, 'labels': labels})
    std::string t = "{\"A\":[";
    for (size_t r = 0; r < S.A.size(); ++r) {
        t += r ? ",[" : "[";
        for (size_t c = 0; c < S.A[r].size(); ++c) t += (c ? "," : "") + std::to_string(S.A[r][c]);
        t += "]";
    }
    t += "],\"b\":[";
    for (size_t i = 0; i < S.b.size(); ++i) t += (i ? "," : "") + std::to_string(S.b[i]);
    t += "],\"labels\":[";
    for (size_t i = 0; i < S.labels.size(); ++i) t += (i ? "," : "") + string_text(S.labels[i]);
    t += "],\"types\":[";
    for (size_t i = 0; i < S.types.size(); ++i) t += (i ? "," : "") + type_text(S.types[i]);
    return t + "]}";
}

std::string canonical_flow(const FlowSystem& F) {   // canonical({'types','pairs','rows','b','labels'}): row keys sort as integers
    std::string t = "{\"b\":[";
    for (size_t i = 0; i < F.rhs.size(); ++i) t += (i ? "," : "") + std::to_string(F.rhs[i]);
    t += "],\"labels\":[";
    for (size_t i = 0; i < F.names.size(); ++i) t += (i ? "," : "") + string_text(F.names[i]);
    t += "],\"pairs\":[";
    for (size_t i = 0; i < F.pairs.size(); ++i) t += std::string(i ? "," : "") + "[" + std::to_string(F.pairs[i].first) + "," + std::to_string(F.pairs[i].second) + "]";
    t += "],\"rows\":[";
    for (size_t r = 0; r < F.rows.size(); ++r) {
        SparseRow row = F.rows[r];
        std::stable_sort(row.begin(), row.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
        t += r ? ",{" : "{";
        for (size_t c = 0; c < row.size(); ++c) t += std::string(c ? "," : "") + "\"" + std::to_string(row[c].first) + "\":" + std::to_string(row[c].second);
        t += "}";
    }
    t += "],\"types\":[";
    for (size_t i = 0; i < F.types.size(); ++i) t += (i ? "," : "") + type_text(F.types[i]);
    return t + "]}";
}

struct Dual {
    std::vector<i64> rows;
    std::vector<py::Q> weights;
    bool small = true;            // every weight fits in 62 bits
    std::vector<i64> w64;
};

// `len({j for j,y in yy})==len(yy) and all(isinstance(j,int) and isinstance(y,int) and 0<=j<len(b) and y>0 ...)`
Dual parse_dual(const js::Value& yy, size_t height) {
    Dual D;
    if (!yy.is_array()) throw py::TypeError("dual is not a list");
    std::set<i64> seen;
    for (const js::Value& e : yy.arr) {
        if (!e.is_array() || e.arr.size() != 2) throw py::ValueError("dual entry is not a pair");
        const js::Value& j = e.arr[0];
        const js::Value& y = e.arr[1];
        py::require(j.is_int() && y.is_int(), "dual entries are integers");
        py::Q jq = py::Q::from_integer_string(j.num), yq = py::Q::from_integer_string(y.num);
        py::require(q_fits_i64(jq) && jq.sign() >= 0 && q_to_i64(jq) < (i64)height && yq.sign() > 0, "dual entry range");
        i64 row = q_to_i64(jq);
        seen.insert(row);
        D.rows.push_back(row);
        if (q_fits_i64(yq) && q_to_i64(yq) < (1LL << 62)) D.w64.push_back(q_to_i64(yq));
        else D.small = false;
        D.weights.push_back(yq);
    }
    py::require(seen.size() == yy.arr.size(), "duplicate dual row");
    return D;
}

// sum of weight * coefficient for each of `width` columns, exact (i128 first, big rationals on overflow)
template <class Row>
std::vector<py::Q> column_sums(const Dual& D, size_t width, const Row& row_of) {
    std::vector<py::Q> out(width);
    for (size_t k = 0; k < D.rows.size(); ++k)
        row_of(D.rows[k], [&](size_t col, i64 coef) {
            if (col >= width) throw py::IndexError("list index out of range");
            out[col] += D.weights[k] * py::Q((long)coef);
        });
    return out;
}

py::Q dual_rhs(const Dual& D, const std::vector<i64>& b) {
    py::Q total;
    for (size_t k = 0; k < D.rows.size(); ++k) total += D.weights[k] * py::Q((long)b.at(D.rows[k]));
    return total;
}

bool b_dot_dual_ok(const py::Q& rhs, const js::Value& stated) {   // rhs == stated < 0
    if (!(stated.is_int() || stated.is_float() || stated.is_bool())) return false;
    py::Q s;
    try {
        s = stated.is_int() ? py::Q::from_integer_string(stated.num) : stated.is_bool() ? py::Q(stated.b ? 1 : 0) : py::Q::from_double(stated.f);
    } catch (const py::Exception&) {
        return false;
    }
    return rhs == s && s.sign() < 0;
}

enum class Module { Neighbor, Clique, Attachment };

ScalarSystem module_constraints(Module m, const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    if (m == Module::Neighbor) return neighbor_constraints(z, lower, Q);
    if (m == Module::Clique) return clique_constraints(z, lower, Q);
    return attachment_constraints(z, lower, Q);
}

i64 check_scalar(i64 index, const FreeCase& z, const Lower& lower, const FloorMap& Q, Module m, const js::Value& cert) {
    py::require(js::equal(cert.at("case"), jv::i(index)) && js::equal(cert.at("case_sha256"), jv::s(identity(z.to_json()))), "certificate case");
    ScalarSystem S = module_constraints(m, z, lower, Q);
    py::require(js::equal(cert.at("matrix_sha256"), jv::s(util::sha256_hex(canonical_scalar(S)))), "certificate matrix digest");
    py::require(js::equal(cert.at("variables"), jv::i((i64)S.types.size())) && js::equal(cert.at("rows"), jv::i((i64)S.b.size())) &&
                    js::equal(cert.at("removed_types"), jv::ints(S.removed)),
                "certificate shape");
    Dual D = parse_dual(cert.at("dual"), S.b.size());
    std::vector<py::Q> cols = column_sums(D, S.types.size(), [&](i64 row, const auto& add) {
        const std::vector<i64>& r = S.A.at(row);
        for (size_t k = 0; k < S.types.size(); ++k)
            if (r.at(k) != 0) add(k, r[k]);
    });
    for (const py::Q& c : cols) py::require(c.sign() >= 0, "dual column is negative");
    py::Q rhs = dual_rhs(D, S.b);
    py::require(b_dot_dual_ok(rhs, cert.at("b_dot_dual")), "b dot dual");
    return (i64)S.A.size() * (i64)S.types.size();
}

i64 check_edgeflow(i64 index, const FreeCase& z, const Lower& lower, const FloorMap& Q, const js::Value& cert) {
    py::require(js::equal(cert.at("case"), jv::i(index)) && js::equal(cert.at("case_sha256"), jv::s(identity(z.to_json()))), "certificate case");
    FlowSystem F = flow_constraints(z, lower, Q);
    size_t n = F.types.size() + F.pairs.size();
    py::require(js::equal(cert.at("matrix_sha256"), jv::s(util::sha256_hex(canonical_flow(F)))), "certificate matrix digest");
    py::require(js::equal(cert.at("types"), jv::i((i64)F.types.size())) && js::equal(cert.at("variables"), jv::i((i64)n)) &&
                    js::equal(cert.at("rows"), jv::i((i64)F.rhs.size())),
                "certificate shape");
    Dual D = parse_dual(cert.at("dual"), F.rhs.size());
    std::vector<py::Q> cols = column_sums(D, n, [&](i64 row, const auto& add) {
        for (const auto& [k, a] : F.rows.at(row)) add((size_t)k, a);
    });
    for (const py::Q& c : cols) py::require(c.sign() >= 0, "dual column is negative");
    py::Q rhs = dual_rhs(D, F.rhs);
    py::require(b_dot_dual_ok(rhs, cert.at("b_dot_dual")), "b dot dual");
    i64 nonzeros = 0;
    for (const SparseRow& r : F.rows) nonzeros += (i64)r.size();
    return nonzeros;
}

// ---------------------------------------------------------------------------------------
// refinement.refine and emptyU analytic rule

bool refine(const FreeCase& old, const FloorMap& Q, FreeCase& out) {   // true when refined; false (and no output) for (None, I)
    out = old;
    out.allowed_unions.clear();
    for (const auto& [I, oldys] : old.allowed_unions) {
        std::vector<i64> ks;
        for (i64 v = 0; v < old.u; ++v)
            if (I >> v & 1) ks.push_back(old.ext[v]);
        i64 a = bit_count(I), r = 0;
        for (i64 k : ks) r += k > 0 ? 1 : 0;
        i64 w = std::min<i64>(3, r);
        std::vector<i64> ys;
        i64 kmax = *std::max_element(ks.begin(), ks.end());
        for (i64 y = kmax; y <= std::min(old.h, sum(ks)); ++y)
            if ((r ? floordiv(y + w - 1, w) : 0) + Q.at({(int)(old.h - y), (int)(5 - a)}) <= 13 && (a != 4 || old.h - y <= 4)) ys.push_back(y);
        if (ys.empty()) return false;
        std::set<i64> allowed(oldys.begin(), oldys.end());
        for (i64 y : ys) py::require(allowed.count(y) > 0, "refinement must not add unions");
        out.allowed_unions.push_back({I, ys});
    }
    return true;
}

FloorMap minima_of(const Lower& lower) {   // t13_W287_proof_common.minima
    FloorMap m;
    for (int n = 0; n < 23; ++n)
        for (int a = 1; a <= 5; ++a) m[{n, a}] = q_floor(lower, n, a);
    return m;
}

void prove_empty_u(const HullTable& v9, const std::vector<i64>& floors) {   // t13_W287_emptyU_analytic_rule.prove (assertions only)
    const Paths& P = paths();
    py::require(digest(v9.lower) == V9_DIGEST);
    FloorMap Q;
    for (auto [n, a] : {std::pair<int, int>{17, 4}, {16, 4}, {15, 4}}) Q[{n, a}] = q_floor(v9.lower, n, a);
    py::require(Q.at({17, 4}) == 11 && Q.at({16, 4}) == 9 && Q.at({15, 4}) == 7 && floors.at(20) == 48 && v9.lower.at({21, 5, 54}) == 9);
    std::map<i64, i64> C;
    for (i64 d : {4, 5, 6}) C[d] = 13 - Q.at({(int)(21 - d), 4});
    py::require(C == std::map<i64, i64>({{4, 2}, {5, 4}, {6, 6}}));
    py::require(1 + 4 - 2 > C[4]);
    py::require(5 * count_of(profile_of(0), 4) + count_of(profile_of(0), 7) == 27 && 5 * count_of(profile_of(1), 4) + count_of(profile_of(1), 7) == 23);
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a < 4; ++a)
        for (int b = a + 1; b < 4; ++b) pairs.push_back({a, b});
    i64 matching_count = 0;
    for (int mask = 0; mask < 64; ++mask) {
        std::vector<std::pair<int, int>> chosen;
        for (int i = 0; i < 6; ++i)
            if (mask >> i & 1) chosen.push_back(pairs[i]);
        bool ok = true;
        for (int v = 0; v < 4; ++v) {
            int deg = 0;
            for (auto& e : chosen) deg += (e.first == v || e.second == v) ? 1 : 0;
            if (deg > 1) ok = false;
        }
        if (ok) {
            py::require(chosen.size() <= 2 && 16 - (i64)chosen.size() >= 14);
            ++matching_count;
        }
    }
    py::require(matching_count == 10 && C[5] - 5 + 2 < 3 && C[6] - 6 + 2 < 3 && 15 - 4 < 14);
    // the written proofs named in the receipt's provenance paths must exist (the Python rule files that the paths also named are gone)
    for (const char* name : {"T13_W287_EMPTY_U_ANALYTIC_PROOF.md", "TRIANGLE_ONE_NEIGHBOR_PROOF.md", "T13_K4_ATTACHMENTS_PROOF.md"})
        (void)util::sha256_file(util::join(P.cont, name));
}

// ---------------------------------------------------------------------------------------
// the CNF of t9_W289_cnf and the four graph builders

using namespace cnfb;

struct Built {
    Cnf cnf;
    std::map<std::pair<int, int>, int> var, fixed;
    std::vector<i64> degree;
    std::vector<Type3> types;
};

Built build_graph(const FreeCase& z, const Lower& lower, const FloorMap& Q, bool closed45, bool independent) {
    py::require(z.T == 13);
    if (!independent) py::require(z.u >= 0 && z.u <= 11);
    std::vector<i64> degree = z.ambient;
    degree.insert(degree.end(), z.hdeg.begin(), z.hdeg.end());
    i64 wedges = 0;
    for (i64 d : degree) wedges += comb(d, 2);
    py::require(degree.size() == 22 && sum(degree) == 122 && wedges == 287);
    ScalarSystem linear = independent ? clique_reconstruct(z, lower, Q) : clique_constraints(z, lower, Q);
    const std::vector<Type3>& types = linear.types;
    int u = (int)z.u, n = 22;
    Built B;
    B.degree = degree;
    B.types = types;
    Pool pool;
    Cnf& cnf = B.cnf;
    std::set<std::pair<int, int>> free_edges;
    for (const auto& e : z.u_edges) free_edges.insert({(int)e.first, (int)e.second});
    combos(0, u, 2, [&](const std::vector<int>& e) { B.fixed[{e[0], e[1]}] = free_edges.count({e[0], e[1]}) ? 1 : 0; });
    const i64 threshold = 14;   // producer: degree[a] + degree[c] > 13; independent: >= 14 (the same condition)
    combos(u, n, 2, [&](const std::vector<int>& e) {
        if (degree[e[0]] + degree[e[1]] >= threshold) B.fixed[{e[0], e[1]}] = 1;
    });
    combos(0, n, 2, [&](const std::vector<int>& e) {
        if (!B.fixed.count({e[0], e[1]})) B.var[{e[0], e[1]}] = pool.id("edge|" + std::to_string(e[0]) + "|" + std::to_string(e[1]));
    });
    auto edge = [&](int a, int c) -> Lit {
        std::pair<int, int> e = {std::min(a, c), std::max(a, c)};
        auto f = B.fixed.find(e);
        if (f != B.fixed.end()) return f->second ? LT : LF;
        return LV(B.var.at(e));
    };
    for (int v = 0; v < n; ++v) {
        std::vector<int> ls;
        for (const auto& [e, x] : B.var)
            if (e.first == v || e.second == v) ls.push_back(x);
        i64 constant = 0;
        for (const auto& [e, x] : B.fixed)
            if (e.first == v || e.second == v) constant += x;
        cardinality(cnf, pool, ls, degree[v] - constant, degree[v] - constant, "degree:" + std::to_string(v));
    }
    combos(0, n, 3, [&](const std::vector<int>& vs) {
        if (vs[0] < u) clause(cnf, {neg(edge(vs[0], vs[1])), neg(edge(vs[0], vs[2])), neg(edge(vs[1], vs[2]))});
    });
    std::vector<int> triangles;
    std::map<int, std::vector<int>> incident;
    for (int v = u; v < n; ++v) incident[v] = {};
    std::vector<std::vector<int>> constants;
    std::vector<std::pair<std::vector<int>, Lit>> triangle_ids;   // insertion order
    combos(u, n, 3, [&](const std::vector<int>& vs) {
        Lit es[3] = {edge(vs[0], vs[1]), edge(vs[0], vs[2]), edge(vs[1], vs[2])};
        for (const Lit& x : es)
            if (x.kind == 0) return;
        std::vector<Lit> unknown;
        for (const Lit& x : es)
            if (x.kind != 1) unknown.push_back(x);
        if (unknown.empty()) {
            constants.push_back(vs);
            triangle_ids.push_back({vs, LT});
            return;
        }
        int t = pool.id("triangle|" + std::to_string(vs[0]) + "|" + std::to_string(vs[1]) + "|" + std::to_string(vs[2]));
        triangles.push_back(t);
        triangle_ids.push_back({vs, LV(t)});
        for (const Lit& x : unknown) clause(cnf, {LV(-t), x});
        std::vector<Lit> row = {LV(t)};
        for (const Lit& x : unknown) row.push_back(neg(x));
        clause(cnf, row);
        for (int v : vs) incident[v].push_back(t);
    });
    i64 sevens = count_of(degree, 7);
    py::require((i64)constants.size() == (sevens == 2 ? 0 : sevens == 3 ? 1 : sevens == 4 ? 4 : -1), "constant triangles");
    cardinality(cnf, pool, triangles, 13 - (i64)constants.size(), 13 - (i64)constants.size(), "triangles");
    std::map<int, i64> constant_inc;
    for (int v = u; v < n; ++v) {
        i64 c = 0;
        for (const auto& vs : constants)
            if (std::find(vs.begin(), vs.end(), v) != vs.end()) ++c;
        constant_inc[v] = c;
    }
    auto high_of = [&](i64 d) -> i64 {
        if (d == 4) return 2;
        if (d == 5) return 4;
        if (d == 6) return 5;
        if (d == 7) return 4;
        throw py::KeyError(std::to_string(d));
    };
    for (const auto& [v, ts] : incident) {
        i64 d = degree[v], c = constant_inc[v];
        cardinality(cnf, pool, ts, std::max<i64>(1, d - 5) - c, high_of(d) - c, "incidence:" + std::to_string(v));
    }
    auto state = [&](int v, i64 k) -> Lit {
        i64 j = k - constant_inc[v];
        if (j <= 0) return LT;
        if (j > std::min<i64>((i64)incident[v].size(), high_of(degree[v]) - constant_inc[v] + 1)) return LF;
        std::string key = "counter|incidence:" + std::to_string(v) + "|" + std::to_string(incident[v].size()) + "|" + std::to_string(j);
        if (independent) {
            auto it = pool.ids.find(key);
            py::require(it != pool.ids.end(), "uncreated incidence counter");
            return LV(it->second);
        }
        return LV(pool.id(key));
    };
    for (int v = u; v < n; ++v) {
        bool closed = closed45 ? (degree[v] == 4 || degree[v] == 5) : degree[v] == 4;
        if (!closed) continue;
        std::vector<int> hits;
        i64 constant_hits = 0;
        for (const auto& [S, tri] : triangle_ids) {
            Lit hit;
            bool inside = std::find(S.begin(), S.end(), v) != S.end();
            if (inside) {
                hit = tri;
            } else {
                Lit es[3] = {edge(v, S[0]), edge(v, S[1]), edge(v, S[2])};
                bool any_true = false;
                for (const Lit& x : es) any_true = any_true || x.kind == 1;
                if (any_true) {
                    hit = tri;
                } else {
                    std::vector<Lit> live;
                    for (const Lit& x : es)
                        if (x.kind != 0) live.push_back(x);
                    if (live.empty()) continue;
                    hit = LV(pool.id("closed_triangle|" + std::to_string(v) + "|" + std::to_string(S[0]) + "|" + std::to_string(S[1]) + "|" + std::to_string(S[2])));
                    clause(cnf, {LV(-hit.v), tri});
                    std::vector<Lit> row = {LV(-hit.v)};
                    for (const Lit& x : live) row.push_back(x);
                    clause(cnf, row);
                    for (const Lit& x : live) clause(cnf, {hit, neg(tri), neg(x)});
                }
            }
            if (hit.kind == 1) ++constant_hits;
            else hits.push_back(hit.v);
        }
        i64 cap = closed45 ? (degree[v] == 4 ? 2 : 4) : 2;
        cardinality(cnf, pool, hits, 0, cap - constant_hits, "closed_triangle_count:" + std::to_string(v));
    }
    std::map<int, std::vector<std::pair<i64, int>>> vtypes;
    for (int v = u; v < n; ++v) {
        std::vector<std::pair<i64, int>> dd;
        for (i64 i = 0; i < (i64)types.size(); ++i) {
            const Type3& ty = types[i];
            if (ty.d != degree[v]) continue;
            int x = pool.id("type|" + std::to_string(v) + "|" + std::to_string(i));
            dd.push_back({i, x});
            for (int a = 0; a < u; ++a) clause(cnf, {LV(-x), (ty.pat >> a & 1) ? edge(a, v) : neg(edge(a, v))});
            clause(cnf, {LV(-x), state(v, ty.t)});
            clause(cnf, {LV(-x), neg(state(v, ty.t + 1))});
        }
        std::vector<Lit> row;
        for (const auto& [i, x] : dd) row.push_back(LV(x));
        clause(cnf, row);
        vtypes[v] = dd;
    }
    combos(u, n, 2, [&](const std::vector<int>& ac) {
        int a = ac[0], c = ac[1];
        for (const auto& [i, x] : vtypes[a])
            for (const auto& [j, y] : vtypes[c])
                if (!type_compatible(types[i], types[j], Q, 13, independent)) clause(cnf, {neg(edge(a, c)), LV(-x), LV(-y)});
    });
    for (int a = 0; a < u; ++a) {
        std::vector<int> weighted;
        for (int v = u; v < n; ++v)
            for (i64 k = 1; k <= high_of(degree[v]); ++k) {
                int y = pool.id("free_weight|" + std::to_string(a) + "|" + std::to_string(v) + "|" + std::to_string(k));
                weighted.push_back(y);
                Lit e = edge(a, v), ss = state(v, k);
                clause(cnf, {LV(-y), e});
                clause(cnf, {LV(-y), ss});
                clause(cnf, {LV(y), neg(e), neg(ss)});
            }
        cardinality(cnf, pool, weighted, 0, z.H_incidence_budgets.at(a), "free_weight_sum:" + std::to_string(a));
    }
    combos(0, n, 6, [&](const std::vector<int>& vs) {
        std::vector<Lit> row;
        for (int p = 0; p < 6; ++p)
            for (int q = p + 1; q < 6; ++q) row.push_back(edge(vs[p], vs[q]));
        clause(cnf, row);
    });
    for (int a = u; a + 1 < n; ++a) {
        int c = a + 1;
        if (degree[a] != degree[c]) continue;
        for (const auto& [i, x] : vtypes[a])
            for (const auto& [j, y] : vtypes[c])
                if (i > j) clause(cnf, {LV(-x), LV(-y)});
    }
    return B;
}

bool same_built(const Built& a, const Built& b) {
    return a.cnf.nv == b.cnf.nv && a.cnf.clauses == b.cnf.clauses && a.var == b.var && a.fixed == b.fixed && a.degree == b.degree && a.types == b.types;
}

// ---------------------------------------------------------------------------------------
// check_d4_w287.py

js::Value refute(const std::string& formula, const std::string& label) {
    double start = util::now();
    std::string proof = formula.substr(0, formula.size() - 4) + ".drat";   // with_suffix('.drat')
    SolveResult r = solve_and_check(formula, proof, true, 50000);
    util::remove_file(proof);
    js::Value row = jv::obj();
    row.set("case", jv::s(label));
    row.set("cnf_sha256", jv::s(util::sha256_file(formula)));
    row.set("proof_bytes", jv::i((i64)r.proof_bytes));
    record_sat_evidence(row, r);
    row.set("seconds", js::Value::real(std::round((util::now() - start) * 10.0) / 10.0));
    std::cout << js::dump(row) << "\n" << std::flush;
    return row;
}

struct Context {
    HullTable table, middle, v9;
    std::vector<i64> floors;
    Catalog cat;
    std::string work;
    js::Value seed_receipt;
};

struct Begun {
    std::vector<FreeCase> cases;
    OrderedCounter counts;
    FloorMap Q, S;
};

Begun begin(int index, const Context& C, const std::string& out) {
    util::mkdir_new(out);
    py::require(C.floors.at(20) == 48 && C.floors.at(21) == 54);
    py::require(digest(C.table.lower) == SHARP);
    py::require(digest(C.middle.lower) == MIDDLE);
    for (const auto& [key, value] : C.middle.lower) py::require(C.table.lower.at(key) >= value, "sharp table below the middle table");
    CoverResult cover = free_part_cover(C.middle.lower, profile_of(index), C.cat);
    py::require(as_map(cover.counts) == counts_of(index), "cover counts");
    (void)catalog_verify(C.cat);
    prove_empty_u(C.v9, C.floors);
    py::require(!cover.cases.empty() && cover.cases[0].u == 0);
    for (size_t i = 1; i < cover.cases.size(); ++i) py::require(cover.cases[i].u > 0);
    Begun B;
    B.cases = cover.cases;
    B.counts = cover.counts;
    B.Q = cover.Q;
    B.S = minima_of(C.table.lower);
    return B;
}

std::string data_path(const char* name) { return util::join(paths().cont, name); }

js::Value stats_json(std::initializer_list<std::pair<const char*, i64>> items) {
    js::Value v = jv::obj();
    for (const auto& kv : items) v.set(kv.first, jv::i(kv.second));
    return v;
}

js::Value prove_profile0(const Context& C, const std::string& out) {
    Begun B = begin(0, C, out);
    const Lower& mid = C.middle.lower;
    std::set<i64> covered = {0};
    i64 entries = 0, sparse = 0;
    std::string base = data_path("t13_W287_profile0_type_duals.json");
    Streamed a = read_streamed(base, "certificates");
    for (const js::Value& cert : a.items) {
        i64 i = cert.at("case").as_i64();
        py::require(!covered.count(i));
        entries += check_scalar(i, B.cases.at(i), mid, B.Q, Module::Neighbor, cert);
        covered.insert(i);
    }
    py::require(a.items.size() == 6 && is_ints(a.rest.at("remaining_graph_cases"), {0, 1, 2, 3}));
    Streamed b = read_streamed(data_path("t13_W287_profile0_edgeflow_duals.json"), "certificates");
    for (const js::Value& cert : b.items) {
        i64 i = cert.at("case").as_i64();
        py::require(!covered.count(i));
        sparse += check_edgeflow(i, B.cases.at(i), mid, B.Q, cert);
        covered.insert(i);
    }
    py::require(b.items.size() == 1 && is_ints(b.rest.at("remaining_graph_cases"), {0, 1, 2}));
    Streamed d = read_streamed(data_path("t13_W287_profile0_sharp_seed_duals.json"), "certificates");
    for (const js::Value& cert : d.items) {
        i64 i = cert.at("case").as_i64();
        py::require(!covered.count(i));
        FreeCase z;
        py::require(refine(B.cases.at(i), B.S, z), "refinement rejected a union");
        entries += check_scalar(i, z, C.table.lower, B.S, Module::Clique, cert);
        covered.insert(i);
    }
    py::require(d.items.size() == 1 && !truthy(d.rest.at("union_rejected")) && is_ints(d.rest.at("remaining_graph_cases"), {1, 3}));
    // graph_replay of case 1: the producer's closed-four CNF, refuted afresh
    std::vector<js::Value> refs;
    {
        Built built = build_graph(B.cases.at(1), mid, B.Q, false, false);
        std::string formula = util::join(out, "case1.cnf");
        util::write_file(formula, built.cnf.text());
        refs.push_back(refute(formula, "profile0 case 1"));
    }
    covered.insert(1);
    py::require(covered.size() == B.cases.size());
    for (i64 k = 0; k < (i64)B.cases.size(); ++k) py::require(covered.count(k));
    js::Value result = jv::obj();
    result.set("status", jv::s("EXACT_T13_W287_PROFILE0_EXCLUSION_PASS"));
    result.set("profile_index", jv::i(0));
    result.set("degrees", jv::ints(profile_of(0)));
    result.set("complete_cover_counts", counter_value(B.counts));
    result.set("proof_counts", stats_json({{"initial_integer_Farkas", 6}, {"sparse_edgeflow_Farkas", 1}, {"sharp_seed_integer_Farkas", 1},
                                           {"analytic_empty_U", 1}, {"fresh_RUP_refutations", 1}, {"integer_matrix_entries_checked", entries},
                                           {"sparse_matrix_nonzeros_checked", sparse}, {"covered_cases", (i64)covered.size()}}));
    result.set("survivors", jv::i(0));
    js::Value gr = jv::arr();
    for (const js::Value& r : refs) gr.push(r);
    result.set("graph_refutations", gr);
    return result;
}

js::Value prove_profile2(const Context& C, const std::string& out) {
    Begun B = begin(2, C, out);
    const Lower& mid = C.middle.lower;
    js::Value maps = read_any_json(data_path("t13_W287_profile2_case_maps.json"));
    std::set<i64> reps;
    for (const js::Value& r : maps.at("representatives").arr) reps.insert(r.as_i64());
    py::require(js::equal(maps.at("counts"), counter_value(B.counts)) && reps.size() == 8032 && maps.at("maps").size() == B.cases.size() && B.cases.size() == 13677);
    {
        std::set<i64> case_set, rep_set;
        for (const js::Value& r : maps.at("maps").arr) {
            case_set.insert(r.at("case").as_i64());
            rep_set.insert(r.at("representative").as_i64());
        }
        py::require(case_set.size() == B.cases.size() && *case_set.begin() == 0 && *case_set.rbegin() == (i64)B.cases.size() - 1 && rep_set == reps);
    }
    i64 mapcount = check_maps(B.cases, maps.at("maps"));
    Streamed a = read_streamed(data_path("t13_W287_profile2_type_duals.json"), "certificates");
    py::require(!truthy(a.rest.at("numerical_unresolved")));
    {
        std::set<i64> orbit;
        for (const js::Value& r : a.rest.at("orbit_representatives").arr) orbit.insert(r.as_i64());
        py::require(orbit == reps);
    }
    std::set<i64> covered = {0};
    i64 entries = 0;
    for (const js::Value& cert : a.items) {
        i64 i = cert.at("case").as_i64();
        py::require(reps.count(i) && !covered.count(i));
        entries += check_scalar(i, B.cases.at(i), mid, B.Q, Module::Clique, cert);
        covered.insert(i);
    }
    {
        std::set<i64> expected;
        for (i64 r : reps)
            if (!covered.count(r)) expected.insert(r);
        expected.insert(0);
        std::set<i64> remaining;
        for (const js::Value& r : a.rest.at("remaining_graph_cases").arr) remaining.insert(r.as_i64());
        py::require(a.items.size() == 8016 && remaining == expected);
    }
    Streamed d = read_streamed(data_path("t13_W287_profile2_sharp_seed_duals.json"), "certificates");
    py::require(js::equal(d.rest.at("input_cases"), a.rest.at("remaining_graph_cases")) && !truthy(d.rest.at("union_rejected")) &&
                !truthy(d.rest.at("remaining_graph_cases")));
    for (const js::Value& cert : d.items) {
        i64 i = cert.at("case").as_i64();
        py::require(reps.count(i) && !covered.count(i));
        FreeCase z;
        py::require(refine(B.cases.at(i), B.S, z), "refinement rejected a union");
        entries += check_scalar(i, z, C.table.lower, B.S, Module::Attachment, cert);
        covered.insert(i);
    }
    py::require(d.items.size() == 15 && covered == reps);
    js::Value result = jv::obj();
    result.set("status", jv::s("EXACT_T13_W287_PROFILE2_EXCLUSION_PASS"));
    result.set("profile_index", jv::i(2));
    result.set("degrees", jv::ints(profile_of(2)));
    result.set("complete_cover_counts", counter_value(B.counts));
    result.set("proof_counts", stats_json({{"initial_integer_Farkas", 8016}, {"sharp_seed_integer_Farkas", 15}, {"analytic_empty_U", 1},
                                           {"fresh_RUP_refutations", 0}, {"integer_matrix_entries_checked", entries}, {"explicit_case_maps", mapcount},
                                           {"representative_cases", (i64)reps.size()}, {"covered_cases", (i64)B.cases.size()}}));
    result.set("survivors", jv::i(0));
    result.set("graph_refutations", jv::arr());
    return result;
}

js::Value prove_profile1(const Context& C, const std::string& out, Begun& keep) {
    Begun B = begin(1, C, out);
    const Lower& mid = C.middle.lower;
    std::set<i64> covered = {0};
    i64 entries = 0, sparse = 0;
    Streamed a = read_streamed(data_path("t13_W287_profile1_type_duals.json"), "certificates");
    for (const js::Value& cert : a.items) {
        i64 i = cert.at("case").as_i64();
        py::require(!covered.count(i));
        entries += check_scalar(i, B.cases.at(i), mid, B.Q, Module::Neighbor, cert);
        covered.insert(i);
    }
    std::set<i64> remaining_a;
    for (const js::Value& r : a.rest.at("remaining_graph_cases").arr) remaining_a.insert(r.as_i64());
    {
        std::set<i64> expected;
        for (i64 k = 0; k < (i64)B.cases.size(); ++k)
            if (!covered.count(k)) expected.insert(k);
        expected.insert(0);
        py::require(a.items.size() == 3917 && remaining_a == expected);
    }
    Streamed b = read_streamed(data_path("t13_W287_profile1_edgeflow_duals.json"), "certificates");
    py::require(js::equal(b.rest.at("input_cases"), a.rest.at("remaining_graph_cases")));
    std::set<i64> reps;
    for (const js::Value& r : b.rest.at("representatives").arr) reps.insert(r.as_i64());
    const js::Value& maps = b.rest.at("maps");
    py::require(reps.size() == 17 && maps.size() == 15);
    {
        std::set<i64> mapped, expected;
        for (const js::Value& r : maps.arr) mapped.insert(r.at("case").as_i64());
        for (i64 k : remaining_a)
            if (!reps.count(k)) expected.insert(k);
        py::require(mapped == expected);
        for (const js::Value& r : maps.arr) py::require(reps.count(r.at("representative").as_i64()) > 0);
        (void)check_maps(B.cases, maps);
    }
    for (const js::Value& cert : b.items) {
        i64 i = cert.at("case").as_i64();
        py::require(!covered.count(i));
        sparse += check_edgeflow(i, B.cases.at(i), mid, B.Q, cert);
        covered.insert(i);
    }
    py::require(b.items.size() == 9 && is_ints(b.rest.at("remaining_graph_cases"), {0, 1, 2, 3, 6, 8, 10, 39}));
    Streamed d = read_streamed(data_path("t13_W287_profile1_sharp_seed_duals.json"), "certificates");
    py::require(!truthy(d.rest.at("union_rejected")));
    for (const js::Value& cert : d.items) {
        i64 i = cert.at("case").as_i64();
        py::require(reps.count(i) && !covered.count(i));
        FreeCase z;
        py::require(refine(B.cases.at(i), B.S, z), "refinement rejected a union");
        entries += check_scalar(i, z, C.table.lower, B.S, Module::Clique, cert);
        covered.insert(i);
    }
    py::require(d.items.size() == 2);
    std::vector<i64> remaining;
    for (i64 r : reps)
        if (!covered.count(r)) remaining.push_back(r);
    py::require(remaining == std::vector<i64>({1, 6, 8, 10, 39}));
    {
        std::set<i64> all = covered;
        all.insert(reps.begin(), reps.end());
        for (const js::Value& r : maps.arr) all.insert(r.at("case").as_i64());
        py::require(all.size() == B.cases.size() && *all.begin() == 0 && *all.rbegin() == (i64)B.cases.size() - 1);
    }
    js::Value result = jv::obj();
    result.set("status", jv::s("EXACT_T13_W287_PROFILE1_REDUCTION_WITH_FIVE_GRAPH_CASES"));
    result.set("profile_index", jv::i(1));
    result.set("degrees", jv::ints(profile_of(1)));
    result.set("complete_cover_counts", counter_value(B.counts));
    result.set("complete_case_data_sha256", jv::s(util::sha256_hex(([&] {
        js::DumpOptions o;
        o.sort_keys = true;
        o.compact = true;
        return js::dump(cases_json(B.cases), o);
    })())));
    result.set("proof_counts", stats_json({{"initial_integer_Farkas", 3917}, {"sparse_edgeflow_Farkas", 9}, {"sharp_seed_integer_Farkas", 2},
                                           {"analytic_empty_U", 1}, {"explicit_case_maps", 15}, {"integer_matrix_entries_checked", entries},
                                           {"sparse_matrix_nonzeros_checked", sparse}}));
    result.set("remaining_graph_representatives", jv::ints(remaining));
    result.set("initial_table_sha256", jv::s(digest(mid)));
    result.set("sharp_table_sha256", jv::s(digest(C.table.lower)));
    keep = std::move(B);
    return result;
}

}  // namespace

// w287_cnf VARIANT PROFILE CASE...: the CNF text of one of the four graph builders (p4, p45 producer; i4, i45 independent)
// for cases of the middle-table cover, or `ERROR` when the builder rejects the case (differential tests).
int w287_cnf(const std::vector<std::string>& args) {
    py::require(args.size() >= 3, "usage: w287_cnf VARIANT PROFILE CASE...");
    const std::string& variant = args[0];
    py::require(variant == "p4" || variant == "p45" || variant == "i4" || variant == "i45");
    int profile = std::stoi(args[1]);
    HullTable middle = make_table("q13_sixteen");
    CoverResult cover = free_part_cover(middle.lower, profile_of(profile), load_catalog());
    for (size_t k = 2; k < args.size(); ++k) {
        size_t idx = std::stoul(args[k]);
        std::cout << "CASE " << profile << " " << idx << " " << variant << "\n";
        try {
            Built b = build_graph(cover.cases.at(idx), middle.lower, cover.Q, variant.find("45") != std::string::npos, variant[0] == 'i');
            std::cout << b.cnf.text();
        } catch (const std::exception&) {
            std::cout << "ERROR\n";
        }
    }
    return 0;
}

// streamed_check FILE KEY...: read_streamed on each file for the member KEY and print `OK`, the items as one compact JSON array and the
// rest as compact JSON with sorted keys, or `REJECT` and the error (it was tested against json.loads, the reader of the Python checker).
int streamed_check(const std::vector<std::string>& args) {
    py::require(args.size() >= 2, "usage: streamed_check KEY FILE...");
    js::DumpOptions o;
    o.compact = true;
    o.sort_keys = true;
    for (size_t k = 1; k < args.size(); ++k) {
        std::cout << "FILE " << k << "\n";
        try {
            Streamed S = read_streamed(args[k], args[0]);
            js::Value items = jv::arr();
            for (const js::Value& v : S.items) items.push(v);
            std::cout << "OK\n" << js::dump(items, o) << "\n" << js::dump(S.rest, o) << "\n";
        } catch (const std::exception& e) {
            std::cout << "REJECT\n";
        }
    }
    return 0;
}

int step22(const std::vector<std::string>& args) {
    const Paths& P = paths();
    std::string work;
    for (size_t i = 0; i < args.size(); ++i) {
        if (args[i] == "--work" && i + 1 < args.size()) work = args[++i];
        else if (args[i].compare(0, 7, "--work=") == 0) work = args[i].substr(7);
        else {
            std::cerr << "usage: d4graph step22 [--work DIR]\n";
            return 2;
        }
    }
    if (cadical_path().empty() || drat_trim_path().empty()) {
        std::cerr << "need cadical on PATH and drat-trim via DRAT_TRIM or PATH\n";
        return 1;
    }
    Context C{make_table("v10"), make_table("q13_sixteen"), make_table("v9"), hereditary(), load_catalog(), work, js::Value()};
    std::string receipts = util::join(P.G4, "w287-replay-v1");
    std::string seed_receipt = util::join(receipts, "seed10.json");
    js::Value shipped[3];
    for (int i = 0; i < 3; ++i) shipped[i] = read_json(util::join(receipts, "profile" + std::to_string(i) + "/result.json"));
    js::Value shipped_graphs = read_json(util::join(receipts, "profile1/verified.json"));
    js::Value summary = read_json(util::join(receipts, "w287.json"));
    py::require(summary.at("status").as_str() == "RECONSTRUCTED_EXACT_W287_THREE_PROFILE_EXCLUSION_PASS" && is_ints(summary.at("context"), {61, 287, 13}));

    TempDir scratch("d4w287", work);
    py::require(false_refutation_rejected(scratch.path), "drat-trim accepted a false refutation");
    js::Value report = jv::arr();
    for (int index : {0, 2}) {
        js::Value result = index == 0 ? prove_profile0(C, util::join(scratch.path, "profile0")) : prove_profile2(C, util::join(scratch.path, "profile2"));
        const js::Value& old = shipped[index];
        for (const char* key : {"status", "degrees", "complete_cover_counts", "proof_counts", "survivors"})
            py::require(js::equal(result.at(key), old.at(key)), std::string("profile ") + std::to_string(index) + " differs from the receipt in " + key);
        py::require(result.at("status").as_str() == "EXACT_T13_W287_PROFILE" + std::to_string(index) + "_EXCLUSION_PASS" && js::equal(result.at("survivors"), jv::i(0)));
        {
            js::Value mine = jv::arr(), theirs = jv::arr();
            for (const js::Value& r : result.at("graph_refutations").arr) mine.push(r.at("cnf_sha256"));
            for (const js::Value& r : old.at("graph_refutations").arr) theirs.push(r.at("cnf_sha256"));
            py::require(js::equal(mine, theirs), "formula digests differ from the receipt");
        }
        js::Value row = jv::obj();
        row.set("profile", jv::i(index));
        row.set("degrees", result.at("degrees"));
        row.set("proof_counts", result.at("proof_counts"));
        report.push(row);
        std::cout << "PASS W287 profile " << index << "\n" << std::flush;
    }
    // profile 1: the reduction, then the five graph cases with two separately written encoders
    std::string out = util::join(scratch.path, "profile1");
    Begun keep;
    js::Value reduction = prove_profile1(C, out, keep);
    const js::Value& old = shipped[1];
    for (const char* key : {"status", "degrees", "complete_cover_counts", "complete_case_data_sha256", "proof_counts", "remaining_graph_representatives",
                            "initial_table_sha256", "sharp_table_sha256"})
        py::require(js::equal(reduction.at(key), old.at(key)), std::string("profile 1 differs from the receipt in ") + key);
    {
        CoverResult cover = free_part_cover(C.middle.lower, profile_of(1), C.cat);
        py::require(js::equal(counter_value(cover.counts), reduction.at("complete_cover_counts")));
        js::DumpOptions o;
        o.sort_keys = true;
        o.compact = true;
        py::require(js::equal(jv::s(util::sha256_hex(js::dump(cases_json(cover.cases), o))), reduction.at("complete_case_data_sha256")));
        FloorMap minima = minima_of(C.table.lower);
        std::map<i64, js::Value> expected;
        for (const js::Value& row : shipped_graphs.at("refutations").arr) expected[row.at("case").as_i64()] = row;
        py::require(shipped_graphs.at("status").as_str() == "EXACT_PROFILE1_ALL_RESIDUAL_GRAPHS_PASS");
        {
            std::vector<i64> keys;
            for (const auto& kv : expected) keys.push_back(kv.first);
            py::require(keys == std::vector<i64>({1, 6, 8, 10, 39}) && is_ints(reduction.at("remaining_graph_representatives"), {1, 6, 8, 10, 39}));
        }
        js::Value refutations = jv::arr();
        for (i64 c : {1, 6, 10, 39, 8}) {
            FreeCase refined;
            py::require(refine(cover.cases.at(c), minima, refined), "refinement rejected a union");
            bool five = c == 10;
            Built own = build_graph(refined, C.table.lower, minima, five, true);
            Built theirs = build_graph(refined, C.table.lower, minima, five, false);
            py::require(same_built(own, theirs), "the two encoders differ for case " + std::to_string(c));
            std::string formula = util::join(out, "case" + std::to_string(c) + ".cnf");
            util::write_file(formula, own.cnf.text());
            js::Value row = refute(formula, "profile1 case " + std::to_string(c));
            py::require(js::equal(row.at("cnf_sha256"), expected.at(c).at("cnf_sha256")), "case " + std::to_string(c) + " formula differs from the receipt");
            refutations.push(row);
        }
        js::Value row = jv::obj();
        row.set("profile", jv::i(1));
        row.set("degrees", reduction.at("degrees"));
        row.set("proof_counts", reduction.at("proof_counts"));
        row.set("graph_refutations", refutations);
        report.push(row);
    }
    std::cout << "PASS W287 profile 1\n" << std::flush;
    js::Value final_ = jv::obj();
    final_.set("status", jv::s("D4_W287_REPLAY_PASS"));
    final_.set("context", jv::ints({61, 287, 13}));
    final_.set("profiles", report);
    final_.set("false_refutation_rejected", jv::b(true));
    std::cout << js::dump_indent2(final_) << "\n" << std::flush;
    (void)seed_receipt;
    return 0;
}

}  // namespace d4g
