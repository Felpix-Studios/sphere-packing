// Steps 17, 19 and 20: check_d4_two_anchor.py and check_d4_higher_anchors.py with the modules they run
// (see bank.hpp). Every assert of the Python is an explicit test here; a failed one throws
// py::AssertionError and the step exits 1.
#include "bank.hpp"

#include <algorithm>
#include <cstdio>
#include <iostream>
#include <set>

#include "jx.hpp"
#include "paths.hpp"
#include "steps.hpp"
#include "t12.hpp"

namespace d4g {

const char* const OLD = "w286-two-anchor-v2/uncovered.json";

namespace {

const std::vector<i64> CONTEXT = {61, 286, 13};
const char* const MODELS[2] = {"scalar", "capacity_edgeflow"};
const std::set<std::string> MISSES = {"size_gate", "solver_limit", "no_negative_proposal", "solver_failure", "rationalization_miss"};

js::Value context_json() { return jv::ints(CONTEXT); }

js::Value limits_json() {
    js::Value v = jv::obj();
    v.set("scalar_seconds", jv::i(1));
    v.set("capacity_edgeflow_seconds", jv::i(2));
    v.set("flow_width", jv::i(15000));
    v.set("flow_nonzeros", jv::i(1000000));
    return v;
}

std::vector<i64> ints_of(const js::Value& v) {
    std::vector<i64> out;
    for (const js::Value& x : v.arr) out.push_back(x.as_i64());
    return out;
}

bool equals_ints(const js::Value& v, const std::vector<i64>& ints) { return js::equal(v, jv::ints(ints)); }

js::Value counter_json(const OrderedCounter& c) {
    js::Value v = jv::obj();
    for (const auto& [k, n] : c.items) v.set(k, jv::i(n));
    return v;
}

// Counter(dict) of a Python dict keeps key order of first occurrence; value 0 entries exist once touched.
using StrCounter = OrderedCounter;

py::Q number_of(const js::Value& v) {   // an int, bool or float of a decoded value as an exact number
    if (v.is_int()) return py::Q::from_integer_string(v.num);
    if (v.is_bool()) return py::Q(v.b ? 1 : 0);
    if (v.is_float()) return py::Q::from_double(v.f);
    throw py::TypeError("not a number");
}

std::string case_name(i64 anchors) {
    if (anchors == 2) return "TWO";
    if (anchors == 3) return "THREE";
    if (anchors == 4) return "FOUR";
    throw py::KeyError(std::to_string(anchors));
}

i64 count_value(const js::Value& list, i64 x) {   // list.count(x) for a decoded list (Python ==)
    i64 n = 0;
    for (const js::Value& e : list.arr)
        if (js::equal(e, jv::i(x))) ++n;
    return n;
}

bool truthy_value(const js::Value& v) { return truthy(v); }

}  // namespace

std::string identity(const js::Value& data) {
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    return util::sha256_hex(js::dump(data, o));
}

js::Value cases_json(const std::vector<FreeCase>& cases) {
    js::Value a = jv::arr();
    for (const FreeCase& c : cases) a.push(c.to_json());
    return a;
}

// ---------------------------------------------------------------------------------------
// the independent complete cover (audit_d4_t13_W287_reduction.full_cover)

namespace {

void combinations_of(i64 n, i64 k, const std::function<void(const std::vector<i64>&)>& visit) {   // itertools.combinations(range(n), k)
    std::vector<i64> idx(k);
    for (i64 i = 0; i < k; ++i) idx[i] = i;
    if (k > n) return;
    while (true) {
        visit(idx);
        i64 i = k - 1;
        while (i >= 0 && idx[i] == n - k + i) --i;
        if (i < 0) return;
        ++idx[i];
        for (i64 j = i + 1; j < k; ++j) idx[j] = idx[j - 1] + 1;
    }
}

}  // namespace

std::vector<FreeCase> full_cover(const std::vector<i64>& profile, const FloorMap& Q, const Catalog& catalog, OrderedCounter& counts) {
    std::vector<FreeCase> cases;
    i64 fourmax = count_of(profile, 4), fivemax = count_of(profile, 5);
    for (i64 u = 0; u <= std::min<i64>(13, fourmax + fivemax); ++u) {
        i64 h = 22 - u;
        const auto& graphs = catalog.levels.at(u).graphs;
        for (i64 gi = 0; gi < (i64)graphs.size(); ++gi) {
            const std::vector<unsigned>& adj = graphs[gi];
            // es = edges(adj): the pairs (i, j), i < j, with adj[i] >> j & 1, in sorted order
            std::vector<std::pair<i64, i64>> es;
            for (i64 i = 0; i < (i64)adj.size(); ++i)
                for (i64 j = i + 1; j < (i64)adj.size(); ++j)
                    if (adj[i] >> j & 1) es.push_back({i, j});
            std::vector<i64> ds(u, 0);
            for (i64 v = 0; v < u; ++v)
                for (const auto& e : es) ds[v] += (e.first == v || e.second == v) ? 1 : 0;
            std::vector<i64> inds;
            for (i64 s = 1; s < (1LL << u); ++s) {
                bool ok = true;
                for (const auto& e : es)
                    if ((s >> e.first & 1) && (s >> e.second & 1)) ok = false;
                if (ok) inds.push_back(s);
            }
            i64 largest = 0;
            for (i64 s : inds) largest = std::max<i64>(largest, bit_count(s));
            py::require(inds.empty() || largest <= 4);
            for (i64 n5 = 0; n5 <= std::min(u, fivemax); ++n5)
                combinations_of(u, n5, [&](const std::vector<i64>& fives) {
                    std::vector<i64> ambient(u, 4);
                    for (i64 v : fives) ambient[v] = 5;
                    if (count_of(ambient, 4) > fourmax) return;
                    ++counts["assignments"];
                    std::vector<i64> ext(u), budgets(u);
                    for (i64 v = 0; v < u; ++v) ext[v] = ambient[v] - ds[v];
                    for (i64 v = 0; v < u; ++v) budgets[v] = 13 - Q.at({(int)(21 - ambient[v]), 4});
                    for (i64 v = 0; v < u; ++v) py::require(budgets[v] == (ambient[v] == 4 ? 2 : 4));
                    bool rejected = false;
                    for (i64 v = 0; v < u; ++v)
                        if (ext[v] < 0 || ext[v] > budgets[v]) rejected = true;
                    if (rejected) {
                        ++counts["degree_rejected"];
                        return;
                    }
                    std::vector<std::pair<i64, std::vector<i64>>> allowed;
                    for (i64 I : inds) {
                        std::vector<i64> ks;
                        for (i64 v = 0; v < u; ++v)
                            if (I >> v & 1) ks.push_back(ext[v]);
                        i64 n = bit_count(I), r = 0;
                        for (i64 k : ks) r += k > 0 ? 1 : 0;
                        i64 w = std::min<i64>(3, r);
                        i64 kmax = *std::max_element(ks.begin(), ks.end());
                        std::vector<i64> ys;
                        for (i64 y = kmax; y <= std::min(h, sum(ks)); ++y) {
                            i64 touched = r ? floordiv(y + w - 1, w) : 0;
                            if (touched + Q.at({(int)(h - y), (int)(5 - n)}) <= 13 && (n != 4 || h - y <= 4)) ys.push_back(y);
                        }
                        if (ys.empty()) {
                            ++counts["union_rejected"];
                            return;
                        }
                        allowed.push_back({I, ys});
                    }
                    std::vector<i64> hdeg = profile;
                    for (i64 d : ambient) {
                        auto it = std::find(hdeg.begin(), hdeg.end(), d);
                        if (it == hdeg.end()) throw py::ValueError("list.remove(x): x not in list");
                        hdeg.erase(it);
                    }
                    i64 zero = 0;
                    for (i64 v = 0; v < u; ++v)
                        if (ext[v] == 0) zero |= 1LL << v;
                    i64 best = 0;   // max(s.bit_count() for s in [0] + inds if s & zero == s)
                    for (i64 s : inds)
                        if ((s & zero) == s) best = std::max<i64>(best, bit_count(s));
                    FreeCase c;
                    c.u = u;
                    c.h = h;
                    c.catalog_graph = gi;
                    c.ambient = ambient;
                    c.ext = ext;
                    c.degrees_U = ds;
                    c.independent.push_back(0);
                    for (i64 s : inds) c.independent.push_back(s);
                    c.allowed_unions = allowed;
                    c.hdeg = hdeg;
                    c.u_edges = es;
                    c.T = 13;
                    c.alphaH = 5 - best;
                    c.eh = 61 - (i64)es.size() - sum(ext);
                    c.H_incidence_budgets = budgets;
                    cases.push_back(c);
                    ++counts["cases"];
                });
        }
    }
    return cases;
}

// ---------------------------------------------------------------------------------------
// representatives, check_maps, verify_map

namespace {

using Perm = std::vector<i64>;

const std::vector<Perm>& automorphisms(const std::vector<unsigned>& adj) {   // w286_two_anchor.automorphisms (cached per graph)
    static std::map<std::vector<unsigned>, std::vector<Perm>> cache;
    auto it = cache.find(adj);
    if (it != cache.end()) return it->second;
    i64 order = adj.size();
    std::vector<i64> degree;
    for (unsigned mask : adj) degree.push_back(bit_count(mask));
    std::vector<Perm> out;
    Perm known;
    std::vector<bool> used(order, false);
    std::function<void()> visit = [&]() {
        i64 vertex = known.size();
        if (vertex == order) {
            out.push_back(known);
            return;
        }
        for (i64 image = 0; image < order; ++image) {
            if (used[image]) continue;
            if (degree[vertex] != degree[image]) continue;
            bool ok = true;
            for (i64 pos = 0; pos < (i64)known.size() && ok; ++pos) ok = ((adj[vertex] >> pos & 1) == (adj[image] >> known[pos] & 1));
            if (!ok) continue;
            known.push_back(image);
            used[image] = true;
            visit();
            used[image] = false;
            known.pop_back();
        }
    };
    visit();
    return cache.emplace(adj, std::move(out)).first->second;
}

// The checks shared by t13_W287_proof_common.check_maps and audit_d4_t13_W287_reduction.verify_map.
void check_one_map(const FreeCase& z, const FreeCase& target, const std::vector<i64>& perm) {
    i64 u = z.u;
    std::vector<i64> sorted_perm = perm;
    std::sort(sorted_perm.begin(), sorted_perm.end());
    py::require(z.u == target.u, "orders");
    bool identity_perm = (i64)perm.size() == u;
    for (i64 i = 0; i < (i64)sorted_perm.size(); ++i) identity_perm = identity_perm && sorted_perm[i] == i;
    py::require(identity_perm, "permutation");
    std::set<std::pair<i64, i64>> mapped_edges, target_edges;
    for (const auto& [a, c] : z.u_edges) mapped_edges.insert({std::min(perm.at(a), perm.at(c)), std::max(perm.at(a), perm.at(c))});
    for (const auto& e : target.u_edges) target_edges.insert(e);
    py::require(mapped_edges == target_edges, "edges");
    auto same_at = [&](const std::vector<i64>& a, const std::vector<i64>& b) {
        py::require((i64)a.size() >= u && (i64)b.size() >= u, "vector length");
        for (i64 v = 0; v < u; ++v) py::require(a.at(v) == b.at(perm[v]), "mapped vector");
    };
    same_at(z.ambient, target.ambient);
    same_at(z.ext, target.ext);
    same_at(z.degrees_U, target.degrees_U);
    same_at(z.H_incidence_budgets, target.H_incidence_budgets);
    py::require(z.h == target.h && z.hdeg == target.hdeg && z.T == target.T && z.alphaH == target.alphaH && z.eh == target.eh, "scalars");
    auto mapped = [&](i64 mask) {
        i64 r = 0;
        for (i64 v = 0; v < u; ++v)
            if (mask >> v & 1) r += 1LL << perm[v];
        return r;
    };
    std::set<i64> a, b;
    for (i64 s : z.independent) a.insert(mapped(s));
    for (i64 s : target.independent) b.insert(s);
    py::require(a == b, "independent sets");
    std::map<i64, std::vector<i64>> da, db;
    for (const auto& [s, ys] : z.allowed_unions) da[mapped(s)] = ys;
    for (const auto& [s, ys] : target.allowed_unions) db[s] = ys;
    py::require(da == db, "allowed unions");
}

std::vector<i64> perm_of(const js::Value& row) {
    std::vector<i64> perm;
    for (const js::Value& x : row.at("permutation").arr) perm.push_back(x.as_i64());
    return perm;
}

const FreeCase& case_at(const std::vector<FreeCase>& cases, i64 index) {
    if (index < -(i64)cases.size() || index >= (i64)cases.size()) throw py::IndexError("list index out of range");
    return cases[index < 0 ? index + cases.size() : index];
}

}  // namespace

void representatives(const std::vector<FreeCase>& cases, const Catalog& catalog, std::vector<i64>& reps, js::Value& maps) {
    struct Slot {
        std::vector<std::vector<i64>> keys;           // insertion order
        std::map<std::vector<i64>, i64> index;
    };
    std::vector<std::pair<i64, i64>> order;
    std::map<std::pair<i64, i64>, Slot> groups;
    for (size_t index = 1; index < cases.size(); ++index) {
        std::pair<i64, i64> key = {cases[index].u, cases[index].catalog_graph};
        if (!groups.count(key)) order.push_back(key);
        Slot& slot = groups[key];
        py::require(!slot.index.count(cases[index].ambient), "duplicate ambient");
        slot.index[cases[index].ambient] = (i64)index;
        slot.keys.push_back(cases[index].ambient);
    }
    struct Record {
        i64 c, r;
        Perm perm;
    };
    std::vector<Record> records;
    for (const auto& key : order) {
        const Slot& slot = groups.at(key);
        i64 u = key.first;
        const std::vector<Perm>& perms = automorphisms(catalog.levels.at(u).graphs.at(key.second));
        for (const std::vector<i64>& ambient : slot.keys) {
            i64 raw = slot.index.at(ambient);
            Perm identity_perm(u);
            for (i64 i = 0; i < u; ++i) identity_perm[i] = i;
            std::pair<i64, Perm> lowest = {raw, identity_perm};
            for (const Perm& perm : perms) {
                std::vector<i64> image(u, -1);
                for (i64 index = 0; index < u; ++index) image[perm[index]] = ambient[index];
                auto found = slot.index.find(image);
                if (found != slot.index.end()) lowest = std::min(lowest, std::make_pair(found->second, perm));
            }
            records.push_back({raw, lowest.first, lowest.second});
        }
    }
    std::stable_sort(records.begin(), records.end(), [](const Record& a, const Record& b) { return a.c < b.c; });
    py::require(records.size() + 1 == cases.size(), "one map per nonempty case");
    for (size_t i = 0; i < records.size(); ++i) py::require(records[i].c == (i64)i + 1, "maps cover the nonempty cases");
    maps = jv::arr();
    for (const Record& r : records) {
        js::Value row = jv::obj();
        row.set("case", jv::i(r.c));
        row.set("representative", jv::i(r.r));
        row.set("permutation", jv::ints(r.perm));
        maps.push(row);
    }
    py::require(check_maps(cases, maps) == (i64)cases.size() - 1);
    std::set<i64> rep_set, fixed;
    for (const Record& r : records) {
        rep_set.insert(r.r);
        if (r.r == r.c) fixed.insert(r.c);
    }
    py::require(rep_set == fixed, "representatives are fixed points");
    reps.assign(rep_set.begin(), rep_set.end());
}

i64 check_maps(const std::vector<FreeCase>& cases, const js::Value& maps) {
    for (const js::Value& row : maps.arr)
        check_one_map(case_at(cases, row.at("case").as_i64()), case_at(cases, row.at("representative").as_i64()), perm_of(row));
    return (i64)maps.arr.size();
}

void verify_map(const std::vector<FreeCase>& cases, const js::Value& entry, i64& case_index, i64& representative) {
    case_index = entry.at("case").as_i64();
    representative = entry.at("representative").as_i64();
    check_one_map(case_at(cases, case_index), case_at(cases, representative), perm_of(entry));
}

// ---------------------------------------------------------------------------------------
// prepare

Prepared prepare(int anchors) {
    const Paths& P = paths();
    Prepared R;
    R.prop = std::make_unique<Propagated>(propagate());
    const HullTable& base = R.prop->base;
    const Induction& table = R.prop->table;
    R.floors = floors_by_order(table.lower);
    const FloorMap& floors = R.floors;
    js::Value seed = read_json(util::join(P.G4, "seed11.json"));
    py::require(seed.at("status").as_str() == "RECONSTRUCTED_Q11_SEED_PROPAGATION_PASS");
    py::require(js::equal(jv::s(digest(base.lower)), seed.at("old_table_digest")) &&
                js::equal(jv::s(digest(table.lower)), seed.at("new_table_digest")));
    Catalog cat = load_catalog();
    py::require(js::equal(catalog_verify(cat).at("total_exact_maps"), jv::i(10089)));
    js::Value source = read_json(util::join(P.G4, "w286-cover.json"));
    js::Value shape_report = read_json(util::join(P.G4, "w286-shapes.json"));
    py::require(source.at("status").as_str() == "EXACT_W286_EMPTY_FREE_PART_EXCLUSIONS_AND_NONEMPTY_COVERS");
    py::require(shape_report.at("status").as_str() == "EXACT_W286_SHAPE_GROUPS_AND_STAR_EXCLUSIONS_CHECKED");
    py::require(equals_ints(source.at("context"), CONTEXT) && equals_ints(shape_report.at("context"), CONTEXT));
    py::require(anchors == 2 || anchors == 3 || anchors == 4);
    const js::Value* target = nullptr;
    i64 found = 0;
    for (const js::Value& item : source.at("profiles").arr)
        if (count_value(item.at("degrees"), 7) == anchors) {
            target = &item;
            ++found;
        }
    if (found != 1) throw py::ValueError("expected exactly one profile with that many 7s");
    const js::Value& degrees_json = target->at("degrees");
    std::vector<i64> degrees = ints_of(degrees_json);
    {
        js::Value recon = read_json(util::join(P.G4, "reconstruction.json"));
        bool any = false;
        for (const js::Value& row : recon.at("cheaper_profiles").arr)
            if (js::equal(row.at("E"), jv::i(61)) && js::equal(row.at("W"), jv::i(286)) && js::equal(row.at("T"), jv::i(13)) &&
                js::equal(row.at("degrees"), degrees_json))
                any = true;
        py::require(any, "the profile is in reconstruction.json");
    }
    py::require(truthy_value(target->at("empty_U_excluded")) && 4 * count_of(degrees, 4) > count_of(degrees, 6));
    {
        std::set<i64> distinct(degrees.begin(), degrees.end());
        for (i64 d : distinct)
            py::require(std::min(13 - floors.at({(int)(21 - d), 4}), 13 - table.lower.at({21, 5, (int)(61 - d)})) < 6);
    }
    CoverResult cover = free_part_cover(table.lower, degrees, cat);
    OrderedCounter own_counts;
    std::vector<FreeCase> own_cases = full_cover(degrees, floors, cat, own_counts);
    py::require(identity(cases_json(cover.cases)) == identity(cases_json(own_cases)), "the two covers differ");
    {
        std::map<std::string, i64> a, b;
        for (const auto& kv : cover.counts.items) a[kv.first] = kv.second;
        for (const auto& kv : own_counts.items) b[kv.first] = kv.second;
        py::require(a == b, "cover counts differ");
    }
    py::require(floors == cover.Q, "floors differ");
    const std::vector<FreeCase>& cases = cover.cases;
    py::require(!cases.empty() && (i64)cases.size() <= 1 + target->at("nonempty_cases").as_i64() && cases[0].u == 0);
    for (size_t i = 1; i < cases.size(); ++i) py::require(cases[i].u != 0);
    auto count_key = [&](const char* key) -> i64 {
        if (!cover.counts.has(key)) throw py::KeyError(key);   // dict(counts): a missing key is a KeyError
        return cover.counts.get(key);
    };
    py::require(count_key("assignments") == count_key("degree_rejected") + count_key("union_rejected") + (i64)cases.size());
    std::vector<i64> reps;
    js::Value maps;
    representatives(cases, cat, reps, maps);
    {
        for (const js::Value& row : maps.arr) {
            i64 c = 0, r = 0;
            verify_map(own_cases, row, c, r);
            py::require(c == row.at("case").as_i64() && r == row.at("representative").as_i64());
        }
    }
    py::require(floors.at({14, 4}) == 4 && floors.at({15, 4}) == 7 && floors.at({16, 4}) == 9 && floors.at({17, 4}) == 11);
    py::require(table.lower.at({21, 5, 61 - 6}) == 8 && table.lower.at({21, 5, 61 - 7}) == 9);
    i64 floor20 = hereditary().at(20);
    py::require(floor20 == 48);
    js::Value k2_receipt = read_json(util::join(P.G4, "k2-exclusions.json"));
    py::require(k2_receipt.at("status").as_str() == "EXACT_K2_FREE_PART_EXCLUDED_IN_THREE_W286_PROFILES");
    py::require(equals_ints(k2_receipt.at("context"), CONTEXT));
    {
        js::Value mine = check_profile(degrees, floor20, floors);
        bool in = false;
        for (const js::Value& p : k2_receipt.at("profiles").arr)
            if (js::equal(p, mine)) in = true;
        py::require(in, "k2 profile receipt");
    }
    {
        i64 controls = control_capacities();
        py::require(js::equal(jv::i(controls), shape_report.at("one_triangle_capacity_controls")) && controls == 165);
    }
    const std::vector<std::pair<i64, i64>> star_cases = {{3, 4}, {3, 5}, {4, 4}, {4, 5}};
    for (const auto& [leaves, degree] : star_cases)
        py::require(js::equal(star_numeric_proof(leaves, degree, floors), shape_report.at("star_proofs").at(std::to_string(leaves) + "," + std::to_string(degree))));
    const js::Value* shape = nullptr;
    found = 0;
    for (const js::Value& item : shape_report.at("profiles").arr)
        if (js::equal(item.at("degrees"), degrees_json)) {
            shape = &item;
            ++found;
        }
    if (found != 1) throw py::ValueError("expected exactly one shape profile");
    py::require(js::equal(shape->at("cover_counts"), counter_json(cover.counts)) && js::equal(shape->at("resolved_empty"), jv::i(1)));
    {
        js::Value k2s = jv::arr(), stars = jv::arr();
        for (size_t index = 1; index < cases.size(); ++index) {
            if (k2_covers(cases[index])) k2s.push(jv::i((i64)index));
            if (star_shape(cases[index]).found) stars.push(jv::i((i64)index));
        }
        py::require(js::equal(shape->at("K2_indices"), k2s));
        js::Value saved_stars = jv::arr();
        for (const js::Value& item : shape->at("excluded_stars").arr) saved_stars.push(item.at("case"));
        py::require(js::equal(saved_stars, stars));
        for (const js::Value& item : shape->at("excluded_stars").arr)
            py::require(identity(item.at("case_data")) == identity(case_at(cases, item.at("case").as_i64()).to_json()));
        py::require(js::equal(jv::i((i64)cases.size() - 1 - (i64)k2s.arr.size() - (i64)shape->at("excluded_stars").size()), shape->at("remaining_nonempty")));
    }
    if (anchors == 2) {
        js::Value previous = read_json(util::join(P.G4, OLD));
        py::require(previous.at("status").as_str() == "FIRST_W286_REPRESENTATIVE_UNRESOLVED" && equals_ints(previous.at("context"), CONTEXT));
        py::require(cases.size() == 796 && reps.size() == 426 && js::equal(shape->at("remaining_nonempty"), jv::i(791)));
        js::Value reps_json = jv::ints(reps);
        py::require(js::equal(degrees_json, previous.at("degrees")) && js::equal(jv::s(digest(table.lower)), previous.at("triangle_table")) &&
                    js::equal(counter_json(cover.counts), previous.at("cover")) && js::equal(reps_json, previous.at("representatives")) &&
                    js::equal(maps, previous.at("maps")));
        py::require(identity(case_at(cases, previous.at("case").as_i64()).to_json()) == identity(previous.at("necessary_pattern")));
        js::Value order = jv::arr();
        for (const js::Value& item : previous.at("certificates").arr)
            if (js::equal(item.at("model"), jv::s("scalar"))) {
                R.old[item.at("case").as_i64()] = item;
                order.push(item.at("case"));
            }
        py::require(equals_ints(order, {2, 3}));
    }
    js::Value cover_data = jv::obj();
    cover_data.set("status", jv::s("W286_" + case_name(anchors) + "_ANCHOR_MATCHED_COVERS"));
    cover_data.set("context", context_json());
    cover_data.set("degrees", degrees_json);
    cover_data.set("seed11", jv::s(digest(table.lower)));
    cover_data.set("census", counter_json(cover.counts));
    js::Value shas = jv::arr();
    for (const FreeCase& c : cases) shas.push(jv::s(identity(c.to_json())));
    cover_data.set("case_sha256", shas);
    cover_data.set("representatives", jv::ints(reps));
    cover_data.set("maps", maps);
    cover_data.set("empty_excluded", jv::b(true));
    cover_data.set("candidate_limits", limits_json());
    R.cover = cover_data;
    R.cases = cover.cases;
    return R;
}

// ---------------------------------------------------------------------------------------
// matrix and validate

namespace {

struct Matrix {
    bool scalar = true;
    std::vector<std::vector<i64>> dense;
    std::vector<SparseRow> sparse;
    std::vector<i64> rhs;
    js::Value binding;   // model, matrix_sha256, width, height, nonzeros
    size_t width = 0;
    bool check(const js::Value& dual) const { return scalar ? certify(dense, rhs, width, dual) : sparse_certificate(sparse, rhs, width, dual); }
};

Matrix matrix(const std::string& model, const FreeCase& c, const Prepared& P) {
    const Lower& lower = P.lower();
    Matrix M;
    std::string digest_text;
    i64 nonzeros = 0;
    size_t height = 0;
    if (model == "scalar") {
        ScalarSystem rebuilt = neighbor_reconstruct(c, lower, P.floors);
        py::require(neighbor_constraints(c, lower, P.floors) == rebuilt, "producer and independent scalar systems differ");
        M.width = rebuilt.types.size();
        for (const auto& row : rebuilt.A) {
            py::require(row.size() == M.width, "scalar row width");
            for (i64 v : row) nonzeros += v != 0 ? 1 : 0;
        }
        digest_text = scalar_fingerprint(rebuilt.types, rebuilt.A, rebuilt.b);
        M.dense = rebuilt.A;
        M.rhs = rebuilt.b;
        height = M.dense.size();
        py::require(M.dense.size() == M.rhs.size());
    } else {
        py::require(model == "capacity_edgeflow");
        M.scalar = false;
        size_t base_size = 0;
        FlowSystem flow = extend_flow(c, lower, P.floors, base_size);
        FlowSystem ref = flow_reconstruct(c, lower, P.floors);
        py::require(flow.types == ref.types && flow.pairs == ref.pairs, "flow types or pairs differ");
        py::require(base_size <= flow.rows.size() && ref.rows.size() == base_size && ref.rhs.size() == base_size && ref.names.size() == base_size);
        for (size_t i = 0; i < base_size; ++i) py::require(same_row(flow.rows[i], ref.rows[i]) && flow.rhs[i] == ref.rhs[i] && flow.names[i] == ref.names[i], "flow row differs");
        auto extras = independent_capacity_rows(flow.types, flow.pairs, c, P.floors);
        py::require(flow.rows.size() - base_size == extras.size() && flow.names.size() - base_size == extras.size() &&
                    flow.rhs.size() - base_size == extras.size());
        for (size_t i = 0; i < extras.size(); ++i)
            py::require(same_row(flow.rows[base_size + i], extras[i].first) && flow.names[base_size + i] == extras[i].second && flow.rhs[base_size + i] == 0,
                        "capacity row differs");
        M.width = flow.types.size() + flow.pairs.size();
        for (const SparseRow& row : flow.rows)
            for (const auto& [column, value] : row) {
                py::require(column >= 0 && (size_t)column < M.width && value != 0, "flow entry");
                ++nonzeros;
            }
        digest_text = flow_fingerprint(flow.types, flow.pairs, flow.rows, flow.rhs);
        height = flow.rows.size();
        M.sparse = std::move(flow.rows);
        M.rhs = std::move(flow.rhs);
        py::require(M.sparse.size() == M.rhs.size());
    }
    M.binding = jv::obj();
    M.binding.set("model", jv::s(model));
    M.binding.set("matrix_sha256", jv::s(digest_text));
    M.binding.set("width", jv::i((i64)M.width));
    M.binding.set("height", jv::i((i64)height));
    M.binding.set("nonzeros", jv::i(nonzeros));
    return M;
}

py::Q dual_value(const std::vector<i64>& rhs, const js::Value& dual) {   // sum(rhs[row] * weight for row, weight in dual)
    py::Q total;
    for (const js::Value& entry : dual.arr)
        total += py::Q((long)rhs.at(entry.arr.at(0).as_i64())) * py::Q::from_integer_string(entry.arr.at(1).num);
    return total;
}

}  // namespace

std::string analytic(const FreeCase& c, bool match) {
    if (k2_covers(c)) return "analytic_K2";
    if (star_shape(c).found) return "analytic_star";
    if (match && saturated_matching(c)) return "analytic_2K2";
    return "";
}

void validate(i64 index, const FreeCase& c, const Prepared& P, const js::Value* prior, const js::Value& record, bool match) {
    py::require(record.at("case").is_int() && js::equal(record.at("case"), jv::i(index)) && js::equal(record.at("case_sha256"), jv::s(identity(c.to_json()))),
                "record case");
    std::string scope = analytic(c, match);
    if (!scope.empty()) {
        js::Value expected = jv::obj();
        expected.set("case", jv::i(index));
        expected.set("case_sha256", jv::s(identity(c.to_json())));
        expected.set("attempts", jv::arr());
        expected.set("decision", jv::s(scope));
        py::require(js::equal(record, expected), "analytic record");
        return;
    }
    const js::Value& decision = record.at("decision");
    const js::Value& attempts = record.at("attempts");
    bool known = false;
    for (const char* m : {"scalar", "capacity_edgeflow", "residual"})
        if (js::equal(decision, jv::s(m))) known = true;
    if (!attempts.is_array()) throw py::TypeError("attempts is not a list");
    py::require(known && (i64)attempts.arr.size() == (js::equal(decision, jv::s("scalar")) ? 1 : 2), "decision and attempts");
    py::require(prior == nullptr || js::equal(decision, jv::s("scalar")));
    for (size_t k = 0; k < attempts.arr.size(); ++k) {
        const js::Value& saved = attempts.arr[k];
        std::string model = MODELS[k];
        Matrix M = matrix(model, c, P);
        const js::Value& outcome = saved.at("outcome");
        js::Value bound = M.binding;
        bound.set("outcome", outcome);
        py::require(identity(saved) == identity(bound), "attempt binding");
        if (js::equal(decision, jv::s(model))) {
            py::require(js::equal(outcome, jv::s("checked")) && M.check(record.at("dual")), "checked certificate");
            py::Q value = dual_value(M.rhs, record.at("dual"));
            const js::Value& stated = record.at("b_dot_dual");
            py::require(stated.is_int() && py::Q::from_integer_string(stated.num) == value && value.sign() < 0, "b_dot_dual");
            py::require(js::equal(record.at("origin"), jv::s(prior != nullptr ? OLD : "regenerated")), "origin");
            if (prior != nullptr) {
                for (const char* key : {"case", "dual"}) py::require(js::equal(record.at(key), prior->at(key)));
                for (const char* key : {"model", "matrix_sha256", "width", "height"}) py::require(js::equal(prior->at(key), M.binding.at(key)));
            }
        } else {
            py::require(outcome.is_str() && MISSES.count(outcome.s), "unproved attempt must be a miss");
        }
    }
    py::require(record.contains("dual") == !js::equal(decision, jv::s("residual")), "dual present");
}

std::vector<js::Value> read_prefix(const std::string& path, const Prepared& P) {
    js::Value data = read_json(path);
    py::require(data.at("status").as_str() == "W286_TWO_ANCHOR_PROGRESS" && js::equal(data.at("cover_sha256"), jv::s(identity(P.cover))));
    const js::Value& records = data.at("records");
    const js::Value& reps = P.cover.at("representatives");
    py::require(records.size() <= reps.size());
    for (size_t i = 0; i < records.arr.size(); ++i) {
        i64 index = reps.arr[i].as_i64();
        auto old = P.old.find(index);
        validate(index, case_at(P.cases, index), P, old == P.old.end() ? nullptr : &old->second, records.arr[i]);
    }
    return records.arr;
}

void bank_verify(const std::string& out, const Prepared& P, const SaveFn& save) {
    py::require(identity(read_json(util::join(out, "cover.json"))) == identity(P.cover));
    std::vector<js::Value> records = read_prefix(util::join(out, "checkpoint.json"), P);
    summarize(out, P.cover, P.cases, records, save);
}

void summarize(const std::string& out, const js::Value& cover, const std::vector<FreeCase>& cases, const std::vector<js::Value>& records,
               const SaveFn& save) {
    py::require(records.size() == cover.at("representatives").size());
    std::map<i64, i64> lifts;
    i64 lift_total = 0;
    for (const js::Value& entry : cover.at("maps").arr) {
        ++lifts[entry.at("representative").as_i64()];
        ++lift_total;
    }
    OrderedCounter by_result, labeled;
    OrderedCounter shapes;
    std::vector<js::Value> residuals;
    for (const js::Value& item : records) {
        i64 index = item.at("case").as_i64();
        const js::Value& decision = item.at("decision");
        if (!decision.is_str()) throw py::TypeError("unhashable or non-string decision");
        ++by_result[decision.s];
        auto it = lifts.find(index);
        labeled[decision.s] += it == lifts.end() ? 0 : it->second;
        if (decision.s == "residual") {
            const FreeCase& c = case_at(cases, index);
            ++shapes[std::to_string(c.u) + "," + std::to_string(c.catalog_graph)];
            js::Value r = item;
            r.set("labeled_assignments", jv::i(it == lifts.end() ? 0 : it->second));
            r.set("necessary_pattern", c.to_json());
            residuals.push_back(r);
        }
    }
    i64 labeled_total = 0;
    for (const auto& kv : labeled.items) labeled_total += kv.second;
    py::require(labeled_total == (i64)cases.size() - 1 && lift_total == (i64)cases.size() - 1);
    i64 shape_total = 0, residual_labeled = 0;
    for (const auto& kv : shapes.items) shape_total += kv.second;
    for (const js::Value& r : residuals) residual_labeled += r.at("labeled_assignments").as_i64();
    py::require((i64)residuals.size() == by_result.get("residual") && shape_total == (i64)residuals.size());
    py::require(residual_labeled == labeled.get("residual"));
    const js::Value& degrees = cover.at("degrees");
    std::string name = case_name(count_value(degrees, 7));
    bool closed = residuals.empty();
    std::string status = "W286_" + name + "_ANCHOR_" + (closed ? "COMPLETE_EXCLUSION_PASS" : "COMPLETE_COVER_PARTIAL_EXCLUSION");
    js::Value record_array = jv::arr();
    for (const js::Value& r : records) record_array.push(r);
    std::vector<std::pair<std::string, i64>> sorted_shapes = shapes.items;
    std::sort(sorted_shapes.begin(), sorted_shapes.end());
    js::Value shape_json = jv::obj();
    for (const auto& [k, n] : sorted_shapes) shape_json.set(k, jv::i(n));
    OrderedCounter flow_outcomes;
    for (const js::Value& r : residuals) {
        const js::Value& outcome = r.at("attempts").arr.at(r.at("attempts").arr.size() - 1).at("outcome");
        if (!outcome.is_str()) throw py::TypeError("unhashable outcome");
        ++flow_outcomes[outcome.s];
    }
    i64 reused = 0;
    for (const js::Value& r : records) {
        const js::Value* origin = r.get("origin");
        if (origin && js::equal(*origin, jv::s(OLD))) ++reused;
    }
    js::Value summary = jv::obj();
    summary.set("status", jv::s(status));
    summary.set("context", context_json());
    summary.set("degrees", degrees);
    summary.set("cover_sha256", jv::s(identity(cover)));
    summary.set("checkpoint_sha256", jv::s(identity(record_array)));
    summary.set("representatives_by_result", counter_json(by_result));
    summary.set("labeled_nonempty_by_result", counter_json(labeled));
    summary.set("empty_excluded", jv::i(1));
    summary.set("profile_closed", jv::b(closed));
    summary.set("reused_duals", jv::i(reused));
    summary.set("residual_shapes", shape_json);
    summary.set("residual_flow_outcomes", counter_json(flow_outcomes));
    js::Value queue = jv::obj();
    queue.set("context", context_json());
    queue.set("cover_sha256", jv::s(identity(cover)));
    js::Value residual_array = jv::arr();
    for (const js::Value& r : residuals) residual_array.push(r);
    queue.set("cases", residual_array);
    save(util::join(out, "residuals.json"), queue);
    save(util::join(out, "verified.json"), summary);
    std::cout << js::dump(summary) << "\n" << std::flush;
}

// ---------------------------------------------------------------------------------------
// w286_matching

bool saturated_matching(const FreeCase& c) {
    if (!(c.u == 4 && c.h == 18 && c.T == 13 && c.ambient == std::vector<i64>(4, 5) && c.ext == std::vector<i64>(4, 4))) return false;
    const auto& edges = c.u_edges;
    if (edges.size() != 2) return false;
    for (const auto& e : edges)
        if (!(e.first < e.second)) return false;
    std::vector<i64> vertices = {edges[0].first, edges[0].second, edges[1].first, edges[1].second};
    std::sort(vertices.begin(), vertices.end());
    return vertices == std::vector<i64>({0, 1, 2, 3});
}

namespace {

js::Value bind_matching(const js::Value& cover, const std::vector<FreeCase>& cases, const FloorMap& floors) {
    const js::Value& degrees_json = cover.at("degrees");
    std::vector<i64> degrees = ints_of(degrees_json);
    py::require(equals_ints(cover.at("context"), CONTEXT) && degrees.size() == 22);
    for (i64 d : degrees) py::require(d >= 4 && d <= 7);
    i64 wedges = 0;
    for (i64 d : degrees) wedges += comb(d, 2);
    py::require(sum(degrees) == 122 && wedges == 286);
    py::require(floors.at({12, 3}) == 10 && floors.at({16, 4}) == 9);
    py::require(18 - (4 + 4 - 2) == 12 && 4 + floors.at({12, 3}) > 13);
    std::map<i64, i64> caps;
    for (i64 degree : {4, 5, 6}) caps[degree] = 13 - floors.at({(int)(21 - degree), 4});
    py::require(caps == std::map<i64, i64>({{4, 2}, {5, 4}, {6, 6}}) && 7 - 1 > 5);
    for (const auto& [degree, cap] : caps)
        for (i64 lower_h : {1, 2}) {
            i64 bearing = degree - lower_h;
            std::vector<i64> individual = {5};
            for (i64 i = 0; i < bearing - 1; ++i) individual.push_back(1);
            py::require(individual.size() >= 2, "min of an empty sequence");
            i64 total = sum(individual), smallest_hit = INT64_MAX;
            for (size_t a = 0; a < individual.size(); ++a)
                for (size_t b = a + 1; b < individual.size(); ++b) smallest_hit = std::min(smallest_hit, total - std::min(individual[a], individual[b]));
            py::require(smallest_hit > cap);
        }
    i64 best = INT64_MIN;
    for (i64 doubles = 0; doubles < 5; ++doubles) best = std::max(best, 16 - doubles + 4 * (2 + doubles));
    py::require(best == 36 && best < 3 * 13);
    std::vector<i64> accepted;
    for (size_t index = 0; index < cases.size(); ++index)
        if (saturated_matching(cases[index])) accepted.push_back((i64)index);
    py::require(!accepted.empty());
    for (i64 index : accepted) py::require(js::equal(jv::s(identity(cases[index].to_json())), cover.at("case_sha256").at(index)));
    {
        const FreeCase& sample = cases[accepted[0]];
        FreeCase a = sample;
        a.ambient = {4, 5, 5, 5};
        py::require(!saturated_matching(a));
        FreeCase b = sample;
        b.u_edges = {{0, 2}, {0, 3}};
        py::require(!saturated_matching(b));
        FreeCase c = sample;
        c.u_edges.push_back({0, 1});
        py::require(!saturated_matching(c));
        FreeCase d = sample;
        d.T = 14;
        py::require(!saturated_matching(d));
    }
    std::set<i64> accepted_set(accepted.begin(), accepted.end());
    std::map<i64, i64> lifts;
    std::vector<i64> lift_order;
    for (const js::Value& row : cover.at("maps").arr) {
        bool case_in = accepted_set.count(row.at("case").as_i64()) > 0;
        bool rep_in = accepted_set.count(row.at("representative").as_i64()) > 0;
        py::require(case_in == rep_in, "matching scope is closed under the maps");
        if (case_in) {
            i64 rep = row.at("representative").as_i64();
            if (!lifts.count(rep)) lift_order.push_back(rep);
            ++lifts[rep];
        }
    }
    i64 lift_total = 0;
    for (const auto& kv : lifts) lift_total += kv.second;
    py::require(lift_total == (i64)accepted.size());
    // json.dumps sorts int keys numerically before it converts them to text. Our objects sort the text.
    // They agree unless two keys differ in order, which never happens for the shipped data; refuse otherwise.
    if (lifts.size() > 1) {
        std::vector<std::string> texts;
        for (const auto& kv : lifts) texts.push_back(std::to_string(kv.first));
        py::require(std::is_sorted(texts.begin(), texts.end()), "int keys of lifts_by_representative sort differently as text");
    }
    js::Value out = jv::obj();
    out.set("anchors", jv::i(count_of(degrees, 7)));
    out.set("degrees", degrees_json);
    out.set("cover_sha256", jv::s(identity(cover)));
    out.set("case_indices", jv::ints(accepted));
    std::vector<i64> sorted_reps;
    for (const auto& kv : lifts) sorted_reps.push_back(kv.first);
    out.set("representatives", jv::ints(sorted_reps));
    js::Value lifts_json = jv::obj();
    for (i64 rep : lift_order) lifts_json.set(std::to_string(rep), jv::i(lifts.at(rep)));
    out.set("lifts_by_representative", lifts_json);
    out.set("q12_alpha3", jv::i(floors.at({12, 3})));
    js::Value caps_json = jv::obj();
    for (const auto& [degree, cap] : caps) caps_json.set(std::to_string(degree), jv::i(cap));
    out.set("caps", caps_json);
    out.set("maximum_incidence", jv::i(best));
    out.set("required_incidence", jv::i(39));
    out.set("negative_shape_controls", jv::i(4));
    return out;
}

}  // namespace

js::Value matching_inventory(const js::Value& cover, const std::vector<FreeCase>& cases, const FloorMap& floors) {
    const Paths& P = paths();
    js::Value profiles = read_json(util::join(P.G4, "w286-cover.json")).at("profiles");
    js::Value eligible = jv::arr();
    for (const js::Value& item : profiles.arr)
        if (count_value(item.at("degrees"), 5) >= 4) eligible.push(jv::i(count_value(item.at("degrees"), 7)));
    py::require(equals_ints(eligible, {2, 3, 4}));
    js::Value result = bind_matching(cover, cases, floors);
    bool in = false;
    for (const js::Value& e : eligible.arr)
        if (js::equal(e, result.at("anchors"))) in = true;
    py::require(in);
    return result;
}

// ---------------------------------------------------------------------------------------
// w286_profiles: chunks, close_two

std::vector<js::Value> chunks(const std::string& path, const Prepared& P) {
    constexpr size_t CHUNK = 128;
    std::vector<js::Value> stored;
    const js::Value& reps = P.cover.at("representatives");
    std::string cover_id = identity(P.cover);
    std::vector<std::string> files;
    for (const std::string& name : util::list_dir(util::join(path, "chunks")))
        if (name.size() >= 5 && name.compare(name.size() - 5, 5, ".json") == 0) files.push_back(name);
    for (size_t number = 0; number < files.size(); ++number) {
        char expected[32];
        std::snprintf(expected, sizeof expected, "%04zu.json", number);
        py::require(files[number] == expected, "chunk file name");
        js::Value data = read_json(util::join(util::join(path, "chunks"), files[number]));
        const js::Value& items = data.at("records");
        py::require(js::equal(data.at("cover_sha256"), jv::s(cover_id)) && js::equal(data.at("chunk"), jv::i((i64)number)) &&
                    js::equal(data.at("first_offset"), jv::i((i64)stored.size())));
        py::require(items.size() > 0 && items.size() <= CHUNK && (items.size() == CHUNK || number + 1 == files.size()), "chunk size");
        size_t available = reps.arr.size() > stored.size() ? std::min(reps.arr.size() - stored.size(), items.size()) : 0;
        if (available != items.size()) throw py::ValueError("zip() argument 2 is longer than argument 1");
        for (size_t k = 0; k < items.arr.size(); ++k) {
            i64 index = reps.arr[stored.size() + k].as_i64();
            validate(index, case_at(P.cases, index), P, nullptr, items.arr[k], true);
        }
        for (const js::Value& item : items.arr) stored.push_back(item);
    }
    return stored;
}

namespace {

void terminal_job(const std::string& dir) {   // w286_profiles.terminal
    js::Value receipt = read_json(util::join(dir, "job.json"));
    py::require(js::equal(receipt.at("status"), jv::s("PASS")) && js::equal(receipt.at("child_returncode"), jv::i(0)));
}

const i64 TARGETS[4] = {19, 21, 24, 29};

}  // namespace

void close_two(const std::string& out, const Prepared& P, const js::Value& matches, const SaveFn& save) {
    const Paths& PP = paths();
    const std::string SOURCE2 = util::join(PP.G4, "w286-two-anchor-batch-v1");
    const std::string LIFT2 = util::join(PP.G4, "w286-two-anchor-lift-v1");
    terminal_job(SOURCE2);
    terminal_job(LIFT2);
    std::string cover_id = identity(P.cover);
    py::require(identity(read_json(util::join(SOURCE2, "cover.json"))) == cover_id);
    std::vector<js::Value> records = read_prefix(util::join(SOURCE2, "checkpoint.json"), P);
    js::Value record_array = jv::arr();
    for (const js::Value& r : records) record_array.push(r);
    js::Value prior = read_json(util::join(SOURCE2, "verified.json"));
    py::require(prior.at("status").as_str() == "W286_TWO_ANCHOR_COMPLETE_COVER_PARTIAL_EXCLUSION");
    py::require(js::equal(prior.at("cover_sha256"), jv::s(cover_id)) && js::equal(prior.at("checkpoint_sha256"), jv::s(identity(record_array))));
    {
        std::vector<i64> residual_cases;
        for (const js::Value& r : records)
            if (js::equal(r.at("decision"), jv::s("residual"))) residual_cases.push_back(r.at("case").as_i64());
        py::require(records.size() == 426 && residual_cases == std::vector<i64>({6, 19, 21, 24, 29}));
    }
    js::Value approved = read_json(util::join(LIFT2, "verified.json"));
    js::Value lifted = read_json(util::join(LIFT2, "lifted.json"));
    py::require(approved.at("status").as_str() == "W286_ACTIVE_SUPPORT_EXACT_REPLAY_PASS" && equals_ints(approved.at("unresolved_cases"), {6}));
    py::require(js::equal(approved.at("cover_sha256"), jv::s(cover_id)) && js::equal(lifted.at("cover_sha256"), jv::s(cover_id)) &&
                js::equal(approved.at("proposal_sha256"), jv::s(identity(lifted))));
    py::require(lifted.at("status").as_str() == "W286_ACTIVE_SUPPORT_PROPOSALS" && !truthy_value(lifted.at("still_pending")));
    py::require(equals_ints(matches.at("case_indices"), {6}) && equals_ints(matches.at("representatives"), {6}));
    // replacements = {item['case']: item for item in lifted['lifted']}: first position, last value
    std::vector<i64> order;
    std::map<i64, js::Value> replacements;
    for (const js::Value& item : lifted.at("lifted").arr) {
        i64 key = item.at("case").as_i64();
        if (!replacements.count(key)) order.push_back(key);
        replacements[key] = item;
    }
    py::require(order == std::vector<i64>({19, 21, 24, 29}) && equals_ints(approved.at("exact_cases"), {19, 21, 24, 29}));
    {
        js::Value r = jv::obj();
        r.set("case", jv::i(6));
        r.set("case_sha256", jv::s(identity(case_at(P.cases, 6).to_json())));
        r.set("attempts", jv::arr());
        r.set("decision", jv::s("analytic_2K2"));
        if (!replacements.count(6)) order.push_back(6);
        replacements[6] = r;
    }
    for (size_t offset = 0; offset < records.size(); ++offset) {
        i64 index = records[offset].at("case").as_i64();
        auto rep = replacements.find(index);
        if (rep == replacements.end()) {
            py::require(!js::equal(records[offset].at("decision"), jv::s("residual")));
            continue;
        }
        py::require(js::equal(records[offset].at("decision"), jv::s("residual")));
        const js::Value& replacement = rep->second;
        if (index != 6) {
            py::require(js::equal(replacement.at("attempts").at(0), records[offset].at("attempts").at(0)));
            const js::Value& last = records[offset].at("attempts").arr.at(records[offset].at("attempts").arr.size() - 1);
            js::Value expected = last;
            expected.set("outcome", jv::s("checked"));
            const js::Value& rlast = replacement.at("attempts").arr.at(replacement.at("attempts").arr.size() - 1);
            py::require(js::equal(rlast, expected));
        }
        auto old = P.old.find(index);
        validate(index, case_at(P.cases, index), P, old == P.old.end() ? nullptr : &old->second, replacement, true);
        records[offset] = replacement;
    }
    for (const js::Value& r : records) py::require(!js::equal(r.at("decision"), jv::s("residual")));
    save(util::join(out, "cover.json"), P.cover);
    js::Value closure = jv::obj();
    closure.set("context", P.cover.at("context"));
    closure.set("cover_sha256", jv::s(cover_id));
    closure.set("replacements", jv::ints(order));
    js::Value rec = jv::arr();
    for (const js::Value& r : records) rec.push(r);
    closure.set("records", rec);
    save(util::join(out, "closure.json"), closure);
    summarize(out, P.cover, P.cases, records, save);
}

// ---------------------------------------------------------------------------------------
// w286_lift (verify mode)

void lift_verify(const std::string& out, const SaveFn& save) {
    const Paths& PP = paths();
    const std::string SOURCE = util::join(PP.G4, "w286-two-anchor-batch-v1");
    py::require(util::parent(util::resolve(out)) == util::resolve(PP.G4) && util::is_dir(out));
    // inputs()
    Prepared P = prepare();
    std::string cover_id = identity(P.cover);
    py::require(identity(read_json(util::join(SOURCE, "cover.json"))) == cover_id);
    {
        js::Value terminal = read_json(util::join(SOURCE, "job.json"));
        py::require(js::equal(terminal.at("status"), jv::s("PASS")) && js::equal(terminal.at("child_returncode"), jv::i(0)));
    }
    js::Value verified = read_json(util::join(SOURCE, "verified.json"));
    js::Value queued = read_json(util::join(SOURCE, "residuals.json"));
    py::require(verified.at("status").as_str() == "W286_TWO_ANCHOR_COMPLETE_COVER_PARTIAL_EXCLUSION");
    py::require(js::equal(verified.at("cover_sha256"), jv::s(cover_id)) && js::equal(queued.at("cover_sha256"), jv::s(cover_id)) &&
                equals_ints(queued.at("context"), CONTEXT));
    js::Value checkpoint = read_json(util::join(SOURCE, "checkpoint.json"));
    py::require(js::equal(checkpoint.at("cover_sha256"), jv::s(cover_id)) &&
                js::equal(jv::s(identity(checkpoint.at("records"))), verified.at("checkpoint_sha256")));
    {
        js::Value cases_of_records = jv::arr();
        for (const js::Value& item : checkpoint.at("records").arr) cases_of_records.push(item.at("case"));
        py::require(js::equal(cases_of_records, P.cover.at("representatives")));
    }
    std::vector<i64> record_order;
    std::map<i64, js::Value> residuals;
    for (const js::Value& item : checkpoint.at("records").arr)
        if (js::equal(item.at("decision"), jv::s("residual"))) {
            i64 key = item.at("case").as_i64();
            if (!residuals.count(key)) record_order.push_back(key);
            residuals[key] = item;
        }
    {
        std::vector<i64> expected = {6, TARGETS[0], TARGETS[1], TARGETS[2], TARGETS[3]};
        py::require(record_order == expected);
        js::Value queue_cases = jv::arr();
        for (const js::Value& item : queued.at("cases").arr) queue_cases.push(item.at("case"));
        py::require(equals_ints(queue_cases, expected));
    }
    for (const js::Value& item : queued.at("cases").arr) {
        i64 index = item.at("case").as_i64();
        const js::Value& clean = residuals.at(index);
        for (size_t k = 0; k < clean.keys.size(); ++k) py::require(js::equal(item.at(clean.keys[k]), clean.vals[k]));
        std::string pattern_id = identity(item.at("necessary_pattern"));
        py::require(js::equal(clean.at("case_sha256"), jv::s(pattern_id)) && pattern_id == identity(case_at(P.cases, index).to_json()));
        auto old = P.old.find(index);
        validate(index, case_at(P.cases, index), P, old == P.old.end() ? nullptr : &old->second, clean);
    }
    // verify mode
    js::Value data = read_json(util::join(out, "lifted.json"));
    py::require(data.at("status").as_str() == "W286_ACTIVE_SUPPORT_PROPOSALS" && js::equal(data.at("cover_sha256"), jv::s(cover_id)));
    const js::Value& found = data.at("lifted");
    const js::Value& pending = data.at("still_pending");
    {
        std::vector<i64> all;
        for (const js::Value& item : found.arr) all.push_back(item.at("case").as_i64());
        for (const js::Value& p : pending.arr) all.push_back(p.as_i64());
        std::sort(all.begin(), all.end());
        py::require(all == std::vector<i64>(TARGETS, TARGETS + 4));
    }
    for (i64 index : TARGETS) {
        const FreeCase& c = case_at(P.cases, index);
        const js::Value& source = residuals.at(index);
        const js::Value& source_last = source.at("attempts").arr.at(source.at("attempts").arr.size() - 1);
        py::require(js::equal(source_last.at("outcome"), jv::s("rationalization_miss")));
        Matrix M = matrix("capacity_edgeflow", c, P);
        js::Value expected = M.binding;
        expected.set("outcome", jv::s("rationalization_miss"));
        py::require(js::equal(source_last, expected));
        bool is_pending = false;
        for (const js::Value& p : pending.arr)
            if (js::equal(p, jv::i(index))) is_pending = true;
        if (!is_pending) {
            const js::Value* record = nullptr;
            i64 n = 0;
            for (const js::Value& item : found.arr)
                if (js::equal(item.at("case"), jv::i(index))) {
                    record = &item;
                    ++n;
                }
            if (n != 1) throw py::ValueError("expected exactly one lifted record");
            py::require(js::equal(record->at("attempts").at(0), source.at("attempts").at(0)));
            validate(index, c, P, nullptr, *record);
        }
    }
    js::Value summary = jv::obj();
    summary.set("status", jv::s("W286_ACTIVE_SUPPORT_EXACT_REPLAY_PASS"));
    summary.set("cover_sha256", jv::s(cover_id));
    summary.set("proposal_sha256", jv::s(identity(data)));
    js::Value exact = jv::arr();
    for (const js::Value& item : found.arr) exact.push(item.at("case"));
    summary.set("exact_cases", exact);
    js::Value unresolved = jv::arr();
    unresolved.push(jv::i(6));
    for (const js::Value& p : pending.arr) unresolved.push(p);
    summary.set("unresolved_cases", unresolved);
    summary.set("profile_closed", jv::b(false));
    save(util::join(out, "verified.json"), summary);
    std::cout << js::py_repr(summary) << "\n" << std::flush;
}

// ---------------------------------------------------------------------------------------
// coverage.closed_w286

bool closed_w286(const std::string& job, int anchors, js::Value& summary_out) {
    // coverage.terminal(job)
    {
        js::Value result = read_json(util::join(job, "job.json"));
        py::require(js::equal(result.at("owner"), jv::s("p-818ccf6f55a9")) && js::equal(result.at("fleet"), jv::s("f-b29b10391140")));
        py::require(js::equal(result.at("status"), jv::s("PASS")) && js::equal(result.at("child_returncode"), jv::i(0)) && result.at("reason").is_null());
        py::Q limit = py::Q::from_integer_string("1073741824");
        py::require(number_of(result.at("max_bytes")) <= limit && number_of(result.at("peak_bytes")) < number_of(result.at("max_bytes")));
    }
    js::Value summary = read_json(util::join(job, "verified.json"));
    js::Value cover = read_json(util::join(job, "cover.json"));
    js::Value queue = read_json(util::join(job, "residuals.json"));
    std::string prefix = "W286_" + case_name(anchors) + "_ANCHOR_";
    std::string cover_id = identity(cover);
    py::require(js::equal(summary.at("context"), context_json()) && js::equal(cover.at("context"), context_json()) &&
                js::equal(queue.at("context"), context_json()));
    py::require(js::equal(summary.at("degrees"), cover.at("degrees")) && count_value(cover.at("degrees"), 7) == anchors);
    py::require(js::equal(cover.at("status"), jv::s(prefix + "MATCHED_COVERS")));
    py::require(js::equal(summary.at("cover_sha256"), jv::s(cover_id)) && js::equal(queue.at("cover_sha256"), jv::s(cover_id)));
    py::require(summary.at("profile_closed").is_bool());
    std::vector<js::Value> records;
    if (anchors == 2) {
        js::Value ledger = read_json(util::join(job, "closure.json"));
        py::require(js::equal(ledger.at("cover_sha256"), jv::s(cover_id)));
        records = ledger.at("records").arr;
    } else {
        std::vector<std::string> files;
        for (const std::string& name : util::list_dir(util::join(job, "chunks")))
            if (name.size() >= 5 && name.compare(name.size() - 5, 5, ".json") == 0) files.push_back(name);
        for (size_t number = 0; number < files.size(); ++number) {
            char expected[32];
            std::snprintf(expected, sizeof expected, "%04zu.json", number);
            py::require(files[number] == expected);
            js::Value ledger = read_json(util::join(util::join(job, "chunks"), files[number]));
            py::require(js::equal(ledger.at("cover_sha256"), jv::s(cover_id)) && js::equal(ledger.at("first_offset"), jv::i((i64)records.size())) &&
                        js::equal(ledger.at("chunk"), jv::i((i64)number)));
            for (const js::Value& r : ledger.at("records").arr) records.push_back(r);
        }
    }
    js::Value record_array = jv::arr();
    for (const js::Value& r : records) record_array.push(r);
    py::require(js::equal(summary.at("checkpoint_sha256"), jv::s(identity(record_array))));
    {
        js::Value cases_of_records = jv::arr(), hashes = jv::arr(), expected_hashes = jv::arr();
        for (const js::Value& r : records) {
            cases_of_records.push(r.at("case"));
            hashes.push(r.at("case_sha256"));
        }
        py::require(js::equal(cases_of_records, cover.at("representatives")));
        for (const js::Value& index : cover.at("representatives").arr) expected_hashes.push(cover.at("case_sha256").at(index.as_i64()));
        py::require(js::equal(hashes, expected_hashes));
    }
    py::require(js::equal(summary.at("empty_excluded"), jv::i(1)) && cover.at("empty_excluded").is_bool() && cover.at("empty_excluded").b);
    // decisions = {row['case']: row['decision'] for row in records}
    std::vector<i64> decision_order;
    std::map<i64, std::string> decisions;
    static const std::set<std::string> ALLOWED = {"analytic_K2", "analytic_star", "analytic_2K2", "scalar", "capacity_edgeflow", "residual"};
    for (const js::Value& r : records) {
        i64 key = r.at("case").as_i64();
        if (!r.at("decision").is_str()) throw py::TypeError("unhashable decision");
        if (!decisions.count(key)) decision_order.push_back(key);
        decisions[key] = r.at("decision").s;
    }
    for (const auto& kv : decisions) py::require(ALLOWED.count(kv.second) > 0);
    {
        OrderedCounter by_result;
        for (i64 key : decision_order) ++by_result[decisions.at(key)];
        py::require(js::equal(summary.at("representatives_by_result"), counter_json(by_result)));
    }
    {
        js::Value expected_maps = jv::arr();
        const js::Value& maps = cover.at("maps");
        for (const js::Value& row : maps.arr) expected_maps.push(row.at("case"));
        js::Value range = jv::arr();
        for (i64 i = 1; i < cover.at("census").at("cases").as_i64(); ++i) range.push(jv::i(i));
        py::require(js::equal(expected_maps, range));
        OrderedCounter accounted;
        for (const js::Value& row : maps.arr) ++accounted[decisions.at(row.at("representative").as_i64())];
        py::require(js::equal(summary.at("labeled_nonempty_by_result"), counter_json(accounted)));
        js::Value queued_cases = jv::arr(), residual_cases = jv::arr();
        for (const js::Value& r : queue.at("cases").arr) queued_cases.push(r.at("case"));
        for (i64 key : decision_order)
            if (decisions.at(key) == "residual") residual_cases.push(jv::i(key));
        py::require(js::equal(queued_cases, residual_cases));
        py::Q total;
        for (const js::Value& r : queue.at("cases").arr) total += number_of(r.at("labeled_assignments"));
        py::require(total == py::Q((long)accounted.get("residual")));
        py::require(js::equal(summary.at("profile_closed"), jv::b(queue.at("cases").arr.empty())));
        bool closed = summary.at("profile_closed").b;
        py::require(js::equal(summary.at("status"), jv::s(prefix + (closed ? "COMPLETE_EXCLUSION_PASS" : "COMPLETE_COVER_PARTIAL_EXCLUSION"))));
        if (closed) {
            summary_out = summary;
            return true;
        }
    }
    return false;
}

// ---------------------------------------------------------------------------------------
// step mains

namespace {

std::string path_of(const std::string& dir, const char* name) { return util::join(dir, name); }

}  // namespace

int step17(const std::vector<std::string>&) {
    const Paths& PP = paths();
    const std::string base = PP.G4;
    regression();
    const std::string batch_dir = util::join(base, "w286-two-anchor-batch-v1");
    const std::string lift_dir = util::join(base, "w286-two-anchor-lift-v1");
    for (const std::string& dir : {batch_dir, lift_dir}) terminal_job(dir);
    std::map<std::string, js::Value> outputs;
    SaveFn compare = [&](const std::string& path, const js::Value& value) {
        py::require(!outputs.count(path) && js::equal(value, read_json(path)), "output differs from the shipped file: " + path);
        outputs[path] = value;
    };
    {
        Prepared P = prepare();
        bank_verify(batch_dir, P, compare);
    }
    lift_verify(lift_dir, compare);
    py::require(outputs.size() == 3);
    const js::Value& partial = outputs.at(path_of(batch_dir, "verified.json"));
    const js::Value& exact = outputs.at(path_of(lift_dir, "verified.json"));
    const js::Value& queue = outputs.at(path_of(batch_dir, "residuals.json")).at("cases");
    py::require(js::equal(partial.at("cover_sha256"), exact.at("cover_sha256")) && js::equal(partial.at("empty_excluded"), jv::i(1)));
    {
        std::vector<i64> degrees;
        for (int i = 0; i < 2; ++i) degrees.push_back(7);
        for (int i = 0; i < 12; ++i) degrees.push_back(6);
        for (int i = 0; i < 4; ++i) degrees.push_back(5);
        for (int i = 0; i < 4; ++i) degrees.push_back(4);
        py::require(equals_ints(partial.at("context"), CONTEXT) && equals_ints(partial.at("degrees"), degrees));
    }
    {
        std::set<i64> distinct;
        for (const js::Value& x : exact.at("exact_cases").arr) distinct.insert(x.as_i64());
        py::require(queue.size() == 5 && exact.at("exact_cases").size() == distinct.size() && distinct.size() == 4);
        std::vector<i64> queued, wanted = {6};
        for (const js::Value& r : queue.arr) queued.push_back(r.at("case").as_i64());
        for (const js::Value& x : exact.at("exact_cases").arr) wanted.push_back(x.as_i64());
        std::sort(queued.begin(), queued.end());
        std::sort(wanted.begin(), wanted.end());
        py::require(queued == wanted);
        py::require(equals_ints(exact.at("unresolved_cases"), {6}) && !distinct.count(6));
    }
    step16({});
    {
        i64 representatives_total = 0, labeled_total = 0;
        for (const js::Value& v : partial.at("representatives_by_result").vals) representatives_total += v.as_i64();
        for (const js::Value& v : partial.at("labeled_nonempty_by_result").vals) labeled_total += v.as_i64();
        py::require(representatives_total == 426);
        py::require(labeled_total == 795);
    }
    // The final checker accepts this profile through w286-matching-review-v1. Rebuild it and require
    // every file the producer's close_two writes to equal the shipped one.
    const std::string review = util::join(base, "w286-matching-review-v1");
    Prepared P = prepare(2);
    js::Value matched = matching_inventory(P.cover, P.cases, P.floors);
    std::set<std::string> rebuilt;
    SaveFn compare_review = [&](const std::string& path, const js::Value& value) {
        py::require(util::parent(path) == review && !rebuilt.count(util::basename(path)), "review file");
        py::require(js::equal(value, read_json(path)), util::basename(path) + " differs from the rebuilt closure");
        rebuilt.insert(util::basename(path));
    };
    close_two(review, P, matched, compare_review);
    py::require(rebuilt == std::set<std::string>({"cover.json", "closure.json", "residuals.json", "verified.json"}));
    std::cout << "W286_TWO_ANCHOR_PROFILE_REPLAY_PASS: empty plus 795 nonempty labeled cases; 426 representatives;"
                 " combined closure w286-matching-review-v1 rebuilt.\n"
              << std::flush;
    return 0;
}

namespace {

int higher_anchors(int anchors) {
    const Paths& PP = paths();
    const std::string job = util::join(PP.G4, "w286-" + std::to_string(anchors) + "-anchor-batch-v1");
    js::Value closed;
    py::require(closed_w286(job, anchors, closed));
    Prepared P = prepare(anchors);
    py::require(P.old.empty() && identity(P.cover) == identity(read_json(util::join(job, "cover.json"))));
    js::Value matching = matching_inventory(P.cover, P.cases, P.floors);
    py::require(identity(matching) == identity(read_json(util::join(job, "matching.json"))));
    std::vector<js::Value> records = chunks(job, P);
    {
        js::Value cases_of_records = jv::arr(), analytic_cases = jv::arr();
        for (const js::Value& r : records) {
            cases_of_records.push(r.at("case"));
            if (js::equal(r.at("decision"), jv::s("analytic_2K2"))) analytic_cases.push(r.at("case"));
        }
        py::require(js::equal(cases_of_records, P.cover.at("representatives")));
        py::require(js::equal(analytic_cases, matching.at("representatives")));
    }
    std::pair<size_t, size_t> expected = anchors == 3 ? std::make_pair<size_t, size_t>(6141, 10732) : std::make_pair<size_t, size_t>(5813, 8889);
    py::require(records.size() == expected.first && P.cases.size() == expected.second);
    std::set<std::string> checked;
    SaveFn compare = [&](const std::string& path, const js::Value& value) {
        py::require(!checked.count(util::basename(path)) && identity(value) == identity(read_json(path)), "output differs from the shipped file: " + path);
        checked.insert(util::basename(path));
    };
    summarize(job, P.cover, P.cases, records, compare);
    py::require(checked == std::set<std::string>({"residuals.json", "verified.json"}));
    for (const char* kind : {"scalar", "capacity_edgeflow"}) {
        const js::Value* row = nullptr;
        for (const js::Value& r : records)
            if (js::equal(r.at("decision"), jv::s(kind))) {
                row = &r;
                break;
            }
        if (!row) throw py::Exception("StopIteration");
        i64 index = row->at("case").as_i64();
        for (int variant = 0; variant < 3; ++variant) {
            js::Value faulty = *row;
            if (variant == 0) faulty.set("case", jv::i(index + 1));
            else if (variant == 1) faulty.set("dual", jv::arr());
            else faulty.set("b_dot_dual", jv::i(0));
            bool rejected = false;
            try {
                validate(index, case_at(P.cases, index), P, nullptr, faulty, true);
            } catch (const py::AssertionError&) {
                rejected = true;
            }
            if (!rejected) throw py::AssertionError("malformed graph record accepted");
        }
    }
    std::cout << "HIGHER_ANCHOR_REPLAY_PASS anchors=" << anchors << " representatives=" << records.size() << " controls=6\n" << std::flush;
    return 0;
}

}  // namespace

int step19(const std::vector<std::string>&) { return higher_anchors(3); }
int step20(const std::vector<std::string>&) { return higher_anchors(4); }

}  // namespace d4g
