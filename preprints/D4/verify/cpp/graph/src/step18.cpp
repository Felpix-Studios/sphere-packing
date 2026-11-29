// Step 18: check_d4_t12.py (D4/t12_duals.py in verify mode).
#include <algorithm>
#include <iostream>
#include <set>

#include "catalog.hpp"
#include "fpart.hpp"
#include "jx.hpp"
#include "paths.hpp"
#include "steps.hpp"
#include "t12.hpp"

namespace d4g {

namespace {

std::string repr_counts(const OrderedCounter& c) {   // repr(dict(counter))
    std::string s = "{";
    for (size_t i = 0; i < c.items.size(); ++i)
        s += std::string(i ? ", " : "") + "'" + c.items[i].first + "': " + std::to_string(c.items[i].second);
    return s + "}";
}

}  // namespace

int step18(const std::vector<std::string>&) {
    const Paths& P = paths();
    std::string base = P.G4;
    std::string job = util::join(base, "t12-verify-v2");
    js::Value expected = read_json(util::join(job, "verified.json"));
    // t12_duals.main() in verify mode
    std::string seed_path = util::join(base, "w287-replay-v1/seed10.json");
    py::require(util::is_dir(job) && util::parent(util::resolve(job)) == util::resolve(base));
    regression();
    HullTable table = make_table("v10");
    std::string table_id = digest(table.lower);
    js::Value seed_receipt = read_json(seed_path);
    py::require(seed_receipt.at("status").as_str() == "EXACT_TENTH_TRIANGLE_SEED_PASS");
    py::require(seed_receipt.at("fresh_small_RUP_refutations").as_i64() == (i64)seed_receipt.at("refutations").size() &&
                seed_receipt.at("refutations").size() == 425);
    py::require(seed_receipt.at("new_table_sha256").as_str() == table_id);
    Catalog cat = load_catalog();
    py::require(catalog_verify(cat).at("total_exact_maps").as_i64() == 10089);
    js::Value cycle = read_json(util::join(P.fresh, "t12_W282_cycle_rule.json"));
    py::require(cycle.at("status").as_str() == "EXACT_C5_T12_FREEPART_EXCLUSION_PASS" && cycle.at("survivors").as_i64() == 0);
    js::Value reconstruction = read_json(util::join(P.G4, "reconstruction.json"));
    std::vector<js::Value> profiles;
    std::set<std::vector<i64>> keys;
    for (const js::Value& row : reconstruction.at("cheaper_profiles").arr) {
        i64 e = row.at("E").as_i64(), w = row.at("W").as_i64(), t = row.at("T").as_i64();
        if ((e == 61 && w == 280 && t == 12) || (e == 61 && w == 281 && t == 12)) {
            profiles.push_back(row);
            std::vector<i64> key = {e, w, t};
            for (const js::Value& x : row.at("degrees").arr) key.push_back(x.as_i64());
            keys.insert(key);
        }
    }
    py::require(profiles.size() == keys.size() && keys.size() == 3);
    js::Value covered = cover_rows(profiles, table.lower, cat);
    FloorMap minima = floors_by_order(table.lower);
    std::string candidate_path = util::join(base, "t12-replay-v1/candidates.json");
    js::Value candidates = read_json(candidate_path);
    py::require(candidates.at("status").as_str() == "T12_DUAL_PROPOSALS_ONLY" && candidates.at("triangle_table").as_str() == table_id);
    py::require(candidates.at("profiles").size() == 3);
    js::Value records = jv::arr();
    std::vector<OrderedCounter> all_counts;
    for (size_t index = 0; index < covered.arr.size(); ++index) {
        const js::Value& profile = covered.arr[index];
        py::require(truthy(profile.at("empty_U").at("empty_U_excluded")));
        js::Value record = jv::obj();
        record.set("context", jv::ints({61, profile.at("W").as_i64(), 12}));
        record.set("degrees", profile.at("degrees"));
        OrderedCounter counts;
        js::Value cases = jv::arr();
        const js::Value& saved = candidates.at("profiles").arr[index];
        py::require(js::equal(saved.at("context"), record.at("context")) && js::equal(saved.at("degrees"), record.at("degrees")));
        const js::Value& survivors = profile.at("surviving_free_parts");
        py::require(saved.at("cases").size() == survivors.size());
        for (size_t number = 0; number < survivors.arr.size(); ++number) {
            js::Value part = survivors.arr[number];   // dict(part, ambient=list(...), external_degrees=list(...)): the same JSON
            TypeCase c = enrich(profile, part, cat);
            js::Value statement = jv::obj();
            if (is_five_cycle(c)) {
                statement.set("free_part", part);
                statement.set("verdict", jv::s("inherited C5 exclusion"));
                py::require(js::equal(saved.at("cases").arr[number], statement));
            } else {
                TypeSystem ts = t12_constraints(c, table.lower, minima);
                py::require(ts.A.size() == ts.b.size());
                for (const auto& row : ts.A) py::require(row.size() == ts.types.size());
                std::string matrix_id = fingerprint(ts.types, ts.A, ts.b);
                const js::Value& old = saved.at("cases").arr[number];
                py::require(js::equal(old.at("free_part"), part) && old.at("matrix_sha256").as_str() == matrix_id);
                const js::Value& dual = old.at("dual");
                if (!dual.is_null()) py::require(certify(ts.A, ts.b, ts.types.size(), dual));
                statement.set("free_part", part);
                statement.set("matrix_sha256", jv::s(matrix_id));
                statement.set("types", jv::i((i64)ts.types.size()));
                statement.set("rows", jv::i((i64)ts.b.size()));
                statement.set("dual", dual);
                statement.set("verdict", jv::s(dual.is_null() ? "unresolved" : "integer_Farkas"));
            }
            ++counts[statement.at("verdict").as_str()];
            cases.push(statement);
        }
        i64 total = 0;
        for (const auto& kv : counts.items) total += kv.second;
        py::require(total == (i64)survivors.size());
        js::Value cc = jv::obj();
        for (const auto& [k, v] : counts.items) cc.set(k, jv::i(v));
        record.set("counts", cc);
        record.set("cases", cases);
        records.push(record);
        all_counts.push_back(counts);
        std::cout << "[61, " << profile.at("W").as_i64() << ", 12] " << repr_counts(counts) << "\n" << std::flush;
    }
    i64 closed = 0;
    for (const OrderedCounter& c : all_counts) closed += c.get("unresolved") ? 0 : 1;
    js::Value result = jv::obj();
    result.set("status", jv::s("EXACT_T12_COVER_AND_DUAL_CHECKS_PASS"));
    result.set("triangle_table", jv::s(table_id));
    result.set("seed_receipt", jv::s("<repo>/work/active/g-a74ebb3957e4/D4/w287-replay-v1/seed10.json"));
    result.set("profiles", records);
    result.set("negative_controls", jv::i(8));
    result.set("closed_profiles", jv::i(closed));
    py::require(js::equal(result, expected), "T12 replay differs from verified.json");
    py::require(expected.at("status").as_str() == "EXACT_T12_COVER_AND_DUAL_CHECKS_PASS" && expected.at("closed_profiles").as_i64() == 3);
    std::vector<i64> farkas, cycles;
    for (const js::Value& row : expected.at("profiles").arr) {
        const js::Value& counts = row.at("counts");
        for (const std::string& k : counts.keys) py::require(k == "integer_Farkas" || k == "inherited C5 exclusion");
        const js::Value* f = counts.get("integer_Farkas");
        const js::Value* y = counts.get("inherited C5 exclusion");
        farkas.push_back(f ? f->as_i64() : 0);
        cycles.push_back(y ? y->as_i64() : 0);
    }
    auto list = [](const std::vector<i64>& v) {
        std::string s = "[";
        for (size_t i = 0; i < v.size(); ++i) s += std::string(i ? ", " : "") + std::to_string(v[i]);
        return s + "]";
    };
    std::cout << "D4_T12_REPLAY_PASS: 3 profiles, integer Farkas " << list(farkas) << ", five-cycle cases " << list(cycles) << ", 8 controls\n"
              << std::flush;
    return 0;
}

}  // namespace d4g
