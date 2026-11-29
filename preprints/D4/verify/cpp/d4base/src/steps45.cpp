#include "steps45.hpp"

#include <flint/arb.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <iostream>
#include <map>
#include <set>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4::steps45 {

namespace {

using Key = std::vector<long long>;

void assert_that(bool cond) { py::require(cond, "assertion failed"); }

js::Value JI(long long x) { return js::Value::integer(x); }

long long int_of(const js::Value& v) { return v.as_i64(); }

Q fraction_of(const js::Value& v) {
    if (v.is_str()) return Q::parse(v.s);
    if (v.is_int()) return d4::fraction_of_int(v);
    throw py::TypeError("argument should be a string or a Rational instance");
}

bool eq(const js::Value& a, const js::Value& b) { return js::equal(a, b); }

// Python truthiness of a decoded JSON value
bool truthy(const js::Value& v) {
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

// exact value of a JSON number for comparisons (bool counts as 0 or 1, as in Python)
Q number_of(const js::Value& v) {
    if (v.is_int()) return d4::fraction_of_int(v);
    if (v.is_bool()) return Q(v.b ? 1L : 0L);
    if (v.is_float()) return Q::from_double(v.f);
    throw py::TypeError("'<=' not supported between instances of '" + d4::type_name(v) + "' and 'int'");
}
bool eq(const js::Value& a, long long b) { return js::equal(a, JI(b)); }
bool eq(const js::Value& a, int b) { return js::equal(a, JI(b)); }
bool eq(const js::Value& a, const char* b) { return js::equal(a, js::Value::str(b)); }

std::string identity(const js::Value& data) {
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    return util::sha256_hex(js::dump(data, o));
}

bool is_file(const std::string& p) { return util::is_file(p); }

// pathlib: Path.parts of an absolute path, '/' first
std::vector<std::string> parts_of(const std::string& path) {
    std::vector<std::string> parts;
    size_t i = 0;
    if (!path.empty() && path[0] == '/') { parts.push_back("/"); i = 1; }
    while (i < path.size()) {
        size_t j = path.find('/', i);
        if (j == std::string::npos) j = path.size();
        if (j > i && path.substr(i, j - i) != ".") parts.push_back(path.substr(i, j - i));
        i = j + 1;
    }
    return parts;
}

bool is_relative_to(const std::string& path, const std::string& base) {
    std::vector<std::string> a = parts_of(path), b = parts_of(base);
    return a.size() >= b.size() && std::equal(b.begin(), b.end(), a.begin());
}

struct Coverage {
    std::set<Key> keys;
    std::map<Key, std::string> checked;

    Key covered_key(const js::Value& row, const js::Value* context) const {
        Key k;
        if (context && context->is_array() && !context->arr.empty()) {
            for (const js::Value& c : context->arr) k.push_back(int_of(c));
        } else {
            k = {int_of(row.at("E")), int_of(row.at("W")), int_of(row.at("T"))};
        }
        for (const js::Value& d : row.at("degrees").arr) k.push_back(int_of(d));
        return k;
    }

    void add(const js::Value& row, const std::string& source_rel, const js::Value* context = nullptr) {
        Key key = covered_key(row, context);
        assert_that(keys.count(key) == 1 && checked.count(key) == 0);
        checked[key] = source_rel;
    }

    void terminal(const std::string& job) const {
        js::Value result = read_json(util::join(job, "job.json"));
        assert_that(eq(result.at("owner"), "p-818ccf6f55a9") && eq(result.at("fleet"), "f-b29b10391140"));
        assert_that(eq(result.at("status"), "PASS") && eq(result.at("child_returncode"), 0) && result.at("reason").is_null());
        const js::Value& mx = result.at("max_bytes");
        const js::Value& peak = result.at("peak_bytes");
        assert_that(number_of(mx) <= Q((long)(1024LL * 1024 * 1024)) && number_of(peak) < number_of(mx));
    }

    // returns the summary when the profile is closed, else a null value
    js::Value closed_w286(const std::string& job, int anchors) const {
        terminal(job);
        js::Value summary = read_json(util::join(job, "verified.json"));
        js::Value cover = read_json(util::join(job, "cover.json"));
        js::Value queue = read_json(util::join(job, "residuals.json"));
        js::Value context = js::Value::array();
        context.push(JI(61)); context.push(JI(286)); context.push(JI(13));
        const std::string names[5] = {"", "", "TWO", "THREE", "FOUR"};
        std::string prefix = "W286_" + names[anchors] + "_ANCHOR_";
        std::string cover_id = identity(cover);
        assert_that(eq(summary.at("context"), context) && eq(cover.at("context"), context) && eq(queue.at("context"), context));
        assert_that(eq(summary.at("degrees"), cover.at("degrees")));
        long count7 = 0;
        for (const js::Value& d : cover.at("degrees").arr) if (eq(d, 7)) count7++;
        assert_that(count7 == anchors);
        assert_that(eq(cover.at("status"), (prefix + "MATCHED_COVERS").c_str()));
        assert_that(eq(summary.at("cover_sha256"), queue.at("cover_sha256")) && eq(queue.at("cover_sha256"), js::Value::str(cover_id)));
        assert_that(summary.at("profile_closed").is_bool());
        std::vector<js::Value> records;
        if (anchors == 2) {
            js::Value ledger = read_json(util::join(job, "closure.json"));
            assert_that(eq(ledger.at("cover_sha256"), js::Value::str(cover_id)));
            records = ledger.at("records").arr;
        } else {
            std::vector<std::string> names_json;
            for (const std::string& n : util::list_dir(util::join(job, "chunks")))
                if (n.size() > 5 && n.compare(n.size() - 5, 5, ".json") == 0) names_json.push_back(n);
            long number = 0;
            for (const std::string& n : names_json) {
                char buf[32];
                std::snprintf(buf, sizeof buf, "%04ld.json", number);
                assert_that(n == buf);
                js::Value ledger = read_json(util::join(util::join(job, "chunks"), n));
                assert_that(eq(ledger.at("cover_sha256"), js::Value::str(cover_id)) && eq(ledger.at("first_offset"), (long long)records.size()) &&
                            eq(ledger.at("chunk"), (long long)number));
                for (const js::Value& r : ledger.at("records").arr) records.push_back(r);
                number++;
            }
        }
        js::Value rec_array = js::Value::array();
        rec_array.arr = records;
        assert_that(eq(summary.at("checkpoint_sha256"), js::Value::str(identity(rec_array))));
        {
            js::Value cases = js::Value::array();
            for (const js::Value& r : records) cases.push(r.at("case"));
            assert_that(eq(cases, cover.at("representatives")));
        }
        {
            js::Value hashes = js::Value::array(), want = js::Value::array();
            for (const js::Value& r : records) hashes.push(r.at("case_sha256"));
            for (const js::Value& idx : cover.at("representatives").arr) want.push(cover.at("case_sha256").at(int_of(idx)));
            assert_that(eq(hashes, want));
        }
        assert_that(eq(summary.at("empty_excluded"), 1) && cover.at("empty_excluded").is_bool() && cover.at("empty_excluded").b);
        // decisions: dict {case: decision}, insertion ordered, later rows overwrite
        std::vector<long long> order;
        std::map<long long, std::string> decisions;
        for (const js::Value& r : records) {
            long long c = int_of(r.at("case"));
            if (!decisions.count(c)) order.push_back(c);
            decisions[c] = r.at("decision").as_str();
        }
        static const std::set<std::string> allowed = {"analytic_K2", "analytic_star", "analytic_2K2", "scalar", "capacity_edgeflow", "residual"};
        for (const auto& kv : decisions) assert_that(allowed.count(kv.second) == 1);
        auto counter_of = [](const std::map<std::string, long long>& m) {
            js::Value o = js::Value::object();
            for (const auto& kv : m) o.set(kv.first, JI(kv.second));
            return o;
        };
        {
            std::map<std::string, long long> c;
            for (const auto& kv : decisions) c[kv.second]++;
            assert_that(eq(summary.at("representatives_by_result"), counter_of(c)));
        }
        {
            js::Value maps_cases = js::Value::array(), expected_cases = js::Value::array();
            for (const js::Value& r : cover.at("maps").arr) maps_cases.push(r.at("case"));
            long long ncases = int_of(cover.at("census").at("cases"));
            for (long long i = 1; i < ncases; i++) expected_cases.push(JI(i));
            assert_that(eq(maps_cases, expected_cases));
        }
        std::map<std::string, long long> accounted;
        for (const js::Value& r : cover.at("maps").arr) {
            auto it = decisions.find(int_of(r.at("representative")));
            if (it == decisions.end()) throw py::KeyError(r.at("representative").num);
            accounted[it->second]++;
        }
        assert_that(eq(summary.at("labeled_nonempty_by_result"), counter_of(accounted)));
        {
            js::Value queue_cases = js::Value::array(), residual_cases = js::Value::array();
            for (const js::Value& r : queue.at("cases").arr) queue_cases.push(r.at("case"));
            for (long long c : order) if (decisions[c] == "residual") residual_cases.push(JI(c));
            assert_that(eq(queue_cases, residual_cases));
        }
        {
            Q total(0);
            for (const js::Value& r : queue.at("cases").arr) total += fraction_of(r.at("labeled_assignments"));
            assert_that(total == Q((long)accounted["residual"]));
        }
        bool closed = summary.at("profile_closed").b;
        assert_that(closed == queue.at("cases").arr.empty());
        std::string expected = closed ? "COMPLETE_EXCLUSION_PASS" : "COMPLETE_COVER_PARTIAL_EXCLUSION";
        assert_that(eq(summary.at("status"), (prefix + expected).c_str()));
        return closed ? summary : js::Value::null();
    }
};

}  // namespace

Paths paths(const std::string& package_root) {
    Paths p;
    p.G = util::join(package_root, "verify/graph/work/active/g-a74ebb3957e4");
    p.D4 = util::join(p.G, "D4");
    p.PRIOR = util::join(package_root, "verify/graph/work/completed/2026-11-25-checkpoint8-verification");
    return p;
}

js::Value read_json(const std::string& path) { return js::parse_bytes(util::read_file(path)); }   // json.loads(path.read_bytes())

Profile profile(const js::Value& row) {
    const js::Value& degrees = row.at("degrees");
    if (!degrees.is_array()) throw py::TypeError("'" + d4::type_name(degrees) + "' object is not iterable");
    std::vector<const js::Value*> vs = {&row.at("E"), &row.at("W"), &row.at("T")};
    for (const js::Value& d : degrees.arr) vs.push_back(&d);
    bool ok = degrees.arr.size() == 22;
    for (const js::Value* v : vs)
        if (!v->is_int() || v->num[0] == '-') ok = false;           // type(value) is not int or value < 0
    if (!ok) throw py::ValueError("invalid graph statistics");
    Profile out;
    for (const js::Value* v : vs) {
        try {
            out.push_back(v->as_i64());
        } catch (const py::OverflowError&) {
            throw py::ValueError("degree statistics do not match graph");   // a value beyond 64 bits cannot match a graph
        }
    }
    __int128 sum = 0, wedges = 0;
    for (size_t i = 3; i < out.size(); i++) {
        sum += out[i];
        wedges += (__int128)out[i] * (out[i] - 1) / 2;
    }
    if (sum != (__int128)2 * out[0] || wedges != out[1]) throw py::ValueError("degree statistics do not match graph");
    return out;
}

js::Value coverage_result(const Paths& P) {
    Coverage cov;
    const std::string& HERE = P.D4;
    js::Value reconstruction = read_json(util::join(HERE, "reconstruction.json"));
    assert_that(eq(reconstruction.at("status"), "RECONSTRUCTED_PRICE_AND_EIGHT_SCOPED_EXCLUSIONS_PASS"));
    const js::Value& rows = reconstruction.at("cheaper_profiles");
    for (const js::Value& row : rows.arr) cov.keys.insert(cov.covered_key(row, nullptr));
    assert_that(cov.keys.size() == rows.arr.size() && rows.arr.size() == 23);

    for (const js::Value& row : rows.arr)
        if (!row.at("exclusion").is_null()) cov.add(row, "reconstruction.json");
    assert_that(cov.checked.size() == 8);
    {
        js::Value data = read_json(util::join(HERE, "freepart-verified.json"));
        assert_that(eq(data.at("triangle_table"), 9) && eq(data.at("zero_survivor_profiles"), 5));
        for (const js::Value& row : data.at("results").arr) {
            bool falsy = !truthy(row.at("surviving_free_parts"));
            if (falsy) {
                assert_that(eq(row.at("E"), 62) && truthy(row.at("empty_U").at("empty_U_excluded")) &&
                            eq(row.at("cover_counts").at("survivors"), 0));
                cov.add(row, "freepart-verified.json");
            }
        }
    }
    assert_that(cov.checked.size() == 13);
    {
        js::Value data = read_json(util::join(HERE, "w286-cover.json"));
        js::Value context = js::Value::array();
        context.push(JI(61)); context.push(JI(286)); context.push(JI(13));
        assert_that(eq(data.at("context"), context) && data.at("profiles").arr.size() == 4);
        for (const js::Value& row : data.at("profiles").arr)
            if (truthy(row.at("full_profile_excluded"))) {
                assert_that(eq(row.at("nonempty_cases"), 0) && truthy(row.at("empty_U_excluded")));
                cov.add(row, "w286-cover.json", &data.at("context"));
            }
    }
    for (const char* name : {"w286-two-anchor-v1", "w286-two-anchor-v2"}) {
        std::string extra = util::join(HERE, name);
        if (is_file(util::join(extra, "verified.json"))) {
            cov.terminal(extra);
            js::Value data = read_json(util::join(extra, "verified.json"));
            long count7 = 0;
            for (const js::Value& d : data.at("degrees").arr) if (eq(d, 7)) count7++;
            assert_that(eq(data.at("status"), "W286_TWO_ANCHOR_COMPLETE_EXCLUSION_PASS") && count7 == 2);
            assert_that(data.at("representatives").arr.size() == data.at("certificates").arr.size());
            cov.add(data, std::string(name) + "/verified.json", &data.at("context"));
        }
    }
    struct Anchor { int anchors; const char* name; };
    for (Anchor a : {Anchor{2, "w286-matching-review-v1"}, Anchor{3, "w286-3-anchor-batch-v1"}, Anchor{4, "w286-4-anchor-batch-v1"}}) {
        std::string job = util::join(HERE, a.name);
        if (is_file(util::join(job, "verified.json"))) {
            js::Value data = cov.closed_w286(job, a.anchors);
            if (!data.is_null()) cov.add(data, std::string(a.name) + "/verified.json", &data.at("context"));
        }
    }

    {
        std::string w287 = util::join(HERE, "w287-replay-v1");
        if (is_file(util::join(w287, "w287.json"))) {
            cov.terminal(w287);
            js::Value data = read_json(util::join(w287, "w287.json"));
            assert_that(eq(data.at("status"), "RECONSTRUCTED_EXACT_W287_THREE_PROFILE_EXCLUSION_PASS"));
            js::Value context = js::Value::array();
            context.push(JI(61)); context.push(JI(287)); context.push(JI(13));
            assert_that(eq(data.at("context"), context));
            std::set<long long> indices;
            for (const js::Value& row : data.at("profiles").arr) indices.insert(int_of(row.at("profile_index")));
            assert_that(indices == std::set<long long>({0, 1, 2}));
            for (const js::Value& row : data.at("profiles").arr) {
                std::string receipt = row.at("completion").as_str();
                long long pidx = int_of(row.at("profile_index"));
                if (!is_relative_to(receipt, w287)) {
                    // Package copy: the receipt records the absolute path of the original run.
                    // Rebase it onto this copy by its exact suffix below w287-replay-v1/.
                    std::vector<std::string> parts = parts_of(receipt);
                    long count = std::count(parts.begin(), parts.end(), std::string("w287-replay-v1"));
                    assert_that(count == 1 && std::find(parts.begin(), parts.end(), std::string("..")) == parts.end());
                    size_t at = (size_t)(std::find(parts.begin(), parts.end(), std::string("w287-replay-v1")) - parts.begin());
                    std::string rebased = w287;
                    for (size_t i = at + 1; i < parts.size(); i++) rebased = util::join(rebased, parts[i]);
                    receipt = rebased;
                    assert_that(parts.size() >= 2 && util::basename(util::parent(receipt)) == "profile" + std::to_string(pidx) && is_file(receipt));
                }
                assert_that(is_relative_to(receipt, w287));
                js::Value decision = read_json(receipt);
                if (pidx == 1) {
                    assert_that(eq(decision.at("status"), "EXACT_PROFILE1_ALL_RESIDUAL_GRAPHS_PASS"));
                    std::set<long long> cases;
                    for (const js::Value& rf : decision.at("refutations").arr) cases.insert(int_of(rf.at("case")));
                    assert_that(cases == std::set<long long>({1, 6, 8, 10, 39}));
                } else {
                    assert_that(eq(decision.at("status"), ("EXACT_T13_W287_PROFILE" + std::to_string(pidx) + "_EXCLUSION_PASS").c_str()));
                    assert_that(eq(decision.at("survivors"), 0) && eq(decision.at("degrees"), row.at("degrees")));
                }
                std::string rel = receipt.substr(HERE.size() + 1);        // receipt.relative_to(HERE)
                cov.add(row, rel, &data.at("context"));
            }
        }
    }

    {
        std::string t12 = util::join(HERE, "t12-verify-v2");
        if (is_file(util::join(t12, "verified.json"))) {
            cov.terminal(t12);
            js::Value data = read_json(util::join(t12, "verified.json"));
            assert_that(eq(data.at("status"), "EXACT_T12_COVER_AND_DUAL_CHECKS_PASS"));
            assert_that(eq(data.at("closed_profiles"), (long long)data.at("profiles").arr.size()) && eq(data.at("closed_profiles"), 3) &&
                        eq(data.at("negative_controls"), 8));
            for (const js::Value& row : data.at("profiles").arr) {
                const js::Value& counts = row.at("counts");
                for (const std::string& k : counts.keys) assert_that(k == "inherited C5 exclusion" || k == "integer_Farkas");
                cov.add(row, "t12-verify-v2/verified.json", &row.at("context"));
            }
        }
    }

    js::Value remaining = js::Value::array(), entries = js::Value::array();
    std::vector<const js::Value*> sorted;
    for (const js::Value& r : rows.arr) sorted.push_back(&r);
    std::stable_sort(sorted.begin(), sorted.end(), [](const js::Value* a, const js::Value* b) {
        return fraction_of(a->at("credit")) < fraction_of(b->at("credit"));
    });
    std::map<std::string, long long> remaining_by_context;
    std::vector<std::string> context_order;
    for (const js::Value* row : sorted) {
        js::Value entry = js::Value::object();
        for (const char* key : {"E", "W", "T", "degrees", "credit", "historical_route"}) entry.set(key, row->at(key));
        Key ck = cov.covered_key(*row, nullptr);
        auto it = cov.checked.find(ck);
        if (it != cov.checked.end()) {
            entry.set("checked_exclusion_receipt", js::Value::str(it->second));
        } else {
            remaining.push(entry);
            std::string ctxs = row->at("E").num + "," + row->at("W").num + "," + row->at("T").num;
            if (!remaining_by_context.count(ctxs)) context_order.push_back(ctxs);
            remaining_by_context[ctxs]++;
        }
        entries.push(entry);
    }
    js::Value by_context = js::Value::object();
    for (const std::string& k : context_order) by_context.set(k, JI(remaining_by_context[k]));
    js::Value result = js::Value::object();
    result.set("status", js::Value::str(remaining.arr.empty() ? "ALL_23_GRAPH_ROWS_CHECKED_COORDINATOR_ACCEPTANCE_REQUIRED" : "V36_TARGET_UNRESOLVED"));
    result.set("checked_profiles", JI((long long)cov.checked.size()));
    result.set("unresolved_profiles", JI((long long)remaining.arr.size()));
    result.set("remaining_by_context", by_context);
    result.set("remaining", remaining);
    result.set("census", entries);
    result.set("conditional_density", reconstruction.at("conditional_all_packings_assembly").at("ranked_density_upper_balls").at(0).at("density_ball"));
    result.set("historical_original_recovered", js::Value::boolean(false));
    return result;
}

Arb ball(const Q& value) { return Arb::from_fmpq(value); }

bool unique_ceiling(const Arb& x, std::string& integer_text) {
    Arb c;
    arb_ceil(c.v, x.v, py::ctx.prec);
    fmpz_t z;
    fmpz_init(z);
    int ok = arb_get_unique_fmpz(z, c.v);
    if (ok) {
        char* s = fmpz_get_str(nullptr, 10, z);
        integer_text = s;
        flint_free(s);
    }
    fmpz_clear(z);
    return ok != 0;
}

}  // namespace d4::steps45
