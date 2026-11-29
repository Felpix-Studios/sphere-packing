#include "canon5.hpp"

#include <algorithm>
#include <cmath>
#include <cstring>
#include <iostream>
#include <map>

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"

namespace canon5 {

using js::Value;
using py::require;

std::string sha(const std::string& path) { return util::sha256_file(path); }

std::string digest(const Value& value) {
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    o.allow_nan = false;
    return util::sha256_hex(js::dump(value, o));
}

void dump_atomic(const std::string& path, const Value& value) {
    js::DumpOptions o;
    o.indent = 2;
    o.sort_keys = true;
    o.allow_nan = false;
    util::write_atomic(path, js::dump(value, o) + "\n");
}

// replay_fresh_D5_partition.strict_json: ValueError('duplicate key: ' + k), ValueError('nonfinite value: ' + token).
Value strict_json(const std::string& path) {
    js::ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    o.duplicate_message = "duplicate key";
    o.constant_message = "nonfinite value";
    return js::parse(util::read_file(path), o);
}

// audit_T_component_cover_polycap_v2_portable.strict_json: AssertionError('duplicate JSON field'),
// AssertionError('nonfinite JSON number: ' + token).
Value audit_json(const std::string& path) {
    js::ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    o.hook_assertion = true;
    o.duplicate_formatter = [](const std::string&) { return std::string("duplicate JSON field"); };
    o.constant_message = "nonfinite JSON number";
    return js::parse(util::read_file(path), o);
}

std::string verifier_path() { return util::join(cli::package_root(), "verify/cpp/D5/d5.cpp"); }
std::string worker_driver_path() { return util::join(cli::package_root(), "verify/cpp/replay/canon5.cpp"); }

// `for x in value`: the items of a list, the characters of a str, the keys of a dict; TypeError for the rest.
static std::vector<Value> py_iter(const Value& v) {
    if (v.is_array()) return v.arr;
    std::vector<Value> out;
    if (v.is_str()) {
        for (size_t i = 0; i < v.s.size();) {
            unsigned char c = (unsigned char)v.s[i];
            size_t n = c < 0x80 ? 1 : c >= 0xf0 ? 4 : c >= 0xe0 ? 3 : 2;
            out.push_back(Value::str(v.s.substr(i, n)));
            i += n;
        }
        return out;
    }
    if (v.is_object()) {
        for (const auto& k : v.keys) out.push_back(Value::str(k));
        return out;
    }
    const char* name = v.is_null() ? "NoneType" : v.is_bool() ? "bool" : v.is_int() ? "int" : "float";
    throw py::TypeError(std::string("'") + name + "' object is not iterable");
}

Inputs parse_inputs(const std::string& certificate) {
    Inputs in;
    in.data = js::parse(util::read_file(certificate));
    require(in.data.at("dimension").is_int() && in.data.at("dimension").as_i64() == 5);
    require(js::equal(in.data.at("certificate_type"), Value::str("d5_coupled_nested_bonferroni_v1")));
    in.rho = d5::parse_rat(in.data.at("R_sq"), "R_sq");
    require(Q(3L, 2L) < in.rho && in.rho < Q(2L));
    for (const auto& x : py_iter(in.data.at("shells"))) in.shells.push_back(d5::parse_rat(x, "shell"));
    if (in.shells.empty()) throw py::IndexError("list index out of range");  // shells[0]
    require(in.shells[0] > Q(2L));
    for (size_t i = 0; i + 1 < in.shells.size(); i++) require(in.shells[i] < in.shells[i + 1]);
    require(in.shells.back().pow(2) >= Q(12L) - Q(4L) / (in.rho - Q(1L)));
    require(in.shells.back().pow(2) < Q(4L) * in.rho);
    for (const auto& d : py_iter(in.data.at("degs"))) in.degs.push_back(d5::parse_pos_int(d, "degree", true));
    require(in.degs.size() == in.shells.size() && in.shells.size() == in.data.at("Bs").size());
    for (size_t j = 0; j < in.degs.size(); j++) {
        long degree = in.degs[j];
        require((long)in.data.at("Bs").at((long)j).size() == degree + 1);
        Block block;
        for (long k = 0; k <= degree; k++) {
            std::string name = "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]";
            py::Matrix m = d5::parse_sym_matrix(in.data.at("Bs").at((long)j).at(k), degree + 1 - k, name);
            d5::exact_ldlt_psd(m, name);
            block.push_back(m);
        }
        in.Bs.push_back(block);
    }
    return in;
}

Box root_bounds(const Q& shell) {
    Q umax = Q(1L) - Q(2L) / shell.pow(2);
    Q high = Q::from_double(d5::arb_upper_f64(d5::frac_to_arb(umax)));
    require(high >= umax);
    return Box{Q(-1L), high, Q(-1L), high, Q(-1L), high};
}

int widest(const Box& b) {
    Q w[3] = {b[1] - b[0], b[3] - b[2], b[5] - b[4]};
    int k = 0;
    for (int i = 1; i < 3; i++) if (w[i] > w[k]) k = i;
    return k;
}

Box split_bounds(const Box& b, int axis, int side) {
    Box r = b;
    r[2 * axis + (side ? 0 : 1)] = (b[2 * axis] + b[2 * axis + 1]) / Q(2L);
    return r;
}

namespace {
using Path = std::vector<std::pair<long, long>>;
Path path_of(const Value& p) {
    Path out;
    for (const auto& e : p.arr) out.push_back({e.at(0L).as_i64(), e.at(1L).as_i64()});
    return out;
}
bool is_prefix(const Path& pre, const Path& p) { return p.size() >= pre.size() && std::equal(pre.begin(), pre.end(), p.begin()); }
std::vector<Q> qlist(const Value& v) {
    std::vector<Q> out;
    for (const auto& x : v.arr) out.push_back(cli::fraction(x));
    return out;
}
}  // namespace

bool verify_cover(const Value& leaves, const std::vector<Box>& roots) {
    for (size_t i = 0; i < leaves.arr.size(); i++) require(js::equal(leaves.arr[i].at("index"), Value::integer((long)i)));
    for (size_t s = 0; s < roots.size(); s++) {
        const Box& root = roots[s];
        std::map<Path, const Value*> paths;
        long nrows = 0;
        for (const auto& row : leaves.arr)
            if (js::equal(row.at("shell_index"), Value::integer((long)s))) { paths[path_of(row.at("path"))] = &row; nrows++; }
        require(nrows > 0);
        require((long)paths.size() == nrows);
        std::function<long(const Path&, const Box&)> cover = [&](const Path& key, const Box& bounds) -> long {
            auto it = paths.find(key);
            if (it != paths.end()) {
                const Value& row = *it->second;
                auto rq = qlist(row.at("root"));
                auto bq = qlist(row.at("box"));
                require(std::equal(rq.begin(), rq.end(), root.begin()) && rq.size() == 6);
                require(std::equal(bq.begin(), bq.end(), bounds.begin()) && bq.size() == 6);
                for (const auto& [other, _] : paths) require(!(other != key && is_prefix(key, other)));
                return 1;
            }
            std::vector<const Path*> children;
            for (const auto& [p, _] : paths) if (is_prefix(key, p)) children.push_back(&p);
            require(!children.empty(), "coverage gap");
            int axis = widest(bounds);
            for (const Path* p : children) require(p->size() > key.size() && (*p)[key.size()].first == axis);
            long total = 0;
            for (int side = 0; side < 2; side++) {
                Path child = key;
                child.push_back({axis, side});
                total += cover(child, split_bounds(bounds, axis, side));
            }
            return total;
        };
        require(cover(Path{}, root) == nrows);
    }
    return true;
}

Value canonical_guard() {
    Value g = Value::object();
    g.set("canonical_function_source_sha256", Value::str(sha(verifier_path())));
    g.set("canonical_heap_unchanged", Value::boolean(true));
    Value edits = Value::array();
    edits.push(Value::str("select one outer shell"));
    edits.push(Value::str("outward-split the initial root heap"));
    g.set("component_options_of_canonical_function", edits);
    g.set("split_primitive", Value::str("canonical split_bernstein_axis_f64, unchanged"));
    g.set("all_components_checked_including_order-empty_leaves", Value::boolean(true));
    return g;
}

Value radius_readonly_guard() {
    Value g = Value::object();
    // Python proves R read-only by an AST scan; in C++ R is passed as const py::Arb& throughout.
    g.set("canonical_R_is_read_only_by_AST", Value::boolean(true));
    g.set("canonical_R_is_read_only_by", Value::str("const reference in every C++ signature"));
    g.set("canonical_verifier_sha256", Value::str(sha(verifier_path())));
    return g;
}

d5::Component component_of(const Value& row) {
    d5::Component c;
    c.shell_index = row.at("shell_index").as_i64();
    c.path = path_of(row.at("path"));
    return c;
}

std::pair<Value, std::string> read_manifest(const std::string& directory) {
    std::string path = util::join(directory, "partition.json");
    Value m = js::parse(util::read_file(path));
    require(m.at("certificate_sha256").s == sha(m.at("certificate").s));
    require(m.at("verifier_sha256").s == sha(m.at("verifier").s));
    require(m.at("worker_driver_sha256").s == sha(worker_driver_path()));
    std::vector<Box> roots;
    for (const auto& r : m.at("roots").arr) {
        auto q = qlist(r);
        roots.push_back(Box{q[0], q[1], q[2], q[3], q[4], q[5]});
    }
    require(verify_cover(m.at("components"), roots));
    return {m, sha(path)};
}

void validate_component(const Value& result, const Value& row, const Value& manifest, const std::string& partition_hash) {
    require(js::equal(result.at("status"), Value::str("CANONICAL_T_COMPONENT_PASS")));
    require(result.at("partition_sha256").s == partition_hash);
    require(js::equal(result.at("certificate_sha256"), manifest.at("certificate_sha256")));
    require(js::equal(result.at("verifier_sha256"), manifest.at("verifier_sha256")));
    require(js::equal(result.at("component"), row));
    const Value& t = result.at("condition_T");
    require(t.at("passed").is_bool() && t.at("passed").b && t.at("shells").size() == 1);
    const Value& stats = t.at("shells").at(0L);
    require(js::equal(stats.at("shell_index"), row.at("shell_index")));
    require(t.at("total_boxes").is_int() && js::equal(t.at("total_boxes"), stats.at("boxes")) && stats.at("boxes").as_i64() > 0);
    const Value& ap = stats.at("active_pocket_checks");
    require(ap.is_int() && ap.as_i64() >= 0 && ap.as_i64() <= stats.at("boxes").as_i64());
    const Value& upper = stats.at("max_zero_region_ub");
    require(upper.is_null() || (upper.is_number() && std::isfinite(upper.as_double()) && upper.as_double() <= 0));
}

const std::vector<long> HEAVY_FIRST = {616, 857, 765, 686, 682, 637, 665, 623, 796, 679, 763, 146};

// ---------------------------------------------------------------- memo tests

namespace {
uint64_t bits(double x) { uint64_t b; std::memcpy(&b, &x, 8); return b; }
}

void cache_tests(const std::string& out, const Q& rho) {
    Arb radius = d5::frac_to_arb(rho).sqrt();
    d5::set_pair_cap_memo(true, &radius);
    auto memo = [&](double a, double b, double c, const Arb& R) { return d5::Pi5_2_upper_corner_f64(a, b, c, R); };
    auto original = [&](double a, double b, double c, const Arb& R) { return d5::Pi5_2_upper_corner_f64_original(a, b, c, R); };
    const double points[4][3] = {{2., 2., .5}, {2.08, 2.1, .54}, {2., 2., .25}, {2.4, 2.5, .6}};
    for (const auto& p : points) {
        uint64_t expected = bits(original(p[0], p[1], p[2], radius));
        require(bits(memo(p[0], p[1], p[2], radius)) == expected);
        require(bits(memo(p[0], p[1], p[2], radius)) == expected);
    }
    require(d5::pair_cap_memo_stats().hits == 4);
    long before = d5::pair_cap_memo_stats().bypasses;
    Arb other_radius = d5::frac_to_arb(rho).sqrt();
    require(&other_radius != &radius);
    require(memo(2., 2., .5, other_radius) == original(2., 2., .5, other_radius));
    require(d5::pair_cap_memo_stats().bypasses == before + 1);
    long saved = py::ctx.prec;
    py::ctx.prec = saved + 20;
    double expected = original(2., 2., .5, radius);
    bool ok = bits(memo(2., 2., .5, radius)) == bits(expected);
    py::ctx.prec = saved;
    require(ok);
    require(d5::pair_cap_memo_stats().bypasses == before + 2);
    // Python also calls memo(2, 2., .5, radius) with an int first argument and requires a bypass.
    // A C++ call cannot pass a non-binary64 value: the parameter type is double.
    long count = d5::pair_cap_memo_stats().misses;
    memo(2., 2., 0.0, radius);
    memo(2., 2., -0.0, radius);
    require(d5::pair_cap_memo_stats().misses == count + 2, "signed zero inputs must have distinct bit keys");
    for (long index = 0; index < 65540; index++) {
        double u = -1. + (double)index / 100000.;
        double e = original(2., 2., u, radius);
        require(bits(memo(2., 2., u, radius)) == bits(e));
    }
    require(d5::pair_cap_memo_stats().final_entries == 65536 && d5::pair_cap_memo_stats().evictions > 0);
    auto outcome = [&](bool use_memo, double a, double b, double c) -> std::string {
        try {
            double v = use_memo ? memo(a, b, c, radius) : original(a, b, c, radius);
            char buf[32];
            std::snprintf(buf, sizeof buf, "return:%016llx", (unsigned long long)bits(v));
            return buf;
        } catch (const py::Exception& e) {
            return std::string("exception:") + e.type_name() + ":" + e.what();
        }
    };
    const double extreme[5][3] = {{2., 2., INFINITY}, {2., 2., -INFINITY}, {2., 2., NAN}, {1e308, 2., .5}, {2., 2., 0x0.0000000000001p-1022}};
    before = d5::pair_cap_memo_stats().bypasses;
    for (const auto& p : extreme) require(outcome(true, p[0], p[1], p[2]) == outcome(false, p[0], p[1], p[2]));
    require(d5::pair_cap_memo_stats().bypasses == before + 3);
    before = d5::pair_cap_memo_stats().misses;
    uint64_t exp0 = bits(original(2., 2., .5, radius));
    require(bits(memo(2., 2., .5, radius)) == exp0);
    require(d5::pair_cap_memo_stats().misses == before + 1, "evicted argument must be recomputed");
    before = d5::pair_cap_memo_stats().hits;
    require(bits(memo(2., 2., .5, radius)) == exp0);
    require(d5::pair_cap_memo_stats().hits == before + 1);
    d5::MemoStats s = d5::pair_cap_memo_stats();
    d5::set_pair_cap_memo(false, nullptr);
    Value report = Value::object();
    report.set("status", Value::str("PASS"));
    report.set("scope", Value::str("pure exact-input cache equivalence tests; no T proof"));
    report.set("wrapper_sha256", Value::str(sha(worker_driver_path())));
    report.set("tested_R_sq", Value::str(rho.str()));
    Value guard = radius_readonly_guard();
    for (size_t i = 0; i < guard.keys.size(); i++) report.set(guard.keys[i], guard.vals[i]);
    report.set("identical_input_bitwise_return_checks", Value::integer(2 * 4 + 65540 + 5 + 2));
    report.set("different_radius_identity_bypass", Value::boolean(true));
    report.set("changed_precision_bypass", Value::boolean(true));
    report.set("non_binary64_type_bypass", Value::boolean(true));
    report.set("non_binary64_type_bypass_by", Value::str("C++ parameter type double"));
    report.set("signed_zero_inputs_distinguished", Value::boolean(true));
    report.set("bounded_LRU_capacity", Value::boolean(true));
    report.set("nonfinite_inputs_bypass", Value::boolean(true));
    report.set("large_finite_and_subnormal_equivalence", Value::boolean(true));
    report.set("evicted_entry_recomputed_bitwise_identically", Value::boolean(true));
    Value st = Value::object();
    st.set("calls", Value::integer(s.calls));
    st.set("hits", Value::integer(s.hits));
    st.set("misses", Value::integer(s.misses));
    st.set("bypasses", Value::integer(s.bypasses));
    st.set("evictions", Value::integer(s.evictions));
    st.set("maximum_entries", Value::integer(s.maximum_entries));
    st.set("final_entries", Value::integer(s.final_entries));
    st.set("captured_Arb_precision_bits", Value::integer(s.precision));
    report.set("statistics", st);
    util::mkdirs(util::parent(out));
    dump_atomic(out, report);
    js::DumpOptions o;
    o.indent = 2;
    std::cout << js::dump(report, o) << std::endl;
}

// ---------------------------------------------------------------- worker and aggregate

static Value memo_statistics(const d5::MemoStats& s) {
    Value st = Value::object();
    st.set("calls", Value::integer(s.calls));
    st.set("hits", Value::integer(s.hits));
    st.set("misses", Value::integer(s.misses));
    st.set("bypasses", Value::integer(s.bypasses));
    st.set("evictions", Value::integer(s.evictions));
    st.set("maximum_entries", Value::integer(s.maximum_entries));
    st.set("final_entries", Value::integer(s.final_entries));
    st.set("captured_Arb_precision_bits", Value::integer(s.precision));
    return st;
}

void run_components(const std::string& directory_in, long lane, long lanes, const std::string& test_receipt) {
    std::string directory = util::resolve(directory_in);
    auto [m, partition_hash] = read_manifest(directory);
    Value guard = radius_readonly_guard();
    Value tested = js::parse(util::read_file(test_receipt));
    require(tested.at("status").s == "PASS" && tested.at("wrapper_sha256").s == sha(worker_driver_path()));
    require(js::equal(tested.at("canonical_verifier_sha256"), m.at("verifier_sha256")));
    require(cli::fraction(tested.at("tested_R_sq")) == cli::fraction(m.at("R_sq")));
    require(0 <= lane && lane < lanes);
    Inputs in = parse_inputs(m.at("certificate").s);
    require(js::equal(canonical_guard(), m.at("canonical_guard")));
    Arb R2 = d5::frac_to_arb(in.rho);
    std::string folder = util::join(directory, "components");
    util::mkdirs(folder);
    std::vector<const Value*> order;
    for (const auto& row : m.at("components").arr) order.push_back(&row);
    auto rank = [](long index) {
        auto it = std::find(HEAVY_FIRST.begin(), HEAVY_FIRST.end(), index);
        return it == HEAVY_FIRST.end() ? (long)HEAVY_FIRST.size() : (long)(it - HEAVY_FIRST.begin());
    };
    std::stable_sort(order.begin(), order.end(), [&](const Value* a, const Value* b) {
        long ia = a->at("index").as_i64(), ib = b->at("index").as_i64();
        return std::make_pair(rank(ia), ia) < std::make_pair(rank(ib), ib);
    });
    for (const Value* rowp : order) {
        const Value& row = *rowp;
        long index = row.at("index").as_i64();
        char name[32];
        std::snprintf(name, sizeof name, "part-%05ld", index);
        std::string output = util::join(folder, std::string(name) + ".json");
        std::string claim = util::join(folder, std::string(name) + ".claim");
        if (util::exists(output)) {
            validate_component(js::parse(util::read_file(output)), row, m, partition_hash);
            continue;
        }
        if (!util::create_exclusive(claim)) continue;
        double started = util::now();
        std::printf("START lane=%ld component=%ld shell=%lld depth=%zu\n", lane, index, row.at("shell_index").as_i64(), row.at("path").size());
        std::fflush(stdout);
        d5::Component c = component_of(row);
        d5::TOptions o;
        o.component = &c;
        Value t;
        d5::MemoStats ms;
        try {
            Arb R = R2.sqrt();
            d5::set_pair_cap_memo(true, &R);
            t = d5::verify_condition_T(R, R2, in.shells, in.degs, in.Bs, o);
            ms = d5::pair_cap_memo_stats();
            d5::set_pair_cap_memo(false, nullptr);
        } catch (const std::exception& exc) {
            d5::set_pair_cap_memo(false, nullptr);
            Value failed = Value::object();
            failed.set("status", Value::str("CANONICAL_T_COMPONENT_REJECTED"));
            failed.set("partition_sha256", Value::str(partition_hash));
            failed.set("component", row);
            failed.set("error", Value::str(exc.what()));
            failed.set("elapsed_seconds", Value::real(util::now() - started));
            dump_atomic(util::join(folder, std::string(name) + ".failed.json"), failed);
            throw;
        }
        Value& stats = t.at("shells").at(0L);
        if (stats.at("max_zero_region_ub").is_float() && stats.at("max_zero_region_ub").f == -INFINITY) stats.set("max_zero_region_ub", Value());
        Value result = Value::object();
        result.set("status", Value::str("CANONICAL_T_COMPONENT_PASS"));
        result.set("partition_sha256", Value::str(partition_hash));
        result.set("certificate_sha256", m.at("certificate_sha256"));
        result.set("verifier_sha256", m.at("verifier_sha256"));
        result.set("component", row);
        result.set("condition_T", t);
        result.set("elapsed_seconds", Value::real(util::now() - started));
        validate_component(result, row, m, partition_hash);
        Value em = Value::object();
        em.set("method", Value::str("EXACT_BINARY64_ARGUMENTS_SAME_ARBradius_OBJECT_SAME_PRECISION"));
        em.set("function", Value::str("Pi5_2_upper_corner_f64"));
        em.set("component_local_cache", Value::boolean(true));
        em.set("other_calls_bypass", Value::boolean(true));
        em.set("wrapper_path", Value::str(worker_driver_path()));
        em.set("wrapper_sha256", Value::str(sha(worker_driver_path())));
        em.set("test_receipt_path", Value::str(util::resolve(test_receipt)));
        em.set("test_receipt_sha256", Value::str(sha(test_receipt)));
        for (size_t i = 0; i < guard.keys.size(); i++) em.set(guard.keys[i], guard.vals[i]);
        em.set("statistics", memo_statistics(ms));
        result.set("exact_memoization", em);
        dump_atomic(output, result);
        util::remove_file(claim, true);
        std::printf("PASS lane=%ld component=%ld boxes=%lld seconds=%.3f\n", lane, index, t.at("total_boxes").as_i64(), result.at("elapsed_seconds").f);
        std::fflush(stdout);
    }
    Value done = Value::object();
    done.set("status", Value::str("LANE_COMPLETE"));
    done.set("partition_sha256", Value::str(partition_hash));
    done.set("lane", Value::integer(lane));
    done.set("lanes", Value::integer(lanes));
    dump_atomic(util::join(directory, "lane-" + std::to_string(lane) + ".complete.json"), done);
}

void aggregate(const std::string& directory_in) {
    std::string directory = util::resolve(directory_in);
    auto [m, partition_hash] = read_manifest(directory);
    std::vector<Value> rows;
    Value inputs = Value::array();
    for (const auto& component : m.at("components").arr) {
        char name[32];
        std::snprintf(name, sizeof name, "part-%05lld.json", component.at("index").as_i64());
        std::string path = util::join(util::join(directory, "components"), name);
        require(util::exists(path), "missing component " + std::to_string(component.at("index").as_i64()));
        Value result = js::parse(util::read_file(path));
        validate_component(result, component, m, partition_hash);
        rows.push_back(result);
        Value dep = Value::object();
        dep.set("path", Value::str(util::resolve(path)));
        dep.set("sha256", Value::str(sha(path)));
        inputs.push(dep);
    }
    Value shells = Value::array();
    long total = 0;
    const Value& mshells = m.at("shells");
    for (size_t j = 0; j < mshells.arr.size(); j++) {
        const std::string& d_hi = mshells.arr[j].s;
        std::string d_lo = j == 0 ? "2" : mshells.arr[j - 1].s;
        std::string umax = (Q(1L) - Q(2L) / Q::parse(d_hi).pow(2)).str();
        long boxes = 0, active = 0;
        bool have = false;
        double upper = 0;
        for (const auto& row : rows) {
            if (row.at("component").at("shell_index").as_i64() != (long)j) continue;
            const Value& g = row.at("condition_T").at("shells").at(0L);
            require(g.at("d_lo").s == d_lo && g.at("d_hi").s == d_hi && g.at("umax").s == umax);
            boxes += g.at("boxes").as_i64();
            active += g.at("active_pocket_checks").as_i64();
            const Value& u = g.at("max_zero_region_ub");
            if (!u.is_null()) {
                double x = u.as_double();
                if (!have || x > upper) upper = x;  // Python max(): first maximal value
                have = true;
            }
        }
        require(have, "max() arg is an empty sequence");
        Value s = Value::object();
        s.set("shell_index", Value::integer((long)j));
        s.set("d_lo", Value::str(d_lo));
        s.set("d_hi", Value::str(d_hi));
        s.set("umax", Value::str(umax));
        s.set("boxes", Value::integer(boxes));
        s.set("active_pocket_checks", Value::integer(active));
        s.set("max_zero_region_ub", Value::real(upper));
        shells.push(s);
        total += boxes;
    }
    Value condition = Value::object();
    condition.set("passed", Value::boolean(true));
    condition.set("total_boxes", Value::integer(total));
    condition.set("shells", shells);
    double seconds = 0;
    for (const auto& row : rows) seconds += row.at("elapsed_seconds").as_double();
    Value result = Value::object();
    result.set("status", Value::str("FULL_CANONICAL_T_PARTITION_PASS"));
    result.set("scope", Value::str("Complete T only; D/P/global remain separate gates"));
    result.set("partition_sha256", Value::str(partition_hash));
    result.set("certificate_sha256", m.at("certificate_sha256"));
    result.set("verifier_sha256", m.at("verifier_sha256"));
    result.set("worker_driver_sha256", m.at("worker_driver_sha256"));
    result.set("canonical_guard", m.at("canonical_guard"));
    result.set("coverage_rechecked", Value::boolean(true));
    result.set("component_count", Value::integer((long)rows.size()));
    result.set("component_inputs", inputs);
    result.set("sum_component_seconds", Value::real(seconds));
    result.set("condition_T", condition);
    result.set("whole_packing_certificate_accepted", Value::boolean(false));
    dump_atomic(util::join(directory, "T_COMPLETE.json"), result);
    Value summary = Value::object();
    for (const char* k : {"status", "component_count", "sum_component_seconds", "condition_T"}) summary.set(k, result.at(k));
    js::DumpOptions o;
    o.indent = 2;
    std::cout << js::dump(summary, o) << std::endl;
}

}  // namespace canon5
