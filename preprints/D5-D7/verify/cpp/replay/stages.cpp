// Library half of the C++ port of verify/replay/verify_stages_transfer.py: T-lemma validation,
// partition evidence, exact T-input identity and its negative controls. See stages.hpp.
#include <unistd.h>

#include <cmath>
#include <functional>
#include <map>

#include "../D5/d5.hpp"
#include "../common/cli.hpp"
#include "../common/pyfloat.hpp"
#include "canon5.hpp"
#include "stages.hpp"

using js::Value;
using py::Q;
using py::require;

namespace stages {

static const char* T_FIELDS[] = {"dimension", "R_sq", "shells", "degs", "Bs"};

std::string sha(const std::string& p) { return util::sha256_file(p); }

Value strict_json(const std::string& path, long dim) {
    js::ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    // D6 loads with strict_json.py's messages (the key and the token are named), D5 with verify_stages_transfer's own.
    if (dim == 6) {
        o.duplicate_message = "duplicate JSON field";
        o.constant_message = "nonstandard JSON number";
    } else {
        o.duplicate_formatter = [](const std::string&) { return std::string("duplicate JSON field"); };
        o.constant_formatter = [](const std::string&) { return std::string("nonfinite JSON number"); };
    }
    // D6: load_json(read_bytes()); D5: json.loads(read_text())
    return dim == 6 ? js::parse_bytes(util::read_file(path), o) : js::parse(util::read_file(path), o);
}

// exact_tree(): ints and strings become Fractions; anything else is rejected.
static void exact_tree_into(const Value& v, std::vector<Q>& flat, std::vector<long>& shape) {
    if (v.is_array()) {
        shape.push_back(-(long)v.arr.size() - 1);
        for (const auto& x : v.arr) exact_tree_into(x, flat, shape);
        return;
    }
    if (v.is_int() || v.is_str()) { flat.push_back(cli::fraction(v)); shape.push_back(0); return; }
    throw py::ValueError("T inputs must use exact integer/rational values");
}
static bool exact_tree_equal(const Value& a, const Value& b) {
    std::vector<Q> fa, fb;
    std::vector<long> sa, sb;
    exact_tree_into(a, fa, sa);
    exact_tree_into(b, fb, sb);
    return sa == sb && fa == fb;
}

void same_T(const Value& a, const Value& b) {
    for (const char* f : T_FIELDS) require(exact_tree_equal(a.at(f), b.at(f)), std::string("T input changed: ") + f);
}

Value normalized_T(const Value& data) {
    std::function<Value(const Value&)> strings = [&](const Value& v) -> Value {
        if (v.is_array()) { Value out = Value::array(); for (const auto& x : v.arr) out.push(strings(x)); return out; }
        require(v.is_int() || v.is_str());
        return Value::str(cli::fraction(v).str());
    };
    require(data.at("dimension").is_int());
    for (const auto& x : data.at("degs").arr) require(x.is_int() && x.as_i64() >= 0);
    Value out = Value::object();
    out.set("dimension", data.at("dimension"));
    out.set("R_sq", Value::str(cli::fraction(data.at("R_sq")).str()));
    Value sh = Value::array();
    for (const auto& x : data.at("shells").arr) sh.push(Value::str(cli::fraction(x).str()));
    out.set("shells", sh);
    out.set("degs", data.at("degs"));
    out.set("Bs", strings(data.at("Bs")));
    return out;
}

void validate_T_stage(const Value& t, const Value& data) {
    require(t.at("passed").is_bool() && t.at("passed").b);
    std::vector<Q> shells;
    for (const auto& x : data.at("shells").arr) shells.push_back(cli::fraction(x));
    require(t.at("shells").size() == shells.size());
    require(t.at("total_boxes").is_int() && t.at("total_boxes").as_i64() > 0);
    long sum = 0;
    for (const auto& row : t.at("shells").arr) sum += row.at("boxes").as_i64();
    require(t.at("total_boxes").as_i64() == sum);
    for (size_t j = 0; j < shells.size(); j++) {
        const Value& row = t.at("shells").at((long)j);
        require(row.at("shell_index").is_int() && row.at("shell_index").as_i64() == (long)j);
        require(row.at("boxes").is_int() && row.at("boxes").as_i64() > 0);
        require(row.at("active_pocket_checks").is_int() && row.at("active_pocket_checks").as_i64() >= 0);
        require(cli::fraction(row.at("d_lo")) == (j == 0 ? Q(2L) : shells[j - 1]));
        require(cli::fraction(row.at("d_hi")) == shells[j] && cli::fraction(row.at("umax")) == Q(1L) - Q(2L) / shells[j].pow(2));
        const Value& value = row.at("max_zero_region_ub");
        require(value.is_number() && std::isfinite(value.as_double()) && value.as_double() <= 0);
    }
}

static void validate_exact_memoization(const Value& result, const Value& manifest, long dim) {
    if (!result.contains("exact_memoization")) return;
    const Value& m = result.at("exact_memoization");
    require(m.at("method").s == "EXACT_BINARY64_ARGUMENTS_SAME_ARBradius_OBJECT_SAME_PRECISION");
    require(m.at("function").s == "Pi5_2_upper_corner_f64" || m.at("function").s == "Pi6_2_upper_corner_f64");
    long expected_dimension = m.at("function").s == "Pi5_2_upper_corner_f64" ? 5 : 6;
    require(expected_dimension == dim);
    require(m.at("component_local_cache").b && m.at("other_calls_bypass").b);
    require(m.at("canonical_R_is_read_only_by_AST").is_bool() && m.at("canonical_R_is_read_only_by_AST").b);
    require(js::equal(m.at("canonical_verifier_sha256"), manifest.at("verifier_sha256")));
    require(sha(m.at("wrapper_path").s) == m.at("wrapper_sha256").s);
    std::string tp = m.at("test_receipt_path").s;
    require(sha(tp) == m.at("test_receipt_sha256").s);
    Value test = strict_json(tp, dim);
    require(test.at("status").s == "PASS" && js::equal(test.at("wrapper_sha256"), m.at("wrapper_sha256")));
    require(js::equal(test.at("canonical_verifier_sha256"), manifest.at("verifier_sha256")));
    for (const char* flag : {"canonical_R_is_read_only_by_AST", "different_radius_identity_bypass", "changed_precision_bypass",
                             "non_binary64_type_bypass", "signed_zero_inputs_distinguished", "bounded_LRU_capacity"})
        require(test.at(flag).is_bool() && test.at(flag).b);
    require(test.at("identical_input_bitwise_return_checks").as_i64() >= 4108);
    const Value& s = m.at("statistics");
    for (const char* key : {"calls", "hits", "misses", "bypasses", "evictions", "maximum_entries", "final_entries", "captured_Arb_precision_bits"})
        require(s.at(key).is_int() && s.at(key).as_i64() >= 0);
    require(s.at("calls").as_i64() == s.at("hits").as_i64() + s.at("misses").as_i64() + s.at("bypasses").as_i64());
    long capacity = s.at("maximum_entries").as_i64();
    require((capacity == 4096 || capacity == 65536) && s.at("final_entries").as_i64() <= capacity && s.at("captured_Arb_precision_bits").as_i64() >= 200);
    const Value& ts = test.at("statistics");
    require(ts.at("maximum_entries").is_int() && ts.at("maximum_entries").as_i64() == capacity);
    require(ts.at("final_entries").is_int() && ts.at("final_entries").as_i64() == capacity);
    require(ts.at("evictions").is_int() && ts.at("evictions").as_i64() > 0);
    require(test.at("identical_input_bitwise_return_checks").as_i64() >= capacity + 12);
    if (test.contains("tested_R_sq")) require(cli::fraction(test.at("tested_R_sq")) == cli::fraction(manifest.at("R_sq")));
}

static Value validate_partition_dependencies(const Value& lemma, const Value& source, long dim, const RootFn& root_upper) {
    std::map<std::string, std::string> paths;
    for (const char* name : {"partition", "aggregate", "independent_audit", "worker_driver", "auditor"}) {
        const Value& dep = lemma.at(std::string(name) + "_dependency");
        require(sha(dep.at("path").s) == dep.at("sha256").s, std::string(name) + " evidence changed");
        paths[name] = dep.at("path").s;
    }
    Value manifest = strict_json(paths["partition"], dim);
    Value aggregate = strict_json(paths["aggregate"], dim);
    Value audit = strict_json(paths["independent_audit"], dim);
    std::string ph = sha(paths["partition"]);
    require(js::equal(manifest.at("certificate_sha256"), lemma.at("certificate_sha256")));
    require(js::equal(manifest.at("verifier_sha256"), lemma.at("canonical_verifier_sha256")));
    require(manifest.at("worker_driver_sha256").s == sha(paths["worker_driver"]));
    require(audit.at("status").s == "COMPLETE_CANONICAL_T_PARTITION_AUDIT_PASS");
    require(audit.at("partition_sha256").s == aggregate.at("partition_sha256").s && aggregate.at("partition_sha256").s == ph);
    require(js::equal(audit.at("certificate_sha256"), aggregate.at("certificate_sha256")) && js::equal(aggregate.at("certificate_sha256"), lemma.at("certificate_sha256")));
    require(js::equal(audit.at("canonical_verifier_sha256"), aggregate.at("verifier_sha256")) &&
            js::equal(aggregate.at("verifier_sha256"), lemma.at("canonical_verifier_sha256")));
    require(audit.at("worker_driver_sha256").s == aggregate.at("worker_driver_sha256").s && aggregate.at("worker_driver_sha256").s == sha(paths["worker_driver"]));
    require(audit.at("auditor_sha256").s == sha(paths["auditor"]) && audit.at("aggregate_sha256").s == sha(paths["aggregate"]));
    const Value& leaves = manifest.at("components");
    long n = (long)leaves.size();
    std::vector<Q> shells;
    for (const auto& x : source.at("shells").arr) shells.push_back(cli::fraction(x));
    require(n > 0);
    for (long i = 0; i < n; i++) require(leaves.at(i).at("index").is_int() && leaves.at(i).at("index").as_i64() == i);
    require(audit.at("expected_component_count").as_i64() == n && audit.at("completed_component_count").as_i64() == n &&
            aggregate.at("component_count").as_i64() == n);
    require(aggregate.at("status").s == "FULL_CANONICAL_T_PARTITION_PASS" && aggregate.at("coverage_rechecked").is_bool() && aggregate.at("coverage_rechecked").b);
    require(js::equal(aggregate.at("condition_T"), lemma.at("checks").at("condition_T")));
    require((long)aggregate.at("component_inputs").size() == n);
    for (const auto& row : leaves.arr) require(row.at("shell_index").is_int() && row.at("shell_index").as_i64() >= 0 && row.at("shell_index").as_i64() < (long)shells.size());
    using Path = std::vector<std::pair<long, long>>;
    for (size_t j = 0; j < shells.size(); j++) {
        Q umax = Q(1L) - Q(2L) / shells[j].pow(2);
        Q hi = root_upper(umax);
        require(hi >= umax);
        canon5::Box root = {Q(-1L), hi, Q(-1L), hi, Q(-1L), hi};
        const Value& mroot = manifest.at("roots").at((long)j);
        require(mroot.size() == 6);
        for (int k = 0; k < 6; k++) require(cli::fraction(mroot.at(k)) == root[k]);
        std::map<Path, const Value*> paths_set;
        for (const auto& row : leaves.arr) {
            if (row.at("shell_index").as_i64() != (long)j) continue;
            for (int k = 0; k < 6; k++) require(cli::fraction(row.at("root").at(k)) == root[k]);
            Path path;
            canon5::Box bounds = root;
            for (const auto& e : row.at("path").arr) {
                require(e.at(0L).is_int() && e.at(1L).is_int() && (e.at(1L).as_i64() == 0 || e.at(1L).as_i64() == 1));
                long axis = e.at(0L).as_i64(), side = e.at(1L).as_i64();
                require(axis == canon5::widest(bounds));
                bounds = canon5::split_bounds(bounds, (int)axis, (int)side);
                path.push_back({axis, side});
            }
            for (int k = 0; k < 6; k++) require(cli::fraction(row.at("box").at(k)) == bounds[k]);
            require(!paths_set.count(path));
            paths_set[path] = &row;
        }
        auto prefix_of = [](const Path& pre, const Path& p) { return p.size() >= pre.size() && std::equal(pre.begin(), pre.end(), p.begin()); };
        std::function<long(const Path&, const canon5::Box&)> cover = [&](const Path& prefix, const canon5::Box& bounds) -> long {
            if (paths_set.count(prefix)) {
                for (const auto& [k, _] : paths_set) require(!(k != prefix && prefix_of(prefix, k)));
                return 1;
            }
            bool any = false;
            for (const auto& [k, _] : paths_set) any = any || prefix_of(prefix, k);
            require(any, "partition coverage gap");
            int axis = canon5::widest(bounds);
            long total = 0;
            for (int side = 0; side < 2; side++) {
                Path child = prefix;
                child.push_back({axis, side});
                total += cover(child, canon5::split_bounds(bounds, axis, side));
            }
            return total;
        };
        long count = 0;
        for (const auto& row : leaves.arr) if (row.at("shell_index").as_i64() == (long)j) count++;
        require(cover(Path{}, root) == count);
    }
    std::vector<std::vector<const Value*>> totals(shells.size());
    std::vector<Value> parts;
    parts.reserve(leaves.size());
    for (long i = 0; i < n; i++) {
        const Value& row = leaves.at(i);
        const Value& dep = aggregate.at("component_inputs").at(i);
        require(sha(dep.at("path").s) == dep.at("sha256").s);
        parts.push_back(strict_json(dep.at("path").s, dim));
        const Value& part = parts.back();
        require(part.at("status").s == "CANONICAL_T_COMPONENT_PASS");
        require(part.at("partition_sha256").s == ph && js::equal(part.at("component"), row));
        require(js::equal(part.at("certificate_sha256"), lemma.at("certificate_sha256")));
        require(js::equal(part.at("verifier_sha256"), lemma.at("canonical_verifier_sha256")));
        validate_exact_memoization(part, manifest, dim);
        require(!part.contains("proof_method"), "composite component records are not supported by the C++ consumer");
        const Value& t = part.at("condition_T");
        require(t.at("passed").b && t.at("shells").size() == 1);
        const Value& item = t.at("shells").at(0L);
        long j = row.at("shell_index").as_i64();
        require(item.at("shell_index").is_int() && item.at("shell_index").as_i64() == j);
        require(cli::fraction(item.at("d_lo")) == (j == 0 ? Q(2L) : shells[j - 1]));
        require(cli::fraction(item.at("d_hi")) == shells[j] && cli::fraction(item.at("umax")) == Q(1L) - Q(2L) / shells[j].pow(2));
        require(item.at("boxes").is_int() && item.at("boxes").as_i64() > 0 && t.at("total_boxes").as_i64() == item.at("boxes").as_i64());
        require(item.at("active_pocket_checks").is_int() && item.at("active_pocket_checks").as_i64() >= 0 &&
                item.at("active_pocket_checks").as_i64() <= item.at("boxes").as_i64());
        const Value& ub = item.at("max_zero_region_ub");
        require(ub.is_null() || (ub.is_number() && std::isfinite(ub.as_double()) && ub.as_double() <= 0));
        totals[j].push_back(&item);
    }
    for (size_t j = 0; j < totals.size(); j++) {
        const Value& final_row = lemma.at("checks").at("condition_T").at("shells").at((long)j);
        long boxes = 0, active = 0;
        bool have = false;
        double upper = 0;
        for (const Value* r : totals[j]) {
            boxes += r->at("boxes").as_i64();
            active += r->at("active_pocket_checks").as_i64();
            if (!r->at("max_zero_region_ub").is_null()) {
                double x = r->at("max_zero_region_ub").as_double();
                if (!have || x > upper) upper = x;
                have = true;
            }
        }
        require(have, "max() arg is an empty sequence");
        require(final_row.at("boxes").as_i64() == boxes && final_row.at("active_pocket_checks").as_i64() == active);
        require(js::equal(final_row.at("max_zero_region_ub"), Value::real(upper)));
    }
    Value out = Value::object();
    out.set("component_count", Value::integer(n));
    out.set("exact_closed_cover_rechecked", Value::boolean(true));
    out.set("all_saved_component_hashes_and_domains_rechecked", Value::boolean(true));
    return out;
}

std::pair<Value, Value> validate_T_lemma(const std::string& source_path, const std::string& lemma_path, const Value& candidate,
                                         const std::string& verifier_path, long dim, const RootFn& root_upper) {
    Value source = strict_json(source_path, dim);
    Value lemma = strict_json(lemma_path, dim);
    require(lemma.at("status").s == "CANONICAL_T_ONLY_PASS");
    require(lemma.at("certificate_sha256").s == sha(source_path));
    require(lemma.at("canonical_verifier_sha256").s == sha(verifier_path));
    Value inputs = normalized_T(source);
    require(js::equal(inputs, lemma.at("T_inputs")));
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    require(util::sha256_hex(js::dump(inputs, o)) == lemma.at("T_input_sha256").s);
    same_T(source, candidate);
    validate_T_stage(lemma.at("checks").at("condition_T"), source);
    const Value* method = lemma.get("proof_method");
    require(!method || method->is_null() || method->s == "EXACT_DYADIC_COMPONENT_COVER", "unknown T proof method");
    bool has_dependency = false;
    for (const char* name : {"partition", "aggregate", "independent_audit", "worker_driver", "auditor"})
        has_dependency = has_dependency || lemma.contains(std::string(name) + "_dependency");
    if (source.at("dimension").as_i64() == 5 || has_dependency)
        require(method && method->is_str() && method->s == "EXACT_DYADIC_COMPONENT_COVER", "partition proof discriminator missing");
    if (method && method->is_str() && method->s == "EXACT_DYADIC_COMPONENT_COVER") validate_partition_dependencies(lemma, source, dim, root_upper);
    return {source, lemma};
}

long identity_controls(const Value& source, const Value& candidate) {
    std::vector<Value> cases;
    { Value c = candidate; c.set("R_sq", Value::str((cli::fraction(c.at("R_sq")) + Q::parse("1/100000000")).str())); cases.push_back(c); }
    { Value c = candidate; c.at("shells").at(0L) = Value::str((cli::fraction(c.at("shells").at(0L)) + Q::parse("1/100000000")).str()); cases.push_back(c); }
    { Value c = candidate; c.at("degs").at(0L) = Value::integer(c.at("degs").at(0L).as_i64() + 1); cases.push_back(c); }
    { Value c = candidate; Value& x = c.at("Bs").at(0L).at(0L).at(0L).at(0L); x = Value::str((cli::fraction(x) + Q::parse("1/100000000000000000000")).str()); cases.push_back(c); }
    { Value c = candidate; c.set("dimension", Value::real(c.at("dimension").as_double())); cases.push_back(c); }
    for (const auto& changed : cases) {
        bool rejected = false;
        try { same_T(source, changed); } catch (const py::AssertionError&) { rejected = true; } catch (const py::ValueError&) { rejected = true; }
        require(rejected, "Changed T input was accepted");
    }
    return (long)cases.size();
}

}  // namespace stages
