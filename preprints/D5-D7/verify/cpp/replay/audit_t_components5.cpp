// C++ port of verify/replay/audit_T_component_cover_polycap_v2_portable.py: independent strict
// preflight and final audit for the canonical D5 T components, and the T-only lemma.
//   audit_t_components5 DIRECTORY [--complete]
// Not ported: audit_refinement() for composite components (records with "proof_method"). No driver
// produces them; the C++ auditor rejects such a record instead of accepting it.
// The Python AST checks of the canonical heap's initial endpoints have no C++ counterpart: the
// endpoints are the literal Q(-1) and Q::from_double(umax_f) in d5.cpp.
#include <cmath>
#include <functional>
#include <limits>
#include <map>

#include "../common/cli.hpp"
#include "../common/pyfloat.hpp"
#include "canon5.hpp"

using js::Value;
using py::Q;
using py::require;
using canon5::Box;

static Q q(const Value& v) {
    require(v.is_int() || v.is_str());
    return cli::fraction(v);
}

static std::vector<Q> qs(const Value& v) {
    std::vector<Q> out;
    for (const auto& x : v.arr) out.push_back(q(x));
    return out;
}

static bool box_equal(const std::vector<Q>& a, const Box& b) {
    if (a.size() != 6) return false;
    for (int i = 0; i < 6; i++) if (a[i] != b[i]) return false;
    return true;
}

using Path = std::vector<std::pair<long, long>>;

static bool independent_cover(const Value& manifest, const std::vector<Box>& roots) {
    const Value& leaves = manifest.at("components");
    require(leaves.is_array() && !leaves.arr.empty());
    for (size_t i = 0; i < leaves.arr.size(); i++) require(leaves.arr[i].at("index").is_int() && leaves.arr[i].at("index").as_i64() == (long)i);
    for (const auto& row : leaves.arr) {
        const Value& s = row.at("shell_index");
        require(s.is_int() && s.as_i64() >= 0 && s.as_i64() < (long)roots.size());
    }
    const Value& mroots = manifest.at("roots");
    require(mroots.size() == roots.size());
    for (size_t j = 0; j < roots.size(); j++) require(box_equal(qs(mroots.arr[j]), roots[j]));
    for (size_t j = 0; j < roots.size(); j++) {
        const Box& root = roots[j];
        std::map<Path, const Value*> selected;
        long group = 0;
        for (const auto& row : leaves.arr) {
            if (row.at("shell_index").as_i64() != (long)j) continue;
            group++;
            require(box_equal(qs(row.at("root")), root));
            require(row.at("path").is_array());
            Path key;
            for (const auto& edge : row.at("path").arr) {
                require(edge.is_array() && edge.size() == 2 && edge.at(0L).is_int() && edge.at(0L).as_i64() >= 0 && edge.at(0L).as_i64() <= 2 &&
                        edge.at(1L).is_int() && (edge.at(1L).as_i64() == 0 || edge.at(1L).as_i64() == 1));
                key.push_back({edge.at(0L).as_i64(), edge.at(1L).as_i64()});
            }
            require(!selected.count(key), "duplicate leaf");
            selected[key] = &row;
        }
        require(group > 0, "missing shell");
        auto prefix_of = [](const Path& pre, const Path& p) { return p.size() >= pre.size() && std::equal(pre.begin(), pre.end(), p.begin()); };
        std::function<long(const Path&, Box)> visit = [&](const Path& prefix, Box box) -> long {
            auto it = selected.find(prefix);
            if (it != selected.end()) {
                require(box_equal(qs(it->second->at("box")), box), "shifted leaf");
                for (const auto& [key, _] : selected) require(key == prefix || !prefix_of(prefix, key), "overlapping leaf interiors");
                return 1;
            }
            std::vector<const Path*> descendants;
            for (const auto& [key, _] : selected) if (prefix_of(prefix, key)) descendants.push_back(&key);
            require(!descendants.empty(), "missing dyadic branch");
            Q widths[3] = {box[1] - box[0], box[3] - box[2], box[5] - box[4]};
            int axis = 0;  // widths.index(max(widths))
            Q best = widths[0];
            for (int k = 1; k < 3; k++) if (widths[k] > best) { best = widths[k]; axis = k; }
            for (const Path* d : descendants) require(d->size() > prefix.size() && (*d)[prefix.size()].first == axis);
            Q midpoint = (box[2 * axis] + box[2 * axis + 1]) / Q(2L);
            Box left = box, right = box;
            left[2 * axis + 1] = midpoint;
            right[2 * axis] = midpoint;
            require(left[2 * axis + 1] == right[2 * axis]);
            require(left[2 * axis] < left[2 * axis + 1] && right[2 * axis] < right[2 * axis + 1]);
            Path pl = prefix, pr = prefix;
            pl.push_back({axis, 0});
            pr.push_back({axis, 1});
            return visit(pl, left) + visit(pr, right);
        };
        require(visit(Path{}, root) == group);
    }
    return true;
}

static void audit_component(const Value& result, const Value& leaf, const Value& manifest, const std::string& partition_hash, const std::vector<Q>& shells) {
    require(js::equal(result.at("status"), Value::str("CANONICAL_T_COMPONENT_PASS")));
    for (const char* f : {"certificate_sha256", "verifier_sha256"}) require(js::equal(result.at(f), manifest.at(f)));
    require(result.at("partition_sha256").is_str() && result.at("partition_sha256").s == partition_hash);
    require(js::equal(result.at("component"), leaf));
    const Value& stage = result.at("condition_T");
    require(stage.at("passed").is_bool() && stage.at("passed").b && stage.at("shells").is_array() && stage.at("shells").size() == 1);
    const Value& row = stage.at("shells").at(0L);
    long j = leaf.at("shell_index").as_i64();
    require(row.at("shell_index").is_int() && row.at("shell_index").as_i64() == j);
    require(q(row.at("d_lo")) == (j == 0 ? Q(2L) : shells[j - 1]));
    require(q(row.at("d_hi")) == shells[j]);
    require(q(row.at("umax")) == Q(1L) - Q(2L) / shells[j].pow(2));
    require(row.at("boxes").is_int() && row.at("boxes").as_i64() > 0);
    require(stage.at("total_boxes").is_int() && stage.at("total_boxes").as_i64() == row.at("boxes").as_i64());
    const Value& ap = row.at("active_pocket_checks");
    require(ap.is_int() && ap.as_i64() >= 0 && ap.as_i64() <= row.at("boxes").as_i64());
    const Value& value = row.at("max_zero_region_ub");
    require(value.is_null() || (value.is_number() && std::isfinite(value.as_double()) && value.as_double() <= 0));
    const Value& elapsed = result.at("elapsed_seconds");
    require(elapsed.is_number() && std::isfinite(elapsed.as_double()) && elapsed.as_double() >= 0);
}

template <class F>
static bool rejected_by(F f) {
    try {
        f();
    } catch (const py::AssertionError&) { return true; } catch (const py::ValueError&) { return true; } catch (const py::KeyError&) {
        return true;
    } catch (const py::TypeError&) { return true; } catch (const py::IndexError&) {
        return true;  // Python raises IndexError only where KeyError/TypeError are caught too
    }
    return false;
}

static Value negative_controls(const Value& manifest, const std::vector<Box>& roots, const std::vector<std::pair<const Value*, Value>>& completed,
                               const std::string& partition_hash, const std::vector<Q>& shells, const Q& rho, const std::vector<long>& degs) {
    Value controls = Value::array();
    auto add = [&](const std::string& name) {
        Value c = Value::object();
        c.set("case", Value::str(name));
        c.set("rejected", Value::boolean(true));
        controls.push(c);
    };
    std::vector<std::pair<std::string, Value>> cases;
    { Value c = manifest; c.at("components").arr.pop_back(); cases.push_back({"missing leaf", c}); }
    { Value c = manifest; c.at("components").push(c.at("components").at(0L)); cases.push_back({"duplicate leaf", c}); }
    { Value c = manifest; Value& x = c.at("roots").at(0L).at(0L); x = Value::str((q(x) + Q::parse("1/10000000000")).str()); cases.push_back({"shifted root", c}); }
    { Value c = manifest; Value& x = c.at("components").at(0L).at("box").at(0L); x = Value::str((q(x) + Q::parse("1/10000000000")).str()); cases.push_back({"shifted leaf box", c}); }
    { Value c = manifest; c.at("components").at(0L).set("shell_index", Value::integer((long)shells.size())); cases.push_back({"wrong shell index", c}); }
    for (const auto& item : cases) {
        const Value& changed = item.second;
        require(rejected_by([&] { independent_cover(changed, roots); }), "accepted invalid cover: " + item.first);
        add(item.first);
    }
    if (!completed.empty()) {
        const Value& leaf = *completed[0].first;
        const Value& result = completed[0].second;
        Value changed = result;
        changed.set("status", Value::str("CANONICAL_T_COMPONENT_REJECTED"));
        bool r1 = false;
        try { audit_component(changed, leaf, manifest, partition_hash, shells); } catch (const py::AssertionError&) { r1 = true; }
        require(r1, "failed component accepted");
        add("failed component");
        changed = result;
        changed.at("condition_T").at("shells").at(0L).set("d_hi", Value::str("99/10"));
        bool r2 = false;
        try { audit_component(changed, leaf, manifest, partition_hash, shells); } catch (const py::AssertionError&) { r2 = true; }
        require(r2, "changed component radial domain accepted");
        add("changed component radial domain");
    }
    py::Arb R2 = d5::frac_to_arb(rho);
    for (size_t j = 0; j < shells.size(); j++) {
        const Value* leaf = nullptr;
        for (const auto& row : manifest.at("components").arr) {
            if (row.at("shell_index").as_i64() != (long)j) continue;
            bool contains = true;
            for (int k = 0; k < 3; k++) contains = contains && q(row.at("box").at(2 * k)) <= Q(0L) && Q(0L) <= q(row.at("box").at(2 * k + 1));
            if (contains) { leaf = &row; break; }
        }
        require(leaf != nullptr, "StopIteration");
        std::vector<py::Block> blocks;
        for (long degree : degs) {
            py::Block b;
            for (long k = 0; k <= degree; k++) b.push_back(py::Matrix(degree + 1 - k, std::vector<Q>(degree + 1 - k, Q(0L))));
            blocks.push_back(b);
        }
        blocks[j][0][0][0] = Q(1L);
        d5::Component comp = canon5::component_of(*leaf);
        d5::TOptions o;
        o.component = &comp;
        std::string rejection;
        bool got = false;
        try {
            py::Arb R = R2.sqrt();
            d5::verify_condition_T(R, R2, shells, degs, blocks, o);
        } catch (const py::ValueError& exc) {
            rejection = exc.what();
            got = true;
        }
        require(got, "positive T constant accepted");
        bool legacy = rejection.find("Condition (T_" + std::to_string(j) + ") FAILED") != std::string::npos;
        bool polynomial = rejection.rfind("Condition (T_polynomial) FAILED: Polynomial nonpositivity rejected shell0:", 0) == 0;
        require(legacy || polynomial);
        Value c = Value::object();
        c.set("case", Value::str("positive constant in T shell " + std::to_string(j)));
        c.set("rejected", Value::boolean(true));
        c.set("rejection_stage", Value::str(polynomial ? "global polynomial prerequisite" : "selected angular shell"));
        c.set("mutated_block_index", Value::integer((long)j));
        c.set("rejected_shell_index", Value::integer(polynomial ? 0 : (long)j));
        c.set("rejection_message", Value::str(rejection));
        controls.push(c);
    }
    return controls;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O (C++: built with NDEBUG)");
        std::string dir_arg;
        bool complete = false;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--complete") complete = true;
            else if (dir_arg.empty()) dir_arg = a;
            else throw cli::SystemExit("usage: audit_t_components5 DIRECTORY [--complete]", 2);
        }
        if (dir_arg.empty()) throw cli::SystemExit("usage: audit_t_components5 DIRECTORY [--complete]", 2);
        d5::init_module();
        double started = util::now();
        std::string directory = util::resolve(dir_arg);
        std::string manifest_path = util::join(directory, "partition.json");
        Value manifest = canon5::audit_json(manifest_path);
        std::string partition_hash = canon5::sha(manifest_path);
        require(js::equal(manifest.at("status"), Value::str("EXACT_PARTITION_COVER_PROVED_T_NOT_YET_CHECKED")));
        require(manifest.at("certificate_sha256").s == canon5::sha(manifest.at("certificate").s));
        require(manifest.at("verifier_sha256").s == canon5::sha(manifest.at("verifier").s));
        require(manifest.at("worker_driver_sha256").s == canon5::sha(manifest.at("worker_driver").s) &&
                manifest.at("worker_driver_sha256").s == canon5::sha(canon5::worker_driver_path()));
        Value data = canon5::audit_json(manifest.at("certificate").s);
        require(data.at("dimension").is_int() && data.at("dimension").as_i64() == 5);
        require(js::equal(data.at("certificate_type"), Value::str("d5_coupled_nested_bonferroni_v1")));
        Q rho = d5::parse_rat(data.at("R_sq"), "R_sq");
        require(Q(3L, 2L) < rho && rho < Q(2L));
        std::vector<Q> shells;
        for (const auto& x : data.at("shells").arr) shells.push_back(d5::parse_rat(x, "shell"));
        require(shells[0] > Q(2L));
        for (size_t i = 0; i + 1 < shells.size(); i++) require(shells[i] < shells[i + 1]);
        require(shells.back().pow(2) >= Q(12L) - Q(4L) / (rho - Q(1L)) && shells.back().pow(2) < Q(4L) * rho);
        require(q(data.at("d_end_basis")).pow(2) >= Q(4L) * rho);
        std::vector<long> degs;
        for (const auto& d : data.at("degs").arr) degs.push_back(d5::parse_pos_int(d, "degree", true));
        require(shells.size() == degs.size() && degs.size() == data.at("Bs").size());
        long maxdeg = 2;
        for (long d : degs) maxdeg = std::max(maxdeg, d);
        require(2 * maxdeg <= 65536);
        std::vector<py::Block> blocks;
        for (size_t j = 0; j < degs.size(); j++) {
            require((long)data.at("Bs").at((long)j).size() == degs[j] + 1);
            py::Block block;
            for (long k = 0; k <= degs[j]; k++)
                block.push_back(d5::parse_sym_matrix(data.at("Bs").at((long)j).at(k), degs[j] + 1 - k, "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]"));
            for (size_t k = 0; k < block.size(); k++) d5::exact_ldlt_psd(block[k], "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]");
            blocks.push_back(block);
        }
        require(js::equal(manifest.at("dimension"), Value::integer(5)) && q(manifest.at("R_sq")) == rho);
        require(qs(manifest.at("shells")) == shells);
        Value dv = Value::array();
        for (long d : degs) dv.push(Value::integer(d));
        require(js::equal(manifest.at("degs"), dv));
        // sys.float_info and np.finfo: binary64 with round to nearest and gradual underflow.
        require(std::numeric_limits<double>::radix == 2 && std::numeric_limits<double>::digits == 53 && std::numeric_limits<double>::max_exponent == 1024 &&
                std::numeric_limits<double>::min_exponent == -1021 && std::numeric_limits<double>::round_style == std::round_to_nearest);
        volatile double tiny = std::numeric_limits<double>::min();
        require(0 < tiny * 0.5 && tiny * 0.5 < tiny);
        d5::require_runtime_rounding();
        std::vector<Box> roots;
        for (const auto& shell : shells) roots.push_back(canon5::root_bounds(shell));
        independent_cover(manifest, roots);
        Value guard = canon5::canonical_guard();
        require(js::equal(guard, manifest.at("canonical_guard")));
        for (const auto& leaf : manifest.at("components").arr) {
            const Box& root = roots[leaf.at("shell_index").as_i64()];
            Path path;
            for (const auto& e : leaf.at("path").arr) path.push_back({e.at(0L).as_i64(), e.at(1L).as_i64()});
            Box restricted = d5::restrict_bounds(root, path);
            require(box_equal(qs(leaf.at("box")), restricted));
        }
        std::vector<std::pair<const Value*, Value>> completed;
        Value refinements = Value::array();
        for (const auto& leaf : manifest.at("components").arr) {
            char name[32];
            std::snprintf(name, sizeof name, "part-%05lld.json", leaf.at("index").as_i64());
            std::string path = util::join(util::join(directory, "components"), name);
            if (!util::exists(path)) {
                require(!complete, "missing canonical T component " + std::to_string(leaf.at("index").as_i64()));
                continue;
            }
            Value result = canon5::audit_json(path);
            audit_component(result, leaf, manifest, partition_hash, shells);
            require(!result.contains("proof_method"), "composite component records are not supported by the C++ auditor");
            completed.push_back({&leaf, result});
        }
        Value controls = negative_controls(manifest, roots, completed, partition_hash, shells, rho, degs);
        Value audit = Value::object();
        audit.set("status", Value::str(complete ? "COMPLETE_CANONICAL_T_PARTITION_AUDIT_PASS" : "PREFLIGHT_PARTITION_AUDIT_PASS_T_INCOMPLETE"));
        audit.set("scope", Value::str("T lemma only; no density or all-packings claim"));
        audit.set("partition_sha256", Value::str(partition_hash));
        audit.set("certificate_sha256", manifest.at("certificate_sha256"));
        audit.set("canonical_verifier_sha256", manifest.at("verifier_sha256"));
        audit.set("worker_driver_sha256", manifest.at("worker_driver_sha256"));
        std::string self = util::join(cli::package_root(), "verify/cpp/replay/audit_t_components5.cpp");
        audit.set("auditor_sha256", Value::str(canon5::sha(self)));
        for (const char* k : {"strict_json_inputs", "binary64_environment_pass", "degree_bound_pass", "all_B_blocks_exact_PSD",
                              "roots_recomputed_from_actual_shells", "exact_tree_coverage_independent",
                              "actual_restricted_Fraction_endpoints_match_every_leaf", "component_radial_and_angular_domains_checked"})
            audit.set(k, Value::boolean(true));
        audit.set("expected_component_count", Value::integer((long)manifest.at("components").size()));
        audit.set("completed_component_count", Value::integer((long)completed.size()));
        audit.set("composite_components", refinements);
        audit.set("negative_controls", controls);
        audit.set("elapsed_seconds", Value::real(util::now() - started));
        std::string audit_path = util::join(directory, complete ? "INDEPENDENT_AUDIT.json" : "PREFLIGHT_AUDIT.json");
        if (complete) {
            std::string aggregate_path = util::join(directory, "T_COMPLETE.json");
            Value aggregate = canon5::audit_json(aggregate_path);
            require(js::equal(aggregate.at("status"), Value::str("FULL_CANONICAL_T_PARTITION_PASS")) && aggregate.at("coverage_rechecked").is_bool() &&
                    aggregate.at("coverage_rechecked").b);
            for (const char* f : {"partition_sha256", "certificate_sha256", "verifier_sha256", "worker_driver_sha256"})
                require(js::equal(aggregate.at(f), std::string(f) == "partition_sha256" ? Value::str(partition_hash) : manifest.at(f)));
            Value rows = Value::array();
            long total = 0;
            for (size_t j = 0; j < shells.size(); j++) {
                long boxes = 0, active = 0;
                bool have = false;
                double upper = 0;
                for (const auto& [leaf, result] : completed) {
                    if (leaf->at("shell_index").as_i64() != (long)j) continue;
                    const Value& r = result.at("condition_T").at("shells").at(0L);
                    boxes += r.at("boxes").as_i64();
                    active += r.at("active_pocket_checks").as_i64();
                    if (!r.at("max_zero_region_ub").is_null()) {
                        double x = r.at("max_zero_region_ub").as_double();
                        if (!have || x > upper) upper = x;
                        have = true;
                    }
                }
                require(have, "max() arg is an empty sequence");
                Value row = Value::object();
                row.set("shell_index", Value::integer((long)j));
                row.set("d_lo", Value::str(j == 0 ? std::string("2") : shells[j - 1].str()));
                row.set("d_hi", Value::str(shells[j].str()));
                row.set("umax", Value::str((Q(1L) - Q(2L) / shells[j].pow(2)).str()));
                row.set("boxes", Value::integer(boxes));
                row.set("active_pocket_checks", Value::integer(active));
                row.set("max_zero_region_ub", Value::real(upper));
                rows.push(row);
                total += boxes;
            }
            Value stage = Value::object();
            stage.set("passed", Value::boolean(true));
            stage.set("total_boxes", Value::integer(total));
            stage.set("shells", rows);
            require(js::equal(aggregate.at("condition_T"), stage));
            require(aggregate.at("component_count").as_i64() == (long)completed.size());
            double seconds = 0;
            for (const auto& [leaf, result] : completed) seconds += result.at("elapsed_seconds").as_double();
            require(js::equal(aggregate.at("sum_component_seconds"), Value::real(seconds)));
            const Value& inputs = aggregate.at("component_inputs");
            require(inputs.size() == completed.size());
            for (size_t i = 0; i < completed.size(); i++) {
                char name[32];
                std::snprintf(name, sizeof name, "part-%05lld.json", completed[i].first->at("index").as_i64());
                std::string path = util::join(util::join(directory, "components"), name);
                require(inputs.arr[i].at("path").s == path && inputs.arr[i].at("sha256").s == canon5::sha(path));
            }
            audit.set("aggregate_sha256", Value::str(canon5::sha(aggregate_path)));
            canon5::dump_atomic(audit_path, audit);
            Value tin = Value::object();
            tin.set("dimension", Value::integer(5));
            tin.set("R_sq", Value::str(rho.str()));
            Value sh = Value::array();
            for (const auto& s : shells) sh.push(Value::str(s.str()));
            tin.set("shells", sh);
            tin.set("degs", dv);
            Value bv = Value::array();
            for (const auto& block : blocks) {
                Value b = Value::array();
                for (const auto& m : block) {
                    Value mm = Value::array();
                    for (const auto& r : m) { Value rr = Value::array(); for (const auto& x : r) rr.push(Value::str(x.str())); mm.push(rr); }
                    b.push(mm);
                }
                bv.push(b);
            }
            tin.set("Bs", bv);
            js::DumpOptions compact;
            compact.sort_keys = true;
            compact.compact = true;
            auto dep = [](const std::string& p, const std::string& h) { Value d = Value::object(); d.set("path", Value::str(p)); d.set("sha256", Value::str(h)); return d; };
            Value lemma = Value::object();
            lemma.set("status", Value::str("CANONICAL_T_ONLY_PASS"));
            lemma.set("scope", Value::str("partial proof; no density or all-packings claim"));
            lemma.set("certificate", manifest.at("certificate"));
            lemma.set("certificate_sha256", manifest.at("certificate_sha256"));
            lemma.set("canonical_verifier_sha256", manifest.at("verifier_sha256"));
            lemma.set("T_inputs", tin);
            lemma.set("T_input_sha256", Value::str(util::sha256_hex(js::dump(tin, compact))));
            Value checks = Value::object();
            checks.set("condition_T", stage);
            lemma.set("checks", checks);
            lemma.set("elapsed_s", aggregate.at("sum_component_seconds"));
            lemma.set("proof_method", Value::str("EXACT_DYADIC_COMPONENT_COVER"));
            lemma.set("elapsed_s_means", Value::str("sum of component wall times; components ran concurrently"));
            lemma.set("partition_dependency", dep(manifest_path, partition_hash));
            lemma.set("aggregate_dependency", dep(aggregate_path, canon5::sha(aggregate_path)));
            lemma.set("independent_audit_dependency", dep(audit_path, canon5::sha(audit_path)));
            lemma.set("worker_driver_dependency", dep(manifest.at("worker_driver").s, manifest.at("worker_driver_sha256").s));
            lemma.set("auditor_dependency", dep(self, canon5::sha(self)));
            canon5::dump_atomic(util::join(directory, "CANONICAL_T_LEMMA.json"), lemma);
        } else {
            canon5::dump_atomic(audit_path, audit);
        }
        js::DumpOptions o;
        o.indent = 2;
        std::cout << js::dump(audit, o) << std::endl;
        return 0;
    });
}
