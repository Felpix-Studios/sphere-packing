// Ports of the small producer modules that the prefix-22 assembly of check_d4_slack.py runs:
//   joint-5669/passage.py (incidence_23, Joint), slabs-5653/fixed_passage.py (sealed_assemble, context_at_cut),
//   changed-5612/changed_witness.py (checked), correlate.py (total), verify_cc27.py (read_uniform),
//   changed-5612/restricted_000.py (CUT, SHARES).
#include <algorithm>
#include <array>

#include "assemble.hpp"
#include "d4common.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "slack.hpp"
#include "typed.hpp"
#include "util.hpp"

namespace d4s {

namespace os = d4::os;

const Q CUT(2449489742783177L, 1000000000000000L);
const std::vector<Q> SHARES = {Q(1), Q(21, 23), Q(22, 23)};

namespace {
const Q LIMIT(1, 1000);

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
bool eq_str(const js::Value& v, const char* s) { return js::equal(v, js::Value::str(s)); }
bool eq_int(const js::Value& v, long long n) { return js::equal(v, js::Value::integer(n)); }

long comb(long n, long k) {
    if (k < 0 || k > n) return 0;
    long r = 1;
    for (long i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

// Path(rel).resolve() with the working directory set to the source root (the stages chdir there)
std::string resolve_in_root(const std::string& rel) {
    if (!rel.empty() && rel[0] == '/') return util::resolve(rel);
    return util::resolve(pjoin(paths().root, rel));
}

Q qmax(const std::vector<Q>& v) {
    Q m = v.at(0);
    for (const Q& x : v)
        if (x > m) m = x;
    return m;
}
}  // namespace

// ---------------------------------------------------------------- changed_witness.checked
js::Value checked(const std::string& name, const std::string& filename) {
    std::string path = pjoin(paths().residual, name);
    js::Value job = read_relocated(util::join(path, "job.json"));
    require_v(eq_str(job.at("status"), "PASS") && job.at("child_returncode").is_int() && eq_int(job.at("child_returncode"), 0) && job.at("reason").is_null() &&
                  !truthy(job.at("signal_errors")) && !truthy(job.at("unresolved_pids")),
              "missing clean terminal receipt for " + name);
    return read_relocated(util::join(path, filename));
}

// ---------------------------------------------------------------- correlate.total
Q total(const js::Value& rows) {
    static const std::array<std::array<long, 3>, 4> KEYS = {{{0, 0, 0}, {0, 0, 1}, {0, 1, 1}, {1, 1, 1}}};
    if (!rows.is_array()) throw py::TypeError("rows is not iterable");
    std::vector<std::array<long, 3>> seen;
    Q value(0);
    for (const js::Value& row : rows.arr) {
        const js::Value& k = row.at("key");
        if (!k.is_array()) throw py::TypeError("key is not iterable");
        std::array<long, 3> key{-1, -1, -1};
        bool shape = k.arr.size() == 3;
        if (shape)
            for (size_t i = 0; i < 3; i++) {
                if (!k.arr[i].is_int()) throw py::TypeError("typed key entries must be integers");   // stricter than Python's == on floats and bools
                key[i] = k.arr[i].as_i64();
            }
        bool known = shape && std::find(KEYS.begin(), KEYS.end(), key) != KEYS.end();
        bool fresh = std::find(seen.begin(), seen.end(), key) == seen.end();
        bool ok = known && fresh && eq_str(row.at("status"), "PASS");
        if (ok) ok = eq_int(row.at("multiplicity"), d4::typed::triple_count({22, 3}, (int)key[0], (int)key[1], (int)key[2]));
        require_v(ok, "bad correlation type or incidence count");
        seen.push_back(key);
        Q amount = fr_of(row.at("joint_gain"));
        require_v(amount > Q(0), "nonpositive correlated gain");
        value += amount * fr_of(row.at("multiplicity"));
    }
    return value;
}

// ---------------------------------------------------------------- verify_cc27.read_uniform
Q read_uniform(const std::string& path_in, const Inputs& inputs) {
    const Paths& P = paths();
    std::string path = util::resolve(path_in);
    require_v(relative_to_ok(path, P.residual) && util::basename(path) == "result.json", "invalid guarded CC27 receipt path");
    js::Value receipt = read_relocated(path);
    js::Value job = read_relocated(util::join(util::parent(path), "job.json"));
    const js::Value& proof = receipt.at("pair");
    Q floor = fr_of(proof.at("floor"));
    js::Value domain = js::Value::array();
    domain.push(js::Value::str(Q(2).str()));
    domain.push(js::Value::str(PANELS.back().second.str()));
    js::Value domains = js::Value::array();
    domains.push(domain);
    domains.push(domain);
    const js::Value& command = job.at("command");
    bool ok = js::equal(receipt.at("status"), proof.at("status")) && js::equal(proof.at("status"), job.at("status")) && eq_str(job.at("status"), "PASS") &&
              eq_int(job.at("child_returncode"), 0) && js::equal(job.at("unresolved_pids"), js::Value::array()) && proof.at("panels").is_null() &&
              js::equal(proof.at("domains"), domains) && command.size() >= 6;
    if (ok) {
        if (!command.is_array()) throw py::TypeError("command is not a list");
        bool no_panels = true;
        for (const js::Value& c : command.arr)
            if (eq_str(c, "--panels")) no_panels = false;
        ok = no_panels;
    }
    if (ok) {
        if (!command.arr[5].is_str()) throw py::TypeError("expected str, bytes or os.PathLike object");
        ok = resolve_in_root(command.arr[5].s) == util::resolve(pjoin(P.residual, "verify_cc27.py"));
    }
    if (ok) {
        auto index_of = [&](const char* flag) -> size_t {
            for (size_t i = 0; i < command.arr.size(); i++)
                if (eq_str(command.arr[i], flag)) return i;
            throw py::ValueError(std::string("'") + flag + "' is not in list");
        };
        size_t fi = index_of("--floor");
        if (fi + 1 >= command.arr.size()) throw py::IndexError("list index out of range");
        ok = fr_of(command.arr[fi + 1]) == floor;
        if (ok) {
            size_t oi = index_of("--out");
            if (oi + 1 >= command.arr.size()) throw py::IndexError("list index out of range");
            if (!command.arr[oi + 1].is_str()) throw py::TypeError("expected str, bytes or os.PathLike object");
            ok = resolve_in_root(command.arr[oi + 1].s) == path;
        }
    }
    ok = ok && inputs.saved < floor && floor < Q::parse("0.001");
    require_v(ok, "unverified or wrong-scope CC27 premise");
    const js::Value& stats = proof.at("coverage");
    Q slack = saved_pair_floor(stats, false);
    Q boxes_expected = Q(2) * (d4::fraction_of_int(stats.at("closed")) + d4::fraction_of_int(stats.at("dropped"))) - Q(1);
    require_v(fr_of(proof.at("optional_closure_slack")) == slack && proof.at("boxes").is_int() && d4::fraction_of_int(proof.at("boxes")) == boxes_expected,
              "invalid uniform receipt coverage");
    Assembly expected = assemble(inputs, &floor, nullptr, Q(0), true);
    require_v(js::equal(encoded_assembly(expected), receipt.at("assembly")), "sealed CC27 reassembly changed");
    return floor;
}

// ---------------------------------------------------------------- passage.incidence_23
js::Value incidence_23() {
    // parts = [sizes for sizes in combinations_with_replacement(range(24), 5) if sum(sizes) == 23]
    long parts = 0, neg_pairs = -1, neg_triples = -1;
    std::array<long, 5> s{};
    for (s[0] = 0; s[0] < 24; s[0]++)
        for (s[1] = s[0]; s[1] < 24; s[1]++)
            for (s[2] = s[1]; s[2] < 24; s[2]++)
                for (s[3] = s[2]; s[3] < 24; s[3]++)
                    for (s[4] = s[3]; s[4] < 24; s[4]++) {
                        if (s[0] + s[1] + s[2] + s[3] + s[4] != 23) continue;
                        parts++;
                        long pairs = 0, triples = 0;
                        for (int i = 0; i < 5; i++)
                            for (int j = i + 1; j < 5; j++) {
                                pairs += s[(size_t)i] * s[(size_t)j];
                                for (int k = j + 1; k < 5; k++) triples += s[(size_t)i] * s[(size_t)j] * s[(size_t)k];
                            }
                        neg_pairs = std::max(neg_pairs, pairs);
                        neg_triples = std::max(neg_triples, triples);
                    }
    js::Value report = js::Value::object();
    auto I = [](long long x) { return js::Value::integer(x); };
    report.set("partitions", I(parts));
    report.set("negative_pairs_at_most", I(neg_pairs));
    report.set("negative_triples_at_most", I(neg_triples));
    report.set("qualified_000_at_least", I(comb(23, 3) - neg_triples));
    report.set("qualified_001_at_least", I(2 * (comb(23, 2) - neg_pairs)));
    js::Value all_pairs = js::Value::array();
    for (long x : {comb(23, 2), 23L * 2, 1L}) all_pairs.push(I(x));
    report.set("all_pairs", all_pairs);
    js::Value all_triples = js::Value::array();
    for (long x : {comb(23, 3), comb(23, 2) * 2, 23L}) all_triples.push(I(x));
    report.set("all_triples", all_triples);
    require_v(neg_pairs == 211 && neg_triples == 965 && comb(23, 3) - neg_triples == 806 && 2 * (comb(23, 2) - neg_pairs) == 84, "wrong 23-near incidence");
    require_v(comb(23, 2) + 46 + 1 == 300 && comb(23, 3) + comb(23, 2) * 2 + 23 == 2300, "wrong prefix population");
    return report;
}

// ---------------------------------------------------------------- fixed_passage.py
Assembly sealed_assemble(const Inputs& inputs, const Q& uniform, const Q& prefix_gain, bool verify) {
    // fixed_passage.sealed_assemble(cut=CUT): the existing assembly with `cut = sealed_cut` in place of the bisection
    // (the Python rewrites the source text of assemble_residuals.assemble; the C++ takes the cutoff as a parameter).
    return assemble(inputs, &uniform, nullptr, prefix_gain, verify, &CUT);
}

Sealed context_at_cut(const js::Value& old) {
    const Paths& P = paths();
    js::Value baseline = checked("review-1");
    js::Value incumbent = checked("changed-5612/replay-1");
    bool ok = js::equal(old.at("status"), baseline.at("status")) && js::equal(baseline.at("status"), incumbent.at("status")) && eq_str(incumbent.at("status"), "PASS");
    if (ok) {
        const js::Value& shares = old.at("shares");
        if (!shares.is_array()) throw py::TypeError("shares is not iterable");
        std::vector<Q> got;
        for (const js::Value& x : shares.arr) got.push_back(fr_of(x));
        ok = got == SHARES && js::equal(old.at("proved"), baseline.at("checks"));
    }
    require_v(ok, "unverified or changed starting proof");
    auto ctx = residual_context();
    Sealed out;
    out.inputs = ctx.first;
    out.uniform = read_uniform(pjoin(P.residual, "cc27-uniform-3e7/result.json"), out.inputs);
    out.base_credit = total(old.at("proved"));
    out.base = sealed_assemble(out.inputs, out.uniform, out.base_credit, true);
    out.incumbent = incumbent;
    require_v(js::equal(encoded_assembly(out.base), old.at("assembly")) && out.base.L == fr_of(baseline.at("L")) &&
                  out.base.cut == fr_of(incumbent.at("global").at("cut")) && fr_of(incumbent.at("global").at("cut")) == CUT,
              "base fixed-cut full assembly failed to reproduce");
    require_v(out.base.counts_27.size() == 26 && out.base.counts_27[22] == out.base.L, "wrong starting M27 maximum");
    out.stop = out.base.counts_27[23];
    Q cap23;
    for (const auto& c : out.base.caps)
        if (c.first == 23)
            for (const auto& kv : c.second)
                if (kv.first == "larger >= 2.41") cap23 = kv.second;
    bool competitor = out.stop == cap23;
    for (size_t index = 0; index < out.base.counts_27.size(); index++)
        if (index != 22 && index != 23) competitor = competitor && out.base.counts_27[index] < out.stop;
    require_v(competitor, "a=23 is not the predicted unchanged competitor");
    return out;
}

// ---------------------------------------------------------------- passage.Joint
Joint::Joint() {
    old = checked("selection-1");
    before = checked("slabs-5653/replay-1");
    js::Value coordinator = checked("slabs-5653/coord-replay");
    const js::Value& flag = before.at("global").at("at_a23_limit");
    require_v(eq_str(before.at("status"), "PASS") && js::equal(coordinator, before) && flag.is_bool() && flag.b, "missing matched 5653 incumbent");
    Sealed s = context_at_cut(old);
    inputs = s.inputs;
    uniform = s.uniform;
    retained = s.base_credit + fr_of(before.at("global").at("prefix_credit"));
    base = before.at("global").at("assembly");
    base_level = fr_of(base.at("L"));
    Assembly again = sealed_assemble(inputs, uniform, retained, true);
    require_v(js::equal(encoded_assembly(again), base), "full incumbent assembly failed to reproduce");
}

Evaluation Joint::evaluate(const Q& credit22, const Q& credit23, bool verify) const {
    require_v(Q(0) <= credit22 && credit22 <= LIMIT && Q(0) <= credit23 && credit23 <= LIMIT, "invalid count credits");
    Inputs inp = inputs;
    inp.prefix[23] = inp.prefix[23] - credit23;
    Assembly bound = sealed_assemble(inp, uniform, retained + credit22, verify);
    const js::Value& base_prefix = base.at("prefix_25");
    const js::Value& base_counts = base.at("counts_27");
    if (!base_prefix.is_array() || bound.prefix_25.size() != base_prefix.arr.size()) throw py::ValueError("zip() arguments have different lengths");
    bool ok = bound.cut == CUT;
    for (size_t count = 0; count < bound.prefix_25.size(); count++) {
        Q credit(0);
        if (count == 22) credit = credit22;
        if (count == 23) credit = credit23;
        ok = ok && bound.prefix_25[count] == fr_of(base_prefix.arr[count]) - credit;
    }
    require_v(ok, "a prefix was not credited exactly once");
    if (!base_counts.is_array() || bound.counts_27.size() != base_counts.arr.size()) throw py::ValueError("zip() arguments have different lengths");
    bool third = true;
    for (size_t count = 0; count < bound.counts_27.size(); count++)
        if (count != 22 && count != 23) third = third && bound.counts_27[count] == fr_of(base_counts.arr[count]);
    require_v(third, "a third count changed");
    bool unrelated = true;
    const js::Value& base_branches = base.at("branches");
    for (size_t i = 0; i < base_branches.keys.size(); i++) {
        const std::string& group = base_branches.keys[i];
        if (group == "M=25" || group == "M=26" || group == "M=27") continue;
        const Group* found = nullptr;
        for (const Group& g : bound.branches)
            if (g.name == group) found = &g;
        if (!found) throw py::KeyError(group);
        js::Value row = js::Value::object();
        for (const Row& r : found->rows) row.set(r.name, js::Value::str(r.value.str()));
        unrelated = unrelated && js::equal(row, base_branches.vals[i]);
    }
    require_v(unrelated, "an unrelated branch changed");
    Q cap = bound.L;
    std::vector<Q> all_values;
    for (const Group& g : bound.branches)
        for (const Row& r : g.rows) all_values.push_back(r.value);
    require_v(cap == qmax(all_values), "missing global competitor");
    Arb before_d = density(base_level), after_d = density(cap);
    Arb gain = before_d - after_d;
    Evaluation out;
    out.assembly = bound;
    out.credit22 = credit22;
    out.credit23 = credit23;
    out.density_interval = decimal_bracket(after_d, 24);
    out.gain_interval = decimal_bracket(gain, 24);
    out.strict_15dp = decimal_bracket(after_d, 15)[1];
    out.beats_safeguard = gain > os::arb_from_fr(GATE);
    std::vector<Q> m26;
    for (const Group& g : bound.branches)
        if (g.name == "M=26")
            for (const Row& r : g.rows) m26.push_back(r.value);
    out.M26 = qmax(m26);
    out.M27_a22 = bound.counts_27[22];
    out.M27_a23 = bound.counts_27[23];
    return out;
}

js::Value evaluation_json(const Evaluation& e) {
    js::Value out = js::Value::object();
    out.set("assembly", encoded_assembly(e.assembly));
    out.set("credit22", js::Value::str(e.credit22.str()));
    out.set("credit23", js::Value::str(e.credit23.str()));
    js::Value di = js::Value::array(), gi = js::Value::array();
    for (const std::string& s : e.density_interval) di.push(js::Value::str(s));
    for (const std::string& s : e.gain_interval) gi.push(js::Value::str(s));
    out.set("density_interval", di);
    out.set("gain_interval", gi);
    out.set("strict_15dp", js::Value::str(e.strict_15dp));
    out.set("beats_safeguard", js::Value::boolean(e.beats_safeguard));
    out.set("M26", js::Value::str(e.M26.str()));
    out.set("M27_a22", js::Value::str(e.M27_a22.str()));
    out.set("M27_a23", js::Value::str(e.M27_a23.str()));
    return out;
}

}  // namespace d4s
