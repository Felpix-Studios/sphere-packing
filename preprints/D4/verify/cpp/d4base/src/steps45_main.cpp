// check_d4_target.py (step 4) and current_d4.py (step 5): main functions.
#include <flint/arb.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <iostream>
#include <map>
#include <set>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "steps45.hpp"
#include "util.hpp"

namespace d4::steps45 {

namespace {

void require_value(bool cond, const std::string& message) {
    if (!cond) throw py::ValueError(message);
}
void assert_that(bool cond) { py::require(cond, "assertion failed"); }

Q fraction_of(const js::Value& v) {
    if (v.is_str()) return Q::parse(v.s);
    if (v.is_int()) return d4::fraction_of_int(v);
    throw py::TypeError("argument should be a string or a Rational instance");
}

using BranchKey = std::pair<std::string, std::string>;
using Losses = std::vector<std::pair<BranchKey, Q>>;      // dict order of accepted['branches']

bool truthy_string(const js::Value* v) { return v && ((v->is_str() && !v->s.empty()) || (v->is_int() && v->num != "0") || (v->is_array() && !v->arr.empty()) || (v->is_bool() && v->b)); }

Q qmax(const std::vector<Q>& v) {
    Q m = v[0];
    for (const Q& x : v) if (x > m) m = x;
    return m;
}

std::map<Profile, Q> price_map(const js::Value& rows) {
    std::map<Profile, Q> m;
    for (const js::Value& row : rows.arr) m[profile(row)] = fraction_of(row.at("credit"));
    return m;
}

// check_d4_target.gate(rows, status)
std::vector<Profile> gate(const js::Value& rows, const js::Value& status, const Paths& P) {
    std::map<Profile, Q> key = price_map(rows);
    std::map<Profile, Q> current = price_map(status.at("census"));
    size_t n_rows = rows.arr.size(), n_census = status.at("census").arr.size();
    require_value(key.size() == n_rows && n_rows == current.size() && current.size() == n_census && n_census == 23 && key == current,
                  "profile or price discrepancy");
    std::vector<Profile> open_keys;
    for (const js::Value& row : status.at("remaining").arr) open_keys.push_back(profile(row));
    std::set<Profile> open_set(open_keys.begin(), open_keys.end());
    long long unresolved = status.at("unresolved_profiles").as_i64();
    long long checked = status.at("checked_profiles").as_i64();
    require_value((long long)open_keys.size() == (long long)open_set.size() && (long long)open_set.size() == unresolved && unresolved == 23 - checked,
                  "residual count mismatch");
    std::set<Profile> unchecked;
    for (const js::Value& row : status.at("census").arr)
        if (!truthy_string(row.get("checked_exclusion_receipt"))) unchecked.insert(profile(row));
    require_value(open_set == unchecked, "residual scope mismatch");
    for (const js::Value& row : status.at("census").arr) {
        if (!open_set.count(profile(row))) {
            std::string receipt = util::join(P.D4, row.at("checked_exclusion_receipt").as_str());
            bool inside = false, file = false;
            std::string resolved = util::resolve(receipt);
            const std::string base = P.D4;
            inside = resolved == base || (resolved.size() > base.size() && resolved.compare(0, base.size(), base) == 0 && resolved[base.size()] == '/');
            file = util::is_file(receipt);
            require_value(inside && file, "unavailable exclusion receipt");
        }
    }
    return open_keys;
}

Arb pow2(const Arb& x) { return pow(x, 2); }

// check_d4_target.calculate
Arb calculate(const Losses& losses, std::vector<Q> prefix, const Q& old_credit, const Q& credit) {
    py::ctx.prec = 448;
    require_value(prefix.size() == 26 && credit >= old_credit, "invalid price replacement");
    std::vector<Q> revised = prefix;
    revised[22] = revised[22] - (credit - old_credit);
    {
        Q mx = qmax(revised);
        size_t first = 0;
        while (!(revised[first] == mx)) first++;
        require_value(first == 22, "threshold no longer attained at count 22");
    }
    Arb radius_sq = ball(Q(3, 2));
    Arb cosine = ball(Q(23, 20)) / radius_sq.sqrt();
    Arb sine = (1 - pow2(cosine)).sqrt();
    Arb integral = cosine.acos();
    for (int degree : {2, 4}) integral = ((degree - 1) * integral - pow(sine, degree - 1) * cosine) / degree;
    Arb cap = 4 * Arb::pi() / 3 * pow2(radius_sq) * integral;
    const BranchKey winner = {"M=26", "compact prefix"};
    auto find = [&](const BranchKey& k) -> const Q& {
        for (const auto& kv : losses) if (kv.first == k) return kv.second;
        throw py::KeyError("('" + k.first + "', '" + k.second + "')");
    };
    require_value(ball(find(winner) - qmax(prefix)) > cap, "cap not covered by baseline");
    std::vector<std::pair<BranchKey, Arb>> values;
    for (const auto& kv : losses) values.push_back({kv.first, ball(kv.second)});
    for (auto& kv : values) if (kv.first == winner) kv.second = ball(qmax(revised)) + cap;
    Arb unit = pow2(Arb::pi()) / 2;
    std::vector<std::pair<BranchKey, Arb>> denominators;
    for (const auto& kv : values) denominators.push_back({kv.first, unit * pow2(radius_sq) - kv.second});
    bool positive = true;
    for (const auto& kv : denominators) if (!(kv.second > 0)) positive = false;
    require_value(denominators.size() == 17 && positive, "invalid volume denominator");
    std::vector<std::pair<BranchKey, Arb>> densities;
    for (const auto& kv : denominators) densities.push_back({kv.first, unit / kv.second});
    Arb lead;
    for (const auto& kv : densities) if (kv.first == winner) lead = kv.second;
    bool controlling = true;
    for (const auto& kv : densities) if (!(kv.first == winner) && !(lead > kv.second)) controlling = false;
    require_value(controlling, "wrong controlling branch");
    return lead;
}

std::string pad15(const std::string& digits) { return digits.size() >= 15 ? digits : std::string(15 - digits.size(), '0') + digits; }

Losses read_losses(const js::Value& accepted) {
    Losses out;
    const js::Value& branches = accepted.at("branches");
    for (size_t i = 0; i < branches.keys.size(); i++)
        for (size_t j = 0; j < branches.vals[i].keys.size(); j++)
            out.push_back({{branches.keys[i], branches.vals[i].keys[j]}, fraction_of(branches.vals[i].vals[j])});
    return out;
}

}  // namespace

int main_check_d4_target(int argc, char** argv, const std::string& root) {
    bool incumbent = false;
    for (int i = 1; i < argc; i++) {
        if (std::string(argv[i]) == "--incumbent") incumbent = true;
        else {
            std::cerr << "usage: check_d4_target [--incumbent]" << std::endl;
            return 2;
        }
    }
    Paths P = paths(root);
    js::Value base = frontier_audit(root);
    js::Value status = coverage_result(P);
    const js::Value& rows = base.at("cheaper_rows");
    std::vector<Profile> open_keys = gate(rows, status, P);
    {
        std::vector<js::Value> malformed(3, js::Value::array());
        for (size_t i = 0; i + 1 < rows.arr.size(); i++) malformed[0].push(rows.arr[i]);
        for (size_t i = 0; i + 1 < rows.arr.size(); i++) malformed[1].push(rows.arr[i]);
        malformed[1].push(rows.arr[0]);
        {
            js::Value first = rows.arr[0];
            first.set("credit", js::Value::str("0"));
            malformed[2].push(first);
            for (size_t i = 1; i < rows.arr.size(); i++) malformed[2].push(rows.arr[i]);
        }
        for (const js::Value& bad : malformed) {
            try {
                gate(bad, status, P);
            } catch (const py::ValueError&) {
                continue;
            }
            throw py::ValueError("malformed census not rejected");
        }
    }
    require_value(js::equal(base.at("at_target"), js::Value::integer(5)), "wrong number of target-price ties");
    if (!incumbent && !open_keys.empty()) {
        std::cerr << "UNRESOLVED_D4_TARGET: " << open_keys.size() << " cheaper profiles still open" << std::endl;
        throw d4::SystemExit{2};
    }
    js::Value accepted = read_json(util::join(P.PRIOR, "d4/final.json"));
    Losses losses = read_losses(accepted);
    {
        std::map<std::string, long long> groups;
        for (const auto& kv : losses) groups[kv.first.first]++;
        std::map<std::string, long long> want = {{"M<=23", 1}, {"M=24", 1}, {"M=25", 2}, {"M=26", 3}, {"M=27", 4}, {"M=28", 5}, {"M>=29", 1}};
        require_value(js::equal(accepted.at("status"), js::Value::str("PASS")) && groups == want, "incorrect inherited branch partition");
    }
    std::vector<Q> previous;
    for (const js::Value& x : accepted.at("counts27").arr) previous.push_back(fraction_of(x));
    {
        Q coupled(0);
        bool found = false;
        for (const auto& kv : losses) if (kv.first == BranchKey{"M=27", "coupled compact prefix"}) { coupled = kv.second; found = true; }
        if (!found) throw py::KeyError("('M=27', 'coupled compact prefix')");
        require_value(previous.size() == 26 && qmax(previous) == coupled, "coupled count mismatch");
    }
    Q target = fraction_of(base.at("target_price"));
    Q old = fraction_of(read_json(util::join(P.PRIOR, "d4/fresh/result.json")).at("new_credit"));
    std::map<Profile, Q> prices = price_map(rows);
    {
        Q mn = prices.begin()->second, mx = prices.begin()->second;
        for (const auto& kv : prices) { if (kv.second < mn) mn = kv.second; if (kv.second > mx) mx = kv.second; }
        require_value(old == mn && mx < target, "not the complete strict price window");
    }
    Q price = target;
    for (const Profile& k : open_keys) if (prices.at(k) < price) price = prices.at(k);
    std::vector<Q> prefix;
    for (const js::Value& x : accepted.at("prefix25").arr) prefix.push_back(fraction_of(x));
    Arb density = calculate(losses, prefix, old, price);
    std::string ceiling;
    bool unique = unique_ceiling(density * 1000000000000000L, ceiling);
    {
        bool strict = false;
        if (unique) {
            fmpz_t z;
            fmpz_init(z);
            fmpz_set_str(z, ceiling.c_str(), 10);
            Arb c = Arb::from_fmpz(z);
            fmpz_clear(z);
            strict = density < c / 1000000000000000L;
        }
        require_value(unique && strict, "no strict decimal");
    }
    if (!incumbent)
        require_value(ceiling == "628071145232134" && js::equal(status.at("status"), js::Value::str("ALL_23_GRAPH_ROWS_CHECKED_COORDINATOR_ACCEPTANCE_REQUIRED")),
                      "target result mismatch");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str(incumbent ? "D4_INCUMBENT_CHECK" : "D4_COMPLETE_V36_ASSEMBLY_PASS"));
    out.set("closed_profiles", js::Value::integer(23 - (long long)open_keys.size()));
    out.set("remaining_profiles", js::Value::integer((long long)open_keys.size()));
    out.set("branches", js::Value::integer(17));
    out.set("strict_ceiling", js::Value::str("0." + pad15(ceiling)));
    out.set("density", js::Value::str(density.str()));
    js::DumpOptions o;
    o.indent = 2;
    std::cout << js::dump(out, o) << std::endl;
    return 0;
}

int main_current_d4(int argc, char** argv, const std::string& root) {
    std::vector<std::string> args(argv + 1, argv + argc);
    assert_that(args.empty() || args == std::vector<std::string>{"--w287"} || args == std::vector<std::string>{"--v33"});
    if (!args.empty())
        throw py::RuntimeError("current_d4 " + args[0] + " is not ported: no driver step runs it (frozen_w287 is not executed)");
    Paths P = paths(root);
    js::Value source = frontier_audit(root);
    const js::Value& rows = source.at("cheaper_rows");
    js::Value status = coverage_result(P);
    std::map<Profile, Q> prices = price_map(rows);
    assert_that(rows.arr.size() == prices.size() && prices.size() == 23 && js::equal(source.at("at_target"), js::Value::integer(5)));
    {
        std::set<Profile> census;
        for (const js::Value& row : status.at("census").arr) census.insert(profile(row));
        std::set<Profile> price_keys;
        for (const auto& kv : prices) price_keys.insert(kv.first);
        assert_that(status.at("census").arr.size() == 23 && census == price_keys);
    }
    std::vector<Profile> left;
    for (const js::Value& row : status.at("remaining").arr) left.push_back(profile(row));
    {
        std::set<Profile> ls(left.begin(), left.end());
        assert_that(left.size() == ls.size() && (long long)ls.size() == status.at("unresolved_profiles").as_i64() &&
                    status.at("unresolved_profiles").as_i64() == 23 - status.at("checked_profiles").as_i64());
        std::set<Profile> unchecked;
        for (const js::Value& row : status.at("census").arr)
            if (row.get("checked_exclusion_receipt") == nullptr) unchecked.insert(profile(row));
        assert_that(ls == unchecked);
    }
    Q credit = fraction_of(source.at("target_price"));
    for (const Profile& k : left) if (prices.at(k) < credit) credit = prices.at(k);
    Q old = prices.begin()->second;
    for (const auto& kv : prices) if (kv.second < old) old = kv.second;
    assert_that(old == fraction_of(read_json(util::join(P.PRIOR, "d4/fresh/result.json")).at("new_credit")));
    js::Value accepted = read_json(util::join(P.PRIOR, "d4/final.json"));
    assert_that(js::equal(accepted.at("status"), js::Value::str("PASS")) && accepted.at("counts27").arr.size() == 26);
    std::vector<Q> prefix;
    for (const js::Value& x : accepted.at("prefix25").arr) prefix.push_back(fraction_of(x));
    Losses bounds = read_losses(accepted);
    const BranchKey lead = {"M=26", "compact prefix"};
    {
        Q lead_value(0);
        bool found = false;
        std::vector<Q> all;
        for (const auto& kv : bounds) { all.push_back(kv.second); if (kv.first == lead) { lead_value = kv.second; found = true; } }
        if (!found) throw py::KeyError("('M=26', 'compact prefix')");
        assert_that(prefix.size() == 26 && bounds.size() == 17 && qmax(all) == lead_value);
    }
    py::ctx.prec = 400;
    Arb radius = ball(Q(3, 2)).sqrt();
    Arb angle = (ball(Q(23, 20)) / radius).acos();
    Arb s2, s4;
    arb_sin(s2.v, (2 * angle).v, py::ctx.prec);
    arb_sin(s4.v, (4 * angle).v, py::ctx.prec);
    Arb cap = (4 * Arb::pi() / 3) * pow(radius, 4) * (3 * angle / 8 - s2 / 4 + s4 / 32);
    Q lead_loss(0);
    for (const auto& kv : bounds) if (kv.first == lead) lead_loss = kv.second;
    assert_that(ball(lead_loss - qmax(prefix)) > cap);
    prefix[22] = prefix[22] - (credit - old);
    std::vector<std::pair<BranchKey, Arb>> upper;
    for (const auto& kv : bounds) upper.push_back({kv.first, ball(kv.second)});
    for (auto& kv : upper) if (kv.first == lead) kv.second = ball(qmax(prefix)) + cap;
    Arb unit = pow(Arb::pi(), 2) / 2;
    std::vector<std::pair<BranchKey, Arb>> denominators;
    for (const auto& kv : upper) denominators.push_back({kv.first, ball(Q(9, 4)) * unit - kv.second});
    for (const auto& kv : denominators) assert_that(kv.second > 0);
    std::vector<std::pair<BranchKey, Arb>> densities;
    for (const auto& kv : denominators) densities.push_back({kv.first, unit / kv.second});
    Arb top;
    for (const auto& kv : densities) if (kv.first == lead) top = kv.second;
    for (const auto& kv : densities) if (!(kv.first == lead)) assert_that(top > kv.second);
    std::string rounded;
    bool unique = unique_ceiling(top * 1000000000000000L, rounded);
    {
        bool strict = false;
        if (unique) {
            fmpz_t z;
            fmpz_init(z);
            fmpz_set_str(z, rounded.c_str(), 10);
            Q q = Q::from_fmpz(z) / Q(1000000000000000L);
            fmpz_clear(z);
            strict = top < ball(q);
        }
        assert_that(unique && strict);
    }
    js::Value contexts = js::Value::object();
    {
        std::vector<std::string> order;
        std::map<std::string, long long> counts;
        for (const Profile& k : left) {
            std::string s = "(" + std::to_string(k[0]) + ", " + std::to_string(k[1]) + ", " + std::to_string(k[2]) + ")";
            if (!counts.count(s)) order.push_back(s);
            counts[s]++;
        }
        for (const std::string& s : order) contexts.set(s, js::Value::integer(counts[s]));
    }
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("ASSEMBLED_FROM_REPLAYED_PROFILES_REVIEW_REQUIRED"));
    out.set("covered", js::Value::str("all packings in D4"));
    out.set("closed", js::Value::integer(23 - (long long)left.size()));
    out.set("remaining", js::Value::integer((long long)left.size()));
    out.set("remaining_contexts", contexts);
    out.set("minimum_credit", js::Value::str(credit.str()));
    out.set("old_credit", js::Value::str(old.str()));
    out.set("verified_branch_count", js::Value::integer((long long)upper.size()));
    out.set("volume_cap_2p3", js::Value::str(cap.str()));
    out.set("density", js::Value::str(top.str()));
    out.set("strict_ceiling", js::Value::str("0." + pad15(rounded)));
    out.set("historical_original_recovered", js::Value::boolean(false));
    js::DumpOptions o;
    o.indent = 2;
    std::cout << js::dump(out, o) << std::endl;
    return 0;
}

}  // namespace d4::steps45

#ifdef D4_MAIN_CHECK_TARGET
int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment(false);
        return d4::steps45::main_check_d4_target(argc, argv, d4::package_root());
    });
}
#endif
#ifdef D4_MAIN_CURRENT
int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment(false);
        return d4::steps45::main_current_d4(argc, argv, d4::package_root());
    });
}
#endif
