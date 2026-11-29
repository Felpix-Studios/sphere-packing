// Port of the contacts stage of step 26: followup.run(out, True, "after-3") with contact_bound.py, anchor_refine.py,
// fund_joint.contact_cases, marked_layers.prove_layer, contact_run.witness and followup.prepare_followup/verify_assembled.
#include <algorithm>
#include <cmath>
#include <limits>

#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include "d4common.hpp"
#include "exact.hpp"
#include "layers.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4s {

namespace typed = d4::typed;
namespace os = d4::os;
using py::Arb;

namespace {
const Key2 PAIR01 = {0, 1};
const Q PATCH_WIDTH(1, 4096), OFF_FLOOR(1, 200000), SHARE(1, 23);
const long STRIPE_GRID = 1L << 20;
const double INF = std::numeric_limits<double>::infinity();

bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }

js::Value jqs(const std::vector<Q>& v) {
    js::Value a = js::Value::array();
    for (const Q& q : v) a.push(jq(q));
    return a;
}

Q qmin(const Q& a, const Q& b) { return b < a ? b : a; }
Q qmax(const Q& a, const Q& b) { return b > a ? b : a; }

long qfloor(const Q& x) {
    fmpz_t f;
    fmpz_init(f);
    fmpz_fdiv_q(f, fmpq_numref(x.v), fmpq_denref(x.v));
    long r = fmpz_get_si(f);
    fmpz_clear(f);
    return r;
}

// the derivative array of a dense tensor along one axis (index * plane, index >= 1), in the original axis order
std::pair<std::vector<Q>, std::vector<size_t>> derivative_data(const exact::Tensor3& tensor, int axis) {
    const int n = tensor.n;
    std::vector<size_t> shape = {(size_t)n, (size_t)n, (size_t)n};
    shape[(size_t)axis] = (size_t)(n - 1);
    std::vector<Q> data;
    for (size_t i = 0; i < shape[0]; i++)
        for (size_t j = 0; j < shape[1]; j++)
            for (size_t k = 0; k < shape[2]; k++) {
                size_t idx[3] = {i, j, k};
                idx[axis] += 1;
                data.push_back(Q((long)idx[axis]) * tensor.at((int)idx[0], (int)idx[1], (int)idx[2]));
            }
    return {data, shape};
}

struct Enclosure {
    js::Value json;
    Q center;
    std::pair<Q, Q> stripe;
    Q near_slope, wide_slope, slow, fast, near_top, wide_top;
    std::array<std::pair<Q, Q>, 3> duals;
    Q anchor;
};

std::array<Q, 4> patch_gradient(Model& model, const std::pair<Q, Q>& stripe, const std::pair<Q, Q>& near, const std::pair<Q, Q>& wide) {
    auto gradient = os::Pi_grad_bounds_arb(near.first, near.second, wide.first, wide.second, stripe.first, stripe.second);
    require_v(gradient.has_value() && model.q() == 2 && model.M() == 25, "missing positive-overlap derivatives");
    const Arb &pi_near_neg = (*gradient)[1], &pi_wide_neg = (*gradient)[2], &pi_angle = (*gradient)[3];
    typed::PairTensor tensor = model.pair_tensor(PAIR01);
    const int q = tensor.q, na = tensor.na;
    auto feature = [&](int index, const std::pair<Q, Q>& span) {
        return interval(typed::tvar(model.lo(index), model.hi(index), span.first), typed::tvar(model.lo(index), model.hi(index), span.second));
    };
    Arb near_features = feature(0, near), wide_features = feature(1, wide);
    Arb angle = interval(stripe.first, stripe.second);
    std::vector<Q> d0, d1, d2;
    for (int a = 0; a < na; a++)
        for (int j = 0; j < q; j++) d0.push_back(tensor.at(a, 1, j));
    for (int a = 0; a < na; a++)
        for (int i = 0; i < q; i++) d1.push_back(tensor.at(a, i, 1));
    for (int a = 1; a < na; a++)
        for (int i = 0; i < q; i++)
            for (int j = 0; j < q; j++) d2.push_back(Q(a) * tensor.at(a, i, j));
    Arb pp_near = evaluate_interval(d0, {(size_t)na, (size_t)q}, {angle, wide_features});
    Arb pp_wide = evaluate_interval(d1, {(size_t)na, (size_t)q}, {angle, near_features});
    Arb pp_angle = evaluate_interval(d2, {(size_t)(na - 1), (size_t)q, (size_t)q}, {angle, near_features, wide_features});
    std::array<Q, 4> out;
    const std::pair<Q, Q>* spans[2] = {&near, &wide};
    const Arb* polys[2] = {&pp_near, &pp_wide};
    const Arb* negs[2] = {&pi_near_neg, &pi_wide_neg};
    for (int index = 0; index < 2; index++) {
        Arb radius = interval(spans[index]->first, spans[index]->second);
        Arb square = exact::arb_fr(Q(3, 2)) - pow(radius / 2, 2);
        require_v(square > 0, "invalid cap derivative box");
        Arb cap_negative = (2 * Arb::pi() / 3) * square * square.sqrt();
        Arb derivative = -(*negs[index]) - (2 * (*polys[index])) / exact::arb_fr(model.hi(index) - model.lo(index));
        out[(size_t)index] = lower_grid(derivative + exact::arb_fr(model.lam(index) / Q(24)) * cap_negative);
    }
    Arb angular = pi_angle - pp_angle;
    Q slower = -upper_grid(angular), faster = -lower_grid(angular);
    require_v(qmin(qmin(out[0], out[1]), slower) > Q(0) && slower <= faster, "unresolved residual derivative signs");
    out[2] = slower;
    out[3] = faster;
    return out;
}

Enclosure contact_enclosure(Model& model, const Floors& floors, int stripe_top, int stripe_bottom) {
    std::pair<Q, Q> near = {model.lo(0), model.lo(0) + PATCH_WIDTH}, wide = {model.lo(1), model.lo(1) + PATCH_WIDTH};
    require_v(near.second < model.hi(0) && wide.second < model.hi(1), "patch misses original type box");
    Enclosure e;
    e.center = typed::tau(near.first, wide.first);
    long tick = qfloor(e.center * Q(STRIPE_GRID));
    bool known = (stripe_top == 8 && stripe_bottom == 4) || (stripe_top == 32 && stripe_bottom == 4) || (stripe_top == 32 && stripe_bottom == 32);
    require_v(known, "unknown contact stripe");
    e.stripe = {Q(tick - stripe_bottom, STRIPE_GRID), Q(tick + stripe_top, STRIPE_GRID)};
    require_v(e.stripe.first < e.center && e.center < e.stripe.second, "contact outside its closed stripe");
    std::array<Q, 4> g = patch_gradient(model, e.stripe, near, wide);
    e.near_slope = g[0];
    e.wide_slope = g[1];
    e.slow = g[2];
    e.fast = g[3];
    auto tops = tau_majorants(near, wide);
    e.near_top = tops.first;
    e.wide_top = tops.second;
    Q near_price = e.near_slope / e.near_top, wide_price = e.wide_slope / e.wide_top;
    Q edge_price = qmin(near_price, Q(2) * wide_price - e.fast);
    e.duals = {std::make_pair(wide_price, wide_price), std::make_pair(edge_price, Q(2) * wide_price - edge_price),
               std::make_pair(Q(2) * wide_price - edge_price, edge_price)};
    for (const auto& d : e.duals)
        require_v(qmin(d.first, d.second) >= e.fast && qmax(d.first, d.second) * e.near_top <= e.near_slope && (d.first + d.second) * e.wide_top <= Q(2) * e.wide_slope,
                  "insufficient verified shared-radius price");
    e.anchor = d4s::endpoint(pair_value(model, PAIR01, {e.center, near.first, wide.first}), false) - floors.pair.at(PAIR01);
    require_v(Q(0) < e.anchor && e.anchor < OFF_FLOOR / Q(2), "bad contact anchor excess");
    js::Value off = js::Value::array();
    off.push(off_patch(model, PAIR01, e.stripe, {near.second, model.hi(0)}, {wide.first, model.hi(1)}, floors.pair.at(PAIR01) + OFF_FLOOR));
    off.push(off_patch(model, PAIR01, e.stripe, {near.first, near.second}, {wide.second, model.hi(1)}, floors.pair.at(PAIR01) + OFF_FLOOR));
    js::Value j = js::Value::object();
    j.set("center", jq(e.center));
    j.set("stripe", jpair(e.stripe.first, e.stripe.second));
    j.set("radial_slope_lower", jpair(e.near_slope, e.wide_slope));
    j.set("angular_neg_slope_bounds", jpair(e.slow, e.fast));
    j.set("contact_slope_upper", jpair(e.near_top, e.wide_top));
    js::Value duals = js::Value::array();
    for (const auto& d : e.duals) duals.push(jpair(d.first, d.second));
    j.set("duals", duals);
    j.set("pair_anchor_excess_lower", jq(e.anchor));
    j.set("off_patch_sum_excess_lower", jq(OFF_FLOOR));
    j.set("off_patch", off);
    e.json = j;
    return e;
}

// contact_bound.supplement: wraps `base` and counts the boxes inside the stripe in *used
tcheck::OnBox supplement(const Enclosure& enc, const tcheck::OnBox& base_matcher, double base_threshold, long* used) {
    const double stripe_low = enc.stripe.first.to_double(), stripe_high = enc.stripe.second.to_double();
    require_v(Q::from_double(stripe_low) == enc.stripe.first && Q::from_double(stripe_high) == enc.stripe.second, "nonexact stripe representation");
    const double center_lower = typed::float_down(enc.center), center_upper = typed::float_up(enc.center);
    const double base = typed::float_down(Q(2) * enc.anchor * SHARE);
    const double left = typed::float_down(enc.slow * SHARE);
    std::vector<std::array<double, 2>> rights;
    for (const auto& row : enc.duals) rights.push_back({typed::float_down((row.first - enc.fast) * SHARE), typed::float_down((row.second - enc.fast) * SHARE)});
    const double off_floor = typed::float_down(OFF_FLOOR * SHARE);
    return [=](const std::vector<double>& lows, const std::vector<double>& highs, size_t n) {
        std::vector<double> old = base_matcher(lows, highs, n);
        for (size_t i = 0; i < n; i++) {
            bool mask = true;
            for (size_t c = 1; c < 3; c++) mask = mask && lows[i * 3 + c] >= stripe_low && highs[i * 3 + c] <= stripe_high;
            if (!mask) continue;
            (*used)++;
            double below[2], above[2];
            for (size_t c = 0; c < 2; c++) {
                double b = std::nextafter(center_lower - highs[i * 3 + 1 + c], -INF);
                below[c] = 0.0 >= b ? 0.0 : b;   // np.maximum(0.0, x)
                double a = std::nextafter(lows[i * 3 + 1 + c] - center_upper, -INF);
                above[c] = 0.0 >= a ? 0.0 : a;
            }
            double left_value[2] = {std::nextafter(left * below[0], -INF), std::nextafter(left * below[1], -INF)};
            double lower = base;
            for (const auto& sloped : rights) {
                double e0 = std::nextafter(left_value[0] + std::nextafter(above[0] * sloped[0], -INF), -INF);
                double e1 = std::nextafter(left_value[1] + std::nextafter(above[1] * sloped[1], -INF), -INF);
                double value = std::nextafter(base + std::nextafter(e0 + e1, -INF), -INF);
                lower = lower >= value ? lower : value;   // np.maximum
            }
            double mn = lower <= off_floor ? lower : off_floor;   // np.minimum
            double cand = std::nextafter(base_threshold + mn, -INF);
            old[i] = old[i] >= cand ? old[i] : cand;
        }
        return old;
    };
}

struct ContactPrep {
    std::unique_ptr<Prepared> prepared;
    Tables tables;
    std::vector<Case> cases;
    js::Value drops;
    Enclosure enclosure;
};

const std::vector<std::pair<Q, Q>>& contact_splits_refined() {
    static const std::vector<std::pair<Q, Q>> s = {{Q(4097, 8192), Q::parse("2.00024")}, {Q(2049, 4096), Q::parse("2.00048")}, {Q(1025, 2048), Q::parse("2.00097")},
                                                    {Q(513, 1024), Q::parse("2.00195")},  {Q(257, 512), Q::parse("2.0038")},    {Q(129, 256), Q::parse("2.0077")},
                                                    {Q(259, 512), Q::parse("2.0117")},    {Q(65, 128), Q::parse("2.0157")}};
    return s;
}

ContactPrep prepare_contact(const Joint& joint, const js::Value& selected, bool replay, int stripe_top, int stripe_bottom) {
    require_v(eq_str(selected.at("a22_mode"), "contact-refined"), "wrong 5669 baseline");
    ContactPrep cp;
    cp.prepared = prepare(joint.old);
    Prepared& prepared = *cp.prepared;
    cp.tables = tables22(joint, prepared, selected.at("near_slabs"), selected.at("mixed_slabs"), replay);
    const std::array<Q, 3>& weights = prepared.weights.at(MIXED_KEY);
    require_v(weights == std::array<Q, 3>{Q(0), SHARE, SHARE}, "not the two paid 01 edges");
    cp.cases = contact_cases(*prepared.model, prepared.floors, weights, cp.drops);
    cp.enclosure = contact_enclosure(*prepared.model, prepared.floors, stripe_top, stripe_bottom);
    return cp;
}

// contact_bound.check_mixed; `anchor_factory` null for the plain call
using AnchorFactory = std::function<tcheck::OnBox(const tcheck::OnBox&, long*)>;
js::Value check_mixed(Prepared& prepared, const Tables& tables, const std::vector<Case>& cases, const Enclosure& enc, const Q& bonus,
                      const AnchorFactory* anchor_factory) {
    Model& model = *prepared.model;
    const std::array<Q, 3>& weights = prepared.weights.at(MIXED_KEY);
    require_v(Q(0) < bonus && bonus < Q(1, 100000) && weights == std::array<Q, 3>{Q(0), SHARE, SHARE}, "invalid marked 001 input");
    Q gain = prepared.base.at(MIXED_KEY) + bonus;
    std::vector<FailedBox> failures;
    js::Value output = js::Value::object();
    output.set("key", jkey(MIXED_KEY));
    output.set("bonus", jq(bonus));
    output.set("base_floor", jq(prepared.base.at(MIXED_KEY)));
    js::Value coverage = js::Value::array();
    long total_boxes = 0, contact_boxes = 0;
    try {
        for (const Case& c : cases) {
            LocalThreshold lt = local_threshold(model, prepared.floors, MIXED_KEY, tables, gain, c.kept, &weights);
            long used = 0, anchored = 0;
            tcheck::OnBox match = lt.on_box;
            const bool both = std::find(c.kept.begin(), c.kept.end(), 1) != c.kept.end() && std::find(c.kept.begin(), c.kept.end(), 2) != c.kept.end();
            if (both) {
                match = supplement(enc, match, lt.threshold, &used);
                if (anchor_factory) match = (*anchor_factory)(match, &anchored);
            }
            for (const auto& corner : c.corners.corners) {
                long before = used, before_anchor = anchored;
                long boxes = run_t_checker(corner.second, c.corners.side, c.domain, lt.threshold, match, 240000, &failures);
                js::Value row = js::Value::object();
                row.set("retained_constant_edges", jlist(c.kept));
                row.set("radii_corner", corner.first);
                row.set("boxes", jint(boxes));
                row.set("joint_contact_boxes", jint(used - before));
                if (anchor_factory) row.set("anchor_boxes", jint(anchored - before_anchor));
                coverage.push(row);
                total_boxes += boxes;
                contact_boxes += used - before;
            }
        }
    } catch (const typed::Reject& error) {
        js::Value r = output;
        r.set("status", js::Value::str("UNRESOLVED"));
        js::Value fb = js::Value::array();
        for (const FailedBox& box : failures) {
            js::Value b = js::Value::array();
            for (const auto& p : box) b.push(jpair(p.first, p.second));
            fb.push(b);
        }
        r.set("failed_boxes", fb);
        r.set("reason", js::Value::str(error.what()));
        return r;
    }
    require_v(coverage.size() == 226 && contact_boxes > 0, "missing marked corners or shared-contact encounters");
    js::Value proof = js::Value::object();
    proof.set("status", js::Value::str("PASS"));
    proof.set("key", jkey(MIXED_KEY));
    proof.set("joint_gain", jq(gain));
    proof.set("coverage", coverage);
    proof.set("boxes", jint(total_boxes));
    proof.set("multiplicity", jint(693));
    js::Value r = output;
    r.set("status", js::Value::str("PASS"));
    r.set("proof", proof);
    return r;
}

// ---------------------------------------------------------------- anchor_refine.py
const std::pair<Q, Q> NEAR_WINDOW = {Q(49, 100), Q(1, 2)};

struct AnchorData {
    js::Value json;
    std::pair<Q, Q> stripe;
    std::vector<Q> coefficients;
};

AnchorData proof_data(Prepared& prepared, const Enclosure& enc) {
    Model& model = *prepared.model;
    exact::Tensor3 tensor = model.ec().R_tensor(MIXED_KEY);
    const std::pair<Q, Q>& stripe = enc.stripe;
    const Q& center = enc.center;
    require_v(enc.duals[0].first == enc.duals[0].second, "missing symmetric contact dual");
    Q min_cost = qmin(enc.slow, enc.duals[0].first - enc.fast) * SHARE;
    std::vector<Q> bound;
    Arb window = interval(NEAR_WINDOW.first, NEAR_WINDOW.second), strip = interval(stripe.first, stripe.second);
    for (int axis : {1, 2}) {
        auto dd = derivative_data(tensor, axis);
        bound.push_back(d4s::endpoint(abs(evaluate_interval(dd.first, dd.second, {window, strip, strip})), true));
    }
    Q budget = OFF_FLOOR * SHARE - Q(2) * enc.anchor * SHARE;
    Q drift = qmax(center - stripe.first, stripe.second - center);
    require_v(qmax(bound[0], bound[1]) <= min_cost && (bound[0] + bound[1]) * drift <= budget, "insufficient angular or off-patch payback");
    AnchorData d;
    d.stripe = stripe;
    const int n = tensor.n;
    for (int plane = 0; plane < n; plane++) {
        Q sum(0);
        for (int row = 0; row < n; row++)
            for (int column = 0; column < n; column++) sum += tensor.at(plane, row, column) * center.pow(row + column);
        d.coefficients.push_back(sum);
    }
    js::Value j = js::Value::object();
    j.set("near_window", jpair(NEAR_WINDOW.first, NEAR_WINDOW.second));
    j.set("stripe", jpair(stripe.first, stripe.second));
    j.set("angle_derivative_abs_upper", jqs(bound));
    j.set("minimum_paid_contact_slope", jq(min_cost));
    j.set("off_patch_budget", jq(budget));
    j.set("coefficients", jqs(d.coefficients));
    d.json = j;
    return d;
}

js::Value target_proof(Prepared& prepared, const Enclosure& enc, const AnchorData& data, const Q& bonus) {
    Model& model = *prepared.model;
    Q rhs = model.triple_old(MIXED_KEY) - prepared.floors.triple.at(MIXED_KEY) - prepared.base.at(MIXED_KEY) - bonus;
    rhs += Q(2) * enc.anchor * SHARE;
    struct Item {
        Q low, high;
        long depth;
    };
    std::vector<Item> stack = {{NEAR_WINDOW.first, NEAR_WINDOW.second, 0}};
    long boxes = 0;
    while (!stack.empty()) {
        Item it = stack.back();
        stack.pop_back();
        boxes++;
        std::vector<Q> coeffs = exact::bern_coeffs_1d(data.coefficients, it.low, it.high);
        Q top = coeffs[0];
        for (const Q& c : coeffs)
            if (c > top) top = c;
        if (top <= rhs) continue;
        if (boxes >= 4096 || it.depth >= 36) {
            js::Value r = js::Value::object();
            r.set("status", js::Value::str("UNRESOLVED"));
            r.set("boxes", jint(boxes));
            r.set("limiting_subinterval", jpair(it.low, it.high));
            r.set("threshold", jq(rhs));
            return r;
        }
        Q middle = (it.low + it.high) / Q(2);
        stack.push_back({middle, it.high, it.depth + 1});
        stack.push_back({it.low, middle, it.depth + 1});
    }
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("boxes", jint(boxes));
    r.set("threshold", jq(rhs));
    return r;
}

js::Value anchor_check(Prepared& prepared, const Tables& tables, const std::vector<Case>& cases, const Enclosure& enc, const AnchorData& data, const Q& bonus) {
    js::Value univariate = target_proof(prepared, enc, data, bonus);
    js::Value info = js::Value::object();
    info.set("bonus", jq(bonus));
    info.set("univariate", univariate);
    if (!eq_str(univariate.at("status"), "PASS")) {
        info.set("status", js::Value::str("UNRESOLVED"));
        return info;
    }
    // matcher(data): the proved region is the near window times the stripe twice
    std::array<double, 3> left = {typed::float_up(NEAR_WINDOW.first), typed::float_up(data.stripe.first), typed::float_up(data.stripe.first)};
    std::array<double, 3> right = {typed::float_down(NEAR_WINDOW.second), typed::float_down(data.stripe.second), typed::float_down(data.stripe.second)};
    AnchorFactory factory = [left, right](const tcheck::OnBox& original, long* used) {
        return tcheck::OnBox([original, left, right, used](const std::vector<double>& lows, const std::vector<double>& highs, size_t n) {
            std::vector<double> threshold = original(lows, highs, n);
            for (size_t i = 0; i < n; i++) {
                bool proved = true;
                for (size_t c = 0; c < 3; c++) proved = proved && lows[i * 3 + c] >= left[c] && highs[i * 3 + c] <= right[c];
                if (proved) {
                    (*used)++;
                    threshold[i] = INF;
                }
            }
            return threshold;
        });
    };
    js::Value report = check_mixed(prepared, tables, cases, enc, bonus, &factory);
    if (eq_str(report.at("status"), "PASS")) {
        long anchor_boxes = 0;
        for (const js::Value& row : report.at("proof").at("coverage").arr) anchor_boxes += row.at("anchor_boxes").as_i64();
        require_v(anchor_boxes > 0, "seam proof was not used");
    }
    info.set("status", report.at("status"));
    info.set("marked", report);
    return info;
}

struct Followup {
    std::unique_ptr<Joint> joint;
    js::Value author, full, proofs, anchored;
    ContactPrep cp;
};

Followup prepare_followup(bool replay) {
    Followup f;
    Existing ex = existing();
    f.author = ex.author;
    f.proofs = ex.proofs;
    f.full = checked("contact-5691/full-1");
    js::Value chosen = checked("contact-5691/anchor-1");
    require_v(eq_str(f.full.at("status"), "PASS") && eq_str(chosen.at("status"), "LOCAL PASS"), "incomplete 5691 parent");
    f.joint = std::make_unique<Joint>();
    f.cp = prepare_contact(*f.joint, ex.stage, replay, 32, 32);
    Prepared& prepared = *f.cp.prepared;
    AnchorData data = proof_data(prepared, f.cp.enclosure);
    require_v(js::equal(data.json, chosen.at("data")) && js::equal(contact_witness(prepared), chosen.at("legal_price")) &&
                  js::equal(f.cp.drops, ex.stage.at("drop_proof")),
              "anchored data changed");
    f.anchored = anchor_check(prepared, f.cp.tables, f.cp.cases, f.cp.enclosure, data, fr_of(chosen.at("best").at("bonus")));
    require_v(js::equal(f.anchored, chosen.at("best")), "stronger anchor check did not reproduce");
    return f;
}

js::Value verify_assembled(Followup& f, const js::Value& selected) {
    Q marked_near = fr_of(f.proofs.arr.at(1).at("bonus"));
    Q paid = fr_of(f.proofs.arr.at(1).at("base_floor")) + marked_near;
    js::Value tally = paired_marks(marked_near, fr_of(f.anchored.at("bonus")), selected, paid);
    js::Value adjusted = assemble_update(*f.joint, *f.cp.prepared, f.author, f.proofs, f.anchored.at("marked"), fr_of(tally.at("above_existing_credit")));
    Q previous_level = fr_of(f.full.at("global").at("assembly").at("L")), current = fr_of(adjusted.at("global").at("assembly").at("L"));
    require_v(current < previous_level && fr_of(adjusted.at("global").at("M27_a23")) == fr_of(f.full.at("global").at("M27_a23")), "no joint global gain with same a23 proof");
    Arb difference = density(previous_level) - density(current);
    require_v(difference > 0, "no outward gain against the full 5691 parent");
    js::Value r = js::Value::object();
    r.set("tally", tally);
    for (size_t i = 0; i < adjusted.keys.size(); i++) r.set(adjusted.keys[i], adjusted.vals[i]);
    r.set("gain_vs_full_1", dbracket_json(decimal_bracket(difference, 30)));
    r.set("full_1_density_interval", f.full.at("new_density_interval"));
    return r;
}

}  // namespace

// ---------------------------------------------------------------- fund_joint.contact_cases
std::vector<Case> contact_cases(Model& model, const Floors& floors, const std::array<Q, 3>& factors, js::Value& drops, bool refined) {
    require_v(factors == std::array<Q, 3>{Q(0), Q(1, 23), Q(1, 23)}, "marked contact split needs the verified 001 shares");
    const auto& all_splits = contact_splits_refined();
    const std::vector<std::pair<Q, Q>> splits = refined ? all_splits : std::vector<std::pair<Q, Q>>(all_splits.begin() + 4, all_splits.end());
    Domain root = triple_domain(model, MIXED_KEY);
    root[0].first = Q(0);
    const Q rmin = model.lo(0), rmax = model.hi(0);
    const std::pair<Q, Q> wide = {model.lo(1), model.hi(1)};
    std::vector<Case> rows;
    drops = js::Value::array();
    size_t terms = 0;
    for (unsigned mask = 0; mask < 8; mask++) {
        bool zero[3] = {(mask & 4u) != 0, (mask & 2u) != 0, (mask & 1u) != 0};
        Domain panes;
        std::vector<int> low, high;
        for (size_t axis = 0; axis < 3; axis++) {
            panes.push_back(zero[axis] ? std::make_pair(root[axis].first, ZERO_TOP) : std::make_pair(ZERO_TOP, root[axis].second));
            (zero[axis] ? low : high).push_back((int)axis);
        }
        if (mask != 3u) {
            Case c;
            c.domain = panes;
            c.kept = high;
            c.corners = specialized(model, floors, MIXED_KEY, low, panes, &factors);
            terms += c.corners.corners.size();
            rows.push_back(std::move(c));
            continue;
        }
        std::vector<Q> cuts = {ZERO_TOP};
        for (const auto& s : splits) cuts.push_back(s.first);
        cuts.push_back(panes[0].second);
        bool ordered = true;
        for (size_t i = 0; i + 1 < cuts.size(); i++) ordered = ordered && cuts[i] < cuts[i + 1];
        require_v(ordered, "wrong 00 angle partition");
        require_v(Q(4) + rmin * rmin > rmax * rmax, "near-near contact top need not increase");
        for (size_t b = 0; b + 1 < cuts.size(); b++) {
            std::pair<Q, Q> band = {cuts[b], cuts[b + 1]};
            Domain domain = {band, panes[1], panes[2]};
            if (b == 0) {
                Case c;
                c.domain = domain;
                c.kept = high;
                c.corners = specialized(model, floors, MIXED_KEY, low, domain, &factors);
                terms += c.corners.corners.size();
                rows.push_back(std::move(c));
                continue;
            }
            const Q& divider = splits[b - 1].second;
            require_v(rmin < divider && divider < rmax && typed::tau(divider, divider) < band.first, "illegal drop of a 00 radial box");
            std::array<std::pair<Q, Q>, 2> ranges = {std::make_pair(rmin, divider), std::make_pair(divider, rmax)};
            js::Value drop = js::Value::object();
            drop.set("angle_band", jpair(band.first, band.second));
            drop.set("two_low_top", jq(typed::tau(divider, divider)));
            drop.set("divider", jq(divider));
            drops.push(drop);
            for (const auto& fs : std::vector<std::pair<int, int>>{{0, 1}, {1, 0}, {1, 1}}) {
                Domain radii = {ranges[(size_t)fs.first], ranges[(size_t)fs.second], wide};
                Case c;
                c.domain = domain;
                c.kept = high;
                c.corners = specialized(model, floors, MIXED_KEY, low, domain, &factors, &radii);
                terms += c.corners.corners.size();
                rows.push_back(std::move(c));
            }
        }
    }
    require_v(rows.size() == 8 + 3 * splits.size() && drops.size() == splits.size() && terms == 34 + 24 * splits.size(), "incomplete 001 contact masks or radial corners");
    return rows;
}

js::Value prove_layer(Prepared& prepared, const Tables& tables, const std::vector<Case>& cases, int marked, const Q& paid, const Q& extra) {
    Model& model = *prepared.model;
    require_v(Q(0) < extra && extra < Q(1, 100000) && paid > prepared.base.at(NEAR_KEY), "invalid layer above-paid premium");
    std::vector<FailedBox> failed;
    js::Value info = js::Value::object();
    info.set("key", jkey(NEAR_KEY));
    info.set("marked", jint(marked));
    info.set("paid", jq(paid));
    info.set("extra", jq(extra));
    js::Value result;
    try {
        result = prove(model, prepared.floors, NEAR_KEY, tables, paid + extra, cases, &failed, &prepared.weights.at(NEAR_KEY));
    } catch (const typed::Reject& error) {
        js::Value r = info;
        r.set("status", js::Value::str("UNRESOLVED"));
        r.set("reason", js::Value::str(error.what()));
        js::Value fb = js::Value::array();
        for (const FailedBox& box : failed) {
            js::Value b = js::Value::array();
            for (const auto& p : box) b.push(jpair(p.first, p.second));
            fb.push(b);
        }
        r.set("failed_boxes", fb);
        return r;
    }
    require_v(result.at("coverage").size() == 45 && result.at("multiplicity").as_i64() == comb_long(22, 3), "bad layer coverage");
    js::Value r = info;
    r.set("status", js::Value::str("PASS"));
    r.set("proof", result);
    return r;
}

js::Value contact_witness(Prepared& prepared) {
    Model& model = *prepared.model;
    js::Value saved = checked("joint-5669/limit-price-2", "price.json").at("witnesses").at("(0, 0, 1)").at("best");
    auto point = [](const js::Value& v) {
        if (!v.is_array() || v.size() != 3) throw py::ValueError("expected three coordinates");
        return Pt3{fr_of(v.arr[0]), fr_of(v.arr[1]), fr_of(v.arr[2])};
    };
    Pt3 angles = point(saved.at("angles")), radii = point(saved.at("radii"));
    js::Value row = exact_row(model, prepared.floors, MIXED_KEY, angles, radii, "5669 simultaneous exact contacts");
    const js::Value& slacks = row.at("contact_slacks");
    require_v(angles[0] >= Q(0) && fr_of(slacks.arr[1]) == Q(0) && fr_of(slacks.arr[2]) == Q(0), "wrong marked simultaneous-contact point");
    Q upper = row_evaluate(row, SHARES) - prepared.base.at(MIXED_KEY);
    require_v(upper == fr_of(saved.at("premium_upper")), "exact marked upper changed");
    row.set("premium_upper", jq(upper));
    return row;
}

std::string contacts_run(const std::string& output) {
    Followup f = prepare_followup(true);
    Prepared& prepared = *f.cp.prepared;
    Model& model = *prepared.model;
    Q paid = fr_of(f.proofs.arr.at(1).at("base_floor")) + fr_of(f.proofs.arr.at(1).at("bonus"));
    js::Value prices = layer_price(prepared, paid);
    js::Value prior = checked("contact-5691/after-3");
    require_v(eq_str(prior.at("status"), "LOCAL PASS") && js::equal(prior.at("prices"), prices), "wrong selected followup");
    const js::Value& slabs = prior.at("slabs");
    Tables tables = overlay(f.cp.tables, load_extras(model, prepared.floors, slabs, true, TILING));
    js::Value rows = js::Value::array();
    for (const js::Value& old_row : prior.at("layers").arr) {
        const js::Value& mk = old_row.at("marked");
        if (!mk.is_int()) throw py::TypeError("marked is not an integer");
        int marked = (int)mk.as_i64();
        std::vector<Case> cases = cases_for(prepared, marked);
        Q low = fr_of(old_row.at("extra"));
        js::Value best = prove_layer(prepared, tables, cases, marked, paid, low);
        require_v(eq_str(best.at("status"), "PASS") && js::equal(best, old_row), "lost an established layer");
        rows.push(best);
    }
    js::Value outcome = verify_assembled(f, rows);
    bool same = true;
    for (size_t i = 0; i < outcome.keys.size(); i++) {
        const js::Value* want = prior.get(outcome.keys[i]);
        same = same && want && js::equal(outcome.vals[i], *want);
    }
    require_v(same, "high-precision full assembly changed");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("PASS"));
    out.set("slabs", slabs);
    out.set("layers", rows);
    out.set("trials", js::Value::array());
    out.set("prices", prices);
    out.set("slab_trials", js::Value::array());
    out.set("anchor_001", f.anchored);
    for (size_t i = 0; i < outcome.keys.size(); i++) out.set(outcome.keys[i], outcome.vals[i]);
    save_result(output, "result.json", out);
    return "D4 MARKS REPLAY: PASS < " + outcome.at("global").at("strict_15dp").as_str();
}

}  // namespace d4s
