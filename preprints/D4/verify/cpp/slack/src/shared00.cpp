// Port of schur/residual-5555/sign-5746/shared00.py: closes the all-positive 000 contact patch with one shared radial bound.
// Only the replay mode runs in step 26 (portable_shared00.py calls run(out, True)); the selection loop is not ported.
#include "shared00.hpp"

#include <algorithm>
#include <cmath>
#include <limits>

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
const Key2 PAIR = {0, 0};
const Q SHARE(1, 20), OFF_FLOOR(1, 1000000), WIDTH(1, 8192), ANGLE_WIDTH(1, 65536);

bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }

struct Slopes {
    Q lower, slow, fast;
};

Slopes pair_slopes(Model& model, const std::pair<Q, Q>& stripe, const std::pair<Q, Q>& radial) {
    auto grad = os::Pi_grad_bounds_arb(radial.first, radial.second, radial.first, radial.second, stripe.first, stripe.second);
    require_v(grad.has_value() && model.q() == 2 && model.M() == 25, "missing positive overlap slopes");
    typed::PairTensor tensor = model.pair_tensor(PAIR);
    const int q = tensor.q, na = tensor.na;
    Arb feature = interval(typed::tvar(model.lo(0), model.hi(0), radial.first), typed::tvar(model.lo(0), model.hi(0), radial.second));
    Arb angle = interval(stripe.first, stripe.second);
    std::vector<Q> d0, d1, d2;   // [entry[1] for entry in tensor], [[entry[0][1], entry[1][1]]...], index * entry for index >= 1
    for (int a = 0; a < na; a++)
        for (int j = 0; j < q; j++) d0.push_back(tensor.at(a, 1, j));
    for (int a = 0; a < na; a++)
        for (int i = 0; i < q; i++) d1.push_back(tensor.at(a, i, 1));
    for (int a = 1; a < na; a++)
        for (int i = 0; i < q; i++)
            for (int j = 0; j < q; j++) d2.push_back(Q(a) * tensor.at(a, i, j));
    Arb polys[2] = {evaluate_interval(d0, {(size_t)na, (size_t)q}, {angle, feature}), evaluate_interval(d1, {(size_t)na, (size_t)q}, {angle, feature})};
    Arb dp_angle = evaluate_interval(d2, {(size_t)(na - 1), (size_t)q, (size_t)q}, {angle, feature, feature});
    Arb radial_iv = interval(radial.first, radial.second);
    Arb norm = exact::arb_fr(Q(3, 2)) - pow(radial_iv / 2, 2);
    require_v(norm > 0, "cap derivative outside positive support");
    Arb cap = exact::arb_fr(model.lam(0) / Q(24)) * 2 * Arb::pi() * norm * norm.sqrt() / 3;
    Arb width = exact::arb_fr(model.hi(0) - model.lo(0));
    Q lower;
    for (size_t i = 0; i < 2; i++) {
        Q v = lower_grid(cap - (*grad)[1 + i] - 2 * polys[i] / width);
        if (i == 0 || v < lower) lower = v;
    }
    Arb angular = (*grad)[3] - dp_angle;
    Q slow = -upper_grid(angular), fast = -lower_grid(angular);
    require_v(Q(0) < slow && slow <= fast && lower > Q(0), "unresolved 00 residual derivative signs");
    return {lower, slow, fast};
}

struct Patch {
    js::Value json;
    std::pair<Q, Q> stripe;
    Q extra_lower;
};

Patch enclosure(Prepared& prepared, const Q& paid) {
    Model& model = *prepared.model;
    const Floors& floors = prepared.floors;
    const Q lower_radius = model.lo(0);
    std::pair<Q, Q> radial = {lower_radius, lower_radius + WIDTH};
    Q center = typed::tau(lower_radius, lower_radius);
    std::pair<Q, Q> stripe = {center - ANGLE_WIDTH, center + ANGLE_WIDTH};
    require_v(center == Q(1, 2) && radial.second < model.hi(0) && prepared.weights.at(NEAR_KEY) == std::array<Q, 3>{SHARE, SHARE, SHARE},
              "not the original paid 000 contact domain");
    Slopes s = pair_slopes(model, stripe, radial);
    auto tops = tau_majorants(radial, radial);
    Q tau_top = tops.first > tops.second ? tops.first : tops.second;
    Q cost = (s.slow < s.lower / tau_top - s.fast ? s.slow : s.lower / tau_top - s.fast) * SHARE;
    require_v(cost > Q(0), "no positive shared-radius contact debit");
    exact::Tensor3 tensor = model.ec().R_tensor(NEAR_KEY);
    const int n = tensor.n;
    Arb angle = interval(stripe.first, stripe.second);
    std::vector<Q> angular_upper;
    for (int axis = 0; axis < 3; axis++) {
        // derivative[idx_axis - 1] = idx_axis * plane, other axes in their original order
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
        Arb bound = evaluate_interval(data, shape, {angle, angle, angle});
        angular_upper.push_back(upper_grid(abs(bound)));
    }
    Q anchor = d4s::endpoint(pair_value(model, PAIR, {center, lower_radius, lower_radius}), false) - floors.pair.at(PAIR);
    Q max_upper = angular_upper[0], sum_upper = Q(0);
    for (const Q& v : angular_upper) {
        if (v > max_upper) max_upper = v;
        sum_upper += v;
    }
    require_v(max_upper <= cost && Q(0) < Q(3) * anchor && Q(3) * anchor < OFF_FLOOR && sum_upper * ANGLE_WIDTH <= (OFF_FLOOR - Q(3) * anchor) * SHARE,
              "triple derivative or radial complement exceeds debit");
    // complement(loaded, stripe, radial, floor)
    typed::PairTensor verify_pair = model.pair_tensor(PAIR);
    bool symmetric = true;
    for (int a = 0; a < verify_pair.na; a++) symmetric = symmetric && verify_pair.at(a, 0, 1) == verify_pair.at(a, 1, 0);
    require_v(symmetric, "symmetric radial complement not established");
    js::Value off = off_patch(model, PAIR, stripe, {radial.first, model.hi(0)}, {radial.second, model.hi(0)}, floors.pair.at(PAIR) + OFF_FLOOR);
    Q max_extra = model.triple_old(NEAR_KEY) - floors.triple.at(NEAR_KEY) - evaluate3(tensor, {center, center, center}) + Q(3) * SHARE * anchor - paid;
    Patch patch;
    patch.json = js::Value::object();
    patch.json.set("status", js::Value::str("PASS"));
    patch.json.set("stripe", jpair(stripe.first, stripe.second));
    patch.json.set("radial", jpair(radial.first, radial.second));
    patch.json.set("anchor_pair_excess", jq(anchor));
    patch.json.set("radial_derivative_lower", jq(s.lower));
    patch.json.set("angular_neg_derivative_bounds", jpair(s.slow, s.fast));
    patch.json.set("contact_upper_slope", jq(tau_top));
    patch.json.set("paid_angle_slope", jq(cost));
    js::Value au = js::Value::array();
    for (const Q& v : angular_upper) au.push(jq(v));
    patch.json.set("triple_angle_abs_upper", au);
    patch.json.set("off_patch", off);
    patch.json.set("patch_extra_lower", jq(max_extra));
    patch.stripe = stripe;
    patch.extra_lower = max_extra;
    return patch;
}

js::Value failed_json(const std::vector<FailedBox>& failed) {
    js::Value a = js::Value::array();
    for (const FailedBox& box : failed) {
        js::Value b = js::Value::array();
        for (const auto& p : box) b.push(jpair(p.first, p.second));
        a.push(b);
    }
    return a;
}

js::Value check_layer(Prepared& prepared, const Tables& tables, const std::vector<Case>& cases, const Patch& patch, const Q& paid, const Q& extra) {
    Model& model = *prepared.model;
    const std::array<Q, 3>& factors = prepared.weights.at(NEAR_KEY);
    require_v(Q(0) < extra && extra <= patch.extra_lower && factors == std::array<Q, 3>{SHARE, SHARE, SHARE}, "unproved three-mark contact target");
    const double left = patch.stripe.first.to_double(), right = patch.stripe.second.to_double();
    require_v(Q::from_double(left) == patch.stripe.first && Q::from_double(right) == patch.stripe.second, "non-dyadic contact patch");
    js::Value coverage = js::Value::array();
    std::vector<FailedBox> failed;
    js::Value meta = js::Value::object();
    meta.set("key", jkey(NEAR_KEY));
    meta.set("marked", jint(3));
    meta.set("paid", jq(paid));
    meta.set("extra", jq(extra));
    long total_boxes = 0, shared_boxes = 0;
    try {
        for (const Case& c : cases) {
            LocalThreshold lt = local_threshold(model, prepared.floors, NEAR_KEY, tables, paid + extra, c.kept, &factors);
            const bool enabled = c.kept == std::vector<int>{0, 1, 2};
            for (const auto& corner : c.corners.corners) {
                long used = 0;
                tcheck::OnBox original = lt.on_box;
                tcheck::OnBox match = [&original, enabled, left, right, &used](const std::vector<double>& lows, const std::vector<double>& highs, size_t n) {
                    std::vector<double> result = original(lows, highs, n);
                    if (enabled)
                        for (size_t i = 0; i < n; i++) {
                            bool inside = true;
                            for (size_t c3 = 0; c3 < 3; c3++) inside = inside && lows[i * 3 + c3] >= left && highs[i * 3 + c3] <= right;
                            if (inside) {
                                used++;
                                result[i] = std::numeric_limits<double>::infinity();
                            }
                        }
                    return result;
                };
                long boxes = run_t_checker(corner.second, c.corners.side, c.domain, lt.threshold, match, 240000, &failed);
                js::Value row = js::Value::object();
                row.set("retained_constant_edges", jlist(c.kept));
                row.set("radii_corner", corner.first);
                row.set("boxes", jint(boxes));
                row.set("shared00_boxes", jint(used));
                coverage.push(row);
                total_boxes += boxes;
                shared_boxes += used;
            }
        }
    } catch (const typed::Reject& error) {
        js::Value r = meta;
        r.set("status", js::Value::str("UNRESOLVED"));
        r.set("reason", js::Value::str(error.what()));
        r.set("failed_boxes", failed_json(failed));
        return r;
    }
    require_v(coverage.size() == 45 && shared_boxes > 0, "incomplete full-angle check or no use of contact patch");
    js::Value proof = js::Value::object();
    proof.set("status", js::Value::str("PASS"));
    proof.set("key", jkey(NEAR_KEY));
    proof.set("joint_gain", jq(paid + extra));
    proof.set("coverage", coverage);
    proof.set("boxes", jint(total_boxes));
    proof.set("multiplicity", jint(comb_long(22, 3)));
    js::Value r = meta;
    r.set("status", js::Value::str("PASS"));
    r.set("proof", proof);
    return r;
}

void check_selection(const js::Value& report, const js::Value& staged) {
    const js::Value* status = staged.get("status");
    bool ok = status && eq_str(*status, "LOCAL PASS");
    if (ok) {
        bool member = false;
        for (const js::Value& t : staged.at("trials").arr) member = member || js::equal(t, staged.at("layer"));
        ok = member;
    }
    require_v(ok, "not a successful shared-00 selection");
    std::vector<std::string> mismatches;
    std::vector<std::string> keys;
    for (size_t i = 0; i < staged.keys.size(); i++)
        if (staged.keys[i] != "status" && staged.keys[i] != "trials") keys.push_back(staged.keys[i]);
    for (const std::string& k : report.keys)
        if (std::find(keys.begin(), keys.end(), k) == keys.end()) keys.push_back(k);
    for (const std::string& k : keys) {
        const js::Value *e = nullptr, *a = report.get(k);
        if (k != "status" && k != "trials") e = staged.get(k);
        bool differ = (e == nullptr) != (a == nullptr) || (e && a && !js::equal(*e, *a));
        if (differ) mismatches.push_back(k);
    }
    std::sort(mismatches.begin(), mismatches.end());
    std::string list;
    for (size_t i = 0; i < mismatches.size(); i++) list += (i ? ", " : "") + js::py_repr_str(mismatches[i]);
    require_v(mismatches.empty(), "shared-00 global replay changed: [" + list + "]");
}

}  // namespace

std::string shared00_run(const std::string& output) {
    SignContext context = parent_context();
    Prepared& prepared = *context.prepared;
    const js::Value& parent = context.parent;
    js::Value baseline = checked("joint-5669/contact-next-1", "result.json");
    js::Value graph = checked("sign-5746/study-2", "result.json");
    require_v(eq_str(graph.at("status"), "PASS") && graph.at("tally").at("graph_optimal").is_bool() && graph.at("tally").at("graph_optimal").b,
              "no exact graph-only minimum");
    Model& model = *prepared.model;
    Tables tables = tables22(*context.joint, prepared, baseline.at("near_slabs"), baseline.at("mixed_slabs"), true);
    tables = overlay(tables, load_extras(model, prepared.floors, parent.at("slabs"), true, TILING));
    std::vector<Case> cases = cases_for(prepared, 3);
    Patch patch = enclosure(prepared, context.paid_total);
    js::Value legal = layer_price(prepared, context.paid_total).at("3");
    Q low = fr_of(parent.at("layers").arr.at(1).at("extra"));
    Q upper = fr_of(legal.at("upper_above_paid"));
    Q high = patch.extra_lower < upper ? patch.extra_lower : upper;
    require_v(Q(0) < low && low < high, "no contact headroom for the three-mark slice");
    js::Value staged = checked("sign-5746/contact-1", "result.json");
    js::Value chosen = check_layer(prepared, tables, cases, patch, context.paid_total, fr_of(staged.at("layer").at("extra")));
    require_v(eq_str(chosen.at("status"), "PASS") && js::equal(chosen, staged.at("layer")), "shared-00 proof changed");
    js::Value layers = js::Value::array();
    layers.push(parent.at("layers").arr.at(0));
    layers.push(chosen);
    js::Value updated = sign_passage(context, layers, true);
    require_v(eq_str(updated.at("status"), "PASS"), "updated assembly did not pass");
    updated.erase("status");
    py::Arb comparison = density(fr_of(graph.at("global").at("assembly").at("L"))) - density(fr_of(updated.at("global").at("assembly").at("L")));
    require_v(comparison > 0 && updated.at("tally").at("graph_optimal").is_bool() && updated.at("tally").at("graph_optimal").b,
              "no strict joint gain against graph-only improvement");
    js::Value report = updated;
    report.set("patch", patch.json);
    report.set("legal", legal);
    report.set("layer", chosen);
    report.set("gain_vs_exact_graph", dbracket_json(decimal_bracket(comparison, 30)));
    check_selection(report, staged);
    js::Value out = report;
    out.set("trials", js::Value::array());
    out.set("status", js::Value::str("PASS"));
    save_result(output, "result.json", out);
    return "D4 SHARED 00 REPLAY: PASS < " + report.at("global").at("strict_15dp").as_str();
}

}  // namespace d4s
