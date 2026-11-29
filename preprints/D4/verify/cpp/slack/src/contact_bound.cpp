// Port of schur/residual-5555/contact-5691/contact_bound.py (the functions the stages run: interval, lower_grid,
// upper_grid, evaluate_interval, tau_majorants, off_patch and the rest as they are needed).
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <algorithm>

#include "exact.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "stage_model.hpp"

namespace d4s {

namespace typed = d4::typed;
using py::Arb;

static const long SLOPE_GRID = 100000000L;   // 10**8

Arb interval(const Q& lo, const Q& hi) { return exact::arb_fr(lo).union_(exact::arb_fr(hi)); }

static Q grid(const Q& value, bool up) {
    fmpz_t n;
    fmpz_init(n);
    Q scaled = value * Q(SLOPE_GRID);
    if (up) fmpz_cdiv_q(n, fmpq_numref(scaled.v), fmpq_denref(scaled.v));
    else fmpz_fdiv_q(n, fmpq_numref(scaled.v), fmpq_denref(scaled.v));
    Q r = Q::from_fmpz(n) / Q(SLOPE_GRID);
    fmpz_clear(n);
    return r;
}
Q lower_grid(const Arb& value) { return grid(d4s::endpoint(value, false), false); }
Q upper_grid(const Arb& value) { return grid(d4s::endpoint(value, true), true); }

static Arb eval_rec(const std::vector<Q>& data, const std::vector<size_t>& shape, const std::vector<size_t>& stride, const std::vector<Arb>& vars, size_t depth,
                    size_t offset) {
    if (depth == shape.size()) return exact::arb_fr(data[offset]);
    Arb value = exact::arb_fr(Q(0));
    for (size_t i = shape[depth]; i-- > 0;) value = value * vars[depth] + eval_rec(data, shape, stride, vars, depth + 1, offset + i * stride[depth]);
    return value;
}

Arb evaluate_interval(const std::vector<Q>& data, const std::vector<size_t>& shape, const std::vector<Arb>& vars) {
    if (vars.size() != shape.size()) throw py::ValueError("evaluate_interval: wrong number of variables");
    std::vector<size_t> stride(shape.size(), 1);
    for (size_t d = shape.size(); d-- > 1;) stride[d - 1] = stride[d] * shape[d];
    return eval_rec(data, shape, stride, vars, 0, 0);
}

std::pair<Q, Q> tau_majorants(const std::pair<Q, Q>& near, const std::pair<Q, Q>& wide) {
    const Q &near_lo = near.first, &near_hi = near.second, &wide_lo = wide.first, &wide_hi = wide.second;
    Q mn = near_lo < wide_lo ? near_lo : wide_lo, mx = near_hi > wide_hi ? near_hi : wide_hi;
    require_v(mn > Q(0) && Q(4) + mn * mn > mx * mx, "contact derivative sign not checked");
    return {(near_hi * near_hi - wide_lo * wide_lo + Q(4)) / (Q(2) * near_lo * near_lo * wide_lo),
            (wide_hi * wide_hi - near_lo * near_lo + Q(4)) / (Q(2) * wide_lo * wide_lo * near_lo)};
}

js::Value off_patch(Model& model, const Key2& key, const std::pair<Q, Q>& stripe, const std::pair<Q, Q>& near, const std::pair<Q, Q>& wide,
                    const Q& pair_floor) {
    const Q &near_lo = near.first, &near_hi = near.second, &wide_lo = wide.first, &wide_hi = wide.second;
    require_v(model.lo(key[0]) <= near_lo && near_lo < near_hi && near_hi <= model.hi(key[0]) && model.lo(key[1]) <= wide_lo && wide_lo < wide_hi &&
                  wide_hi <= model.hi(key[1]) && Q(0) < stripe.first && stripe.first < stripe.second && stripe.second < typed::tau(near_hi, wide_hi),
              "invalid closed off-patch box");
    typed::PairRegion region;
    region.angle_low = stripe.first;
    region.has_high = true;
    region.high_is_min = false;
    region.angle_high = stripe.second;
    region.custom_box = true;
    region.near_lo = near_lo;
    region.near_hi = near_hi;
    region.wide_lo = wide_lo;
    region.wide_hi = wide_hi;
    typed::PairResult pr = typed::pair_check(model.ec(), model.L.AR, model.ks, model.q(), model.L.lam, model.M(), key, model.pair_old(key) + pair_floor, 40000, 80, &region);
    js::Value coverage = js::Value::object();
    coverage.set("boxes", jint(pr.boxes));
    coverage.set("closed", jint(pr.closed));
    coverage.set("grad_closed", jint(pr.grad_closed));
    coverage.set("dropped", jint(pr.dropped));
    coverage.set("arb_calls", jint(pr.arb_calls));
    coverage.set("worst_margin", js::Value::real(pr.worst_margin));
    saved_pair_floor(coverage, true);
    require_v(pr.boxes > 0 && pr.boxes <= 40000, "bad off-patch coverage");
    js::Value r = js::Value::object();
    r.set("near", jpair(near_lo, near_hi));
    r.set("wide", jpair(wide_lo, wide_hi));
    r.set("floor", jq(pair_floor));
    r.set("coverage", coverage);
    return r;
}

}  // namespace d4s
