// Port of work/active/g-aa0defb93b9f/d4/cc27-mid/schur/fixed-receipt-5491/fixed_bounds.py (all functions the
// step 26 processes execute: dot, saved_pair_floor, derivative, cap_derivative, certify_endpoint,
// radial_features, radial_corner, split_bounds, typed_corner). subset_price is not executed by step 26.
#include <array>
#include <cmath>
#include <limits>
#include <set>
#include <tuple>

#include "d4common.hpp"
#include "exact.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "slack.hpp"
#include "typed.hpp"

namespace d4s {

namespace os = d4::os;
namespace exact = d4::exact;

const Q MID = Q::parse("2.41");
const Q WIDE_MID = Q::parse("2.13");
namespace {
const Q RSQ(3, 2);

Q qmax(const std::vector<Q>& v) {
    if (v.empty()) throw py::ValueError("max() arg is an empty sequence");
    Q m = v[0];
    for (size_t i = 1; i < v.size(); i++)
        if (v[i] > m) m = v[i];
    return m;
}
Q qmin(const std::vector<Q>& v) {
    if (v.empty()) throw py::ValueError("min() arg is an empty sequence");
    Q m = v[0];
    for (size_t i = 1; i < v.size(); i++)
        if (v[i] < m) m = v[i];
    return m;
}
js::Value jstr(const Q& q) { return js::Value::str(q.str()); }
js::Value jint(long long x) { return js::Value::integer(x); }
}  // namespace

Q dot(const std::vector<Q>& first, const std::vector<Q>& second) {
    if (first.size() != second.size()) throw py::ValueError("zip() argument 2 is " + std::string(second.size() < first.size() ? "shorter" : "longer") + " than argument 1");
    Q total(0);
    for (size_t i = 0; i < first.size(); i++) total += first[i] * second[i];
    return total;
}

// "Outward bound from the maximum rounded closure difference in a sealed PASS."
Q saved_pair_floor(const js::Value& stats, bool typed) {
    bool ok = stats.is_object();
    if (ok)
        for (const char* key : {"closed", "grad_closed", "dropped", "arb_calls"}) {
            const js::Value* v = stats.get(key);
            // type(stats.get(key)) is int and stats[key] >= 0
            if (!(v && v->is_int() && d4::fraction_of_int(*v) >= Q(0))) ok = false;
        }
    require_t(ok, "invalid saved pair statistics");
    Q closed = d4::fraction_of_int(stats.at("closed")), grad = d4::fraction_of_int(stats.at("grad_closed"));
    require_t(closed > Q(0) && grad <= closed, "invalid closing coverage counts");
    if (typed) {
        const js::Value* boxes = stats.get("boxes");
        Q want = Q(2) * (closed + d4::fraction_of_int(stats.at("dropped"))) - Q(1);
        require_t(boxes && boxes->is_int() && d4::fraction_of_int(*boxes) == want, "typed closure tree count does not balance");
    }
    const js::Value* value = stats.get("worst_margin");
    // sys.float_info.radix == 2 and mant_dig == 53 hold for binary64
    bool good = value && value->is_float() && py::isfinite(value->f) && value->f <= 0;
    require_t(good, "invalid sealed closure margin");
    double up = py::nextafter(value->f, std::numeric_limits<double>::infinity());
    Q r = -Q::from_double(up);
    return r > Q(0) ? r : Q(0);
}

Poly derivative(const Poly& poly) {
    Poly out;
    for (size_t index = 1; index < poly.size(); index++) out.push_back(Q((long)index) * poly[index]);
    if (out.empty()) out.push_back(Q(0));
    return out;
}

Arb cap_derivative(const Q& radius) {
    Q remaining = RSQ - radius.pow(2) / Q(4);
    if (remaining <= Q(0)) return os::arb_from_fr(Q(0));
    Arb ball = os::arb_from_fr(remaining);
    return (-2L) * os::PI_ARB() * ball * ball.sqrt() / 3L;
}

js::Value certify_endpoint(const Poly& poly, const Q& alpha, const Q& lo, const Q& hi, const std::string& side, int max_depth) {
    require_t(Q(0) <= alpha && alpha <= Q(1) && Q(2) <= lo && lo < hi && (side == "left" || side == "right"), "wrong endpoint check domain");
    Arb scale = os::arb_from_fr(alpha);
    const Q& radius = side == "left" ? lo : hi;
    Arb target = scale * os::S_arb(radius) + os::arb_from_fr(evaluate(poly, radius));
    Poly slope = derivative(poly);
    struct Box {
        Q left, right;
        int depth;
    };
    std::vector<Box> stack;
    stack.push_back({lo, hi, 0});
    long checked = 0, monotone = 0;
    while (!stack.empty()) {
        Box box = stack.back();
        stack.pop_back();
        checked++;
        require_t(checked <= 4096, "endpoint check exceeded its box budget");
        if (box.left == radius) {
            Arb top = os::arb_from_fr(qmax(os::poly_reparam_bernstein(slope, box.left, box.right))) + scale * cap_derivative(box.right);
            if (top <= 0L) {
                monotone++;
                continue;
            }
        }
        if (box.right == radius) {
            Arb bottom = os::arb_from_fr(qmin(os::poly_reparam_bernstein(slope, box.left, box.right))) + scale * cap_derivative(box.left);
            if (bottom >= 0L) {
                monotone++;
                continue;
            }
        }
        Arb upper = scale * os::S_arb(box.left) + os::arb_from_fr(qmax(os::poly_reparam_bernstein(poly, box.left, box.right)));
        if (upper <= target) continue;
        require_t(box.depth < max_depth, "cannot certify the " + side + " endpoint on [" + lo.str() + ", " + hi.str() + "]");
        Q midpoint = (box.left + box.right) / Q(2);
        stack.push_back({box.left, midpoint, box.depth + 1});
        stack.push_back({midpoint, box.right, box.depth + 1});
    }
    js::Value out = js::Value::object();
    js::Value interval = js::Value::array();
    interval.push(jstr(lo));
    interval.push(jstr(hi));
    out.set("interval", interval);
    out.set("endpoint", jstr(radius));
    out.set("boxes", jint(checked));
    out.set("monotone_endpoint_boxes", jint(monotone));
    return out;
}

std::pair<std::vector<Poly>, Poly> radial_features(const js::Value& candidate) {
    const js::Value &angular = candidate.at("D"), &radial = candidate.at("r");
    require_t(angular.is_int() && radial.is_int() && Q(0) <= d4::fraction_of_int(angular) && d4::fraction_of_int(angular) <= Q(40) &&
                  Q(0) <= d4::fraction_of_int(radial) && d4::fraction_of_int(radial) <= Q(40),
              "bad CC degrees");
    long D = angular.as_i64(), r = radial.as_i64();
    long width = r + 1;
    Q dmax = d4::parse_exact_rational(candidate.at("dmax"), "dmax");
    require_t(Q(2) < dmax && dmax.pow(2) < Q(8), "wrong feature scale");
    const js::Value& A = candidate.at("A");
    if (!A.is_array()) throw py::TypeError("object of type is not a list");
    bool shape = (long)A.arr.size() == D + 1;
    if (shape)
        for (const js::Value& matrix : A.arr) {
            if (!matrix.is_array()) throw py::TypeError("matrix is not a list");
            bool ok = (long)matrix.arr.size() == width;
            if (ok)
                for (const js::Value& row : matrix.arr) {
                    if (!row.is_array()) throw py::TypeError("row is not a list");
                    if ((long)row.arr.size() != width) ok = false;
                }
            if (!ok) shape = false;
            if (!shape) break;
        }
    require_t(shape, "wrong full CC matrix widths");
    std::vector<Matrix> matrices;
    for (const js::Value& matrix : A.arr) {
        Matrix m;
        for (const js::Value& row : matrix.arr) {
            std::vector<Q> rr;
            for (const js::Value& value : row.arr) rr.push_back(d4::parse_exact_rational(value, "A"));
            m.push_back(rr);
        }
        matrices.push_back(m);
    }
    std::vector<Q> vector;
    const js::Value& z = candidate.at("z");
    if (!z.is_array()) throw py::TypeError("z is not a list");
    for (const js::Value& value : z.arr) vector.push_back(d4::parse_exact_rational(value, "z"));
    require_t((long)vector.size() == width, "wrong CC linear width");
    std::vector<Poly> feature = os::cheb_T_series(-(Q(2) + dmax) / (dmax - Q(2)), Q(2) / (dmax - Q(2)), (int)r);
    return {feature, os::build_diag_poly_in_d(matrices, vector, (int)D, (int)r, dmax)};
}

namespace {
struct Cluster {
    long number;
    Q alpha, lo, hi;
    std::string side;
};
}  // namespace

std::pair<Arb, js::Value> radial_corner(int count, int wide_high, const Q& prefix, const Q& theta, const Kernel& kernel,
                                        const std::vector<Poly>& features, const Poly& poly, const std::vector<Panel>& panels, bool verify) {
    require_v((count == 22 || count == 23) && wide_high >= 0 && wide_high <= 25 - count && Q(0) < theta && theta < Q(1) && panels.size() == 2,
              "radial corner only covers two far points for the two named counts");
    const Q &near = std::get<1>(INTERVALS[0]), &compact = std::get<1>(INTERVALS[1]), &shell = std::get<0>(INTERVALS[2]);
    require_t(near < WIDE_MID && WIDE_MID < compact, "bad wide panel order");
    std::vector<Cluster> groups = {{count, theta, Q(2), near, "left"}, {25 - count - wide_high, theta, near, WIDE_MID, "left"},
                                 {wide_high, theta, WIDE_MID, compact, "right"}};
    for (const Panel& p : panels) {
        require_t(shell <= p.lo && p.lo < p.hi && p.hi <= std::get<1>(INTERVALS.back()) && (p.side == "left" || p.side == "right"), "bad outer panel");
        groups.push_back({1, Q(1), p.lo, p.hi, p.side});
    }
    std::vector<Q> corners;
    for (const Cluster& g : groups) corners.push_back(g.side == "left" ? g.lo : g.hi);
    std::vector<Q> moment;
    for (const Poly& feature : features) {
        Q total(0);
        for (size_t i = 0; i < groups.size(); i++) total += Q(groups[i].number) * evaluate(feature, corners[i]);
        moment.push_back(total);
    }
    std::vector<Q> transformed;
    for (const std::vector<Q>& row : kernel.matrix) transformed.push_back(dot(row, moment));
    Q square = (dot(moment, transformed) - Q(2) * dot(kernel.vector, moment) + kernel.offset) / Q(2);
    require_t(!moment.empty() && moment[0] == Q(27) && square >= Q(0), "wrong fixed moment or negative PSD remainder");
    Arb value = os::arb_from_fr((Q(1) - theta) * prefix + kernel.offset / Q(2) - square);
    for (size_t i = 0; i < groups.size(); i++)
        value += groups[i].number * (os::arb_from_fr(groups[i].alpha) * os::S_arb(corners[i]) + os::arb_from_fr(evaluate(poly, corners[i])));
    js::Value checks = js::Value::array();
    if (verify) {
        Poly adjusted = poly;
        for (size_t coordinate = 0; coordinate < features.size(); coordinate++)
            adjusted = os::poly_add(adjusted, features[coordinate], Q(1), kernel.vector[coordinate] - transformed[coordinate]);
        // dict.fromkeys(group[1:] for group in groups if group[0]): distinct (alpha, lo, hi, side) in first-seen order
        std::vector<Cluster> distinct;
        for (const Cluster& g : groups) {
            if (g.number == 0) continue;
            bool seen = false;
            for (const Cluster& h : distinct)
                if (h.alpha == g.alpha && h.lo == g.lo && h.hi == g.hi && h.side == g.side) seen = true;
            if (!seen) distinct.push_back(g);
        }
        for (const Cluster& g : distinct) checks.push(certify_endpoint(adjusted, g.alpha, g.lo, g.hi, g.side));
    }
    return {value, checks};
}

SplitDetails split_bounds(const std::vector<Q>& prefix, const Q& theta, const Kernel& kernel, const std::vector<Poly>& features,
                          const Poly& poly, const std::vector<Q>& charges, const Q& credit, const Q& pair_credit) {
    const Q shell = std::get<0>(INTERVALS.back()), dmax = std::get<1>(INTERVALS.back());
    Arb cap_shell = os::S_arb(shell), cap_mid = os::S_arb(MID);
    Panel low_panel{shell, MID, "left"};
    require_t(shell < MID && MID < Q::parse("2.44"), "bad panel order");

    auto mixed = [&](const Q& cut, bool verify) {
        std::vector<std::pair<Arb, js::Value>> results;
        for (int wide_high = 0; wide_high < 4; wide_high++)
            results.push_back(radial_corner(22, wide_high, prefix.at(22), theta, kernel, features, poly, {low_panel, Panel{MID, cut, "right"}}, verify));
        std::vector<std::pair<Arb, js::Value>> out;
        for (auto& r : results) out.push_back({r.first - os::arb_from_fr(pair_credit), r.second});
        return out;
    };
    auto mixed_worst = [&](const Q& cut) {
        std::vector<Q> ends;
        for (const auto& r : mixed(cut, false)) ends.push_back(endpoint(r.first, true));
        return qmax(ends);
    };
    auto high = [&](const Q& cut) { return os::arb_from_fr(prefix.at(22)) + cap_shell + os::S_arb(cut); };

    const Q grid(CUT_GRID);
    // left, right = int(Fr("2.44") * CUT_GRID), int(dmax * CUT_GRID)
    auto to_int = [&](const Q& x) -> long {
        Q t = x * grid;
        fmpz_t z;
        fmpz_init(z);
        fmpz_tdiv_q(z, fmpq_numref(t.v), fmpq_denref(t.v));
        long r = fmpz_get_si(z);
        fmpz_clear(z);
        return r;
    };
    long left = to_int(Q::parse("2.44")), right = to_int(dmax);
    require_t(Q(left, CUT_GRID) == Q::parse("2.44") && Q(right, CUT_GRID) == dmax &&
                  os::arb_from_fr(mixed_worst(Q(left, CUT_GRID))) < high(Q(left, CUT_GRID)) &&
                  os::arb_from_fr(mixed_worst(Q(right, CUT_GRID))) > high(Q(right, CUT_GRID)),
              "split endpoints do not bracket a crossing");
    long steps = 0;
    while (right - left > 1) {
        steps++;
        long probe = (left + right) / 2;
        Q cut(probe, CUT_GRID);
        Arb difference = os::arb_from_fr(mixed_worst(cut)) - high(cut);
        require_t(difference < 0L || difference > 0L, "unresolved crossing sign");
        if (difference < 0L) left = probe;
        else right = probe;
    }
    Q cut(left, CUT_GRID);
    require_t(MID < cut && cut < dmax && cut.pow(2) < Q(6), "bad physical cutoff");
    auto mixed_cases = mixed(cut, true);
    size_t worst = 0;
    {
        Q best = endpoint(mixed_cases[0].first, true);
        for (size_t i = 1; i < mixed_cases.size(); i++) {
            Q e = endpoint(mixed_cases[i].first, true);
            if (e > best) {
                best = e;
                worst = i;
            }
        }
    }
    Arb mid_score = mixed_cases[worst].first;
    Q scale(21, 20);
    require_t(Q(0) < scale * theta && scale * theta <= Q(1) && credit >= Q(0) && pair_credit >= Q(0), "invalid deletion/radial convex combination");
    Poly scaled_poly;
    for (const Q& c : poly) scaled_poly.push_back(scale * c);
    js::Value low_check = certify_endpoint(scaled_poly, Q(1), shell, MID, "left");
    Arb outer_value = cap_shell + os::arb_from_fr(evaluate(scaled_poly, shell));
    std::map<int, Arb> low_scores;
    for (int count : {22, 23})
        low_scores[count] = os::arb_from_fr((Q(1) - scale * theta) * prefix.at((size_t)count) +
                                            scale * (kernel.offset / Q(2) - credit - pair_credit + Q(count) * charges.at(0) + Q(25 - count) * charges.at(1))) +
                            2L * outer_value;
    Arb high_at_cut = high(cut);
    std::vector<std::pair<std::string, Arb>> panels22 = {{"both <= 2.41", low_scores.at(22)},
                                                         {"both >= 2.41", os::arb_from_fr(prefix.at(22)) + 2L * cap_mid},
                                                         {"straddle 2.41, larger <= cut", mid_score},
                                                         {"larger >= cut", high_at_cut}};
    std::vector<std::pair<std::string, Arb>> panels23 = {{"both <= 2.41", low_scores.at(23)},
                                                         {"larger >= 2.41", os::arb_from_fr(prefix.at(23)) + cap_shell + cap_mid}};
    SplitDetails result;
    js::Value caps_exact = js::Value::object();
    int idx = 0;
    for (const auto* cases : {&panels22, &panels23}) {
        int count = idx == 0 ? 22 : 23;
        idx++;
        js::Value row = js::Value::object();
        std::vector<Q> values;
        for (const auto& kv : *cases) {
            Q e = endpoint(kv.second, true);
            values.push_back(e);
            row.set(kv.first, jstr(e));
        }
        caps_exact.set(std::to_string(count), row);
        result.maxima[count] = qmax(values);
    }
    Q witness = qmin({endpoint(mid_score, false), endpoint(high_at_cut, false)});
    require_t(witness <= result.maxima.at(22), "lower witness exceeds computed 22 upper bound");
    result.witness = witness;
    js::Value d = js::Value::object();
    d.set("cut", jstr(cut));
    d.set("grid", jint(CUT_GRID));
    d.set("bisections", jint(steps));
    d.set("caps_exact", caps_exact);
    js::Value tuple = js::Value::object();
    js::Value outer = js::Value::array();
    outer.push(js::Value::str("2.3"));
    outer.push(jstr(cut));
    tuple.set("outer", outer);
    tuple.set("wide_hi", jint((long long)worst));
    d.set("mixed_tuple", tuple);
    d.set("mixed_witness_cap_lower", jstr(witness));
    d.set("both_low_scale", jstr(scale));
    js::Value ec = js::Value::object();
    ec.set("both low", low_check);
    js::Value mixed_checks = js::Value::array();
    for (const auto& m : mixed_cases) mixed_checks.push(m.second);
    ec.set("22 mixed", mixed_checks);
    d.set("endpoint_checks", ec);
    result.details = d;
    return result;
}

bool typed_corner(const js::Value& cert, int count, const js::Value& checks, bool pair_margin, TypedCorner& out) {
    require_t(count == 22 || count == 23, "nonintegral or ineligible G25w count");
    d4::typed::Loaded L = d4::typed::load(cert);
    const exact::ExactCert& model = L.ec;
    const Q &near = std::get<1>(INTERVALS[0]), &compact = std::get<1>(INTERVALS[1]);
    const js::Value& ks = cert.at("ks");
    long zeros = 0;
    for (const js::Value& k : ks.arr)
        if (js::equal(k, js::Value::integer(0))) zeros++;
    require_t(js::equal(cert.at("M"), js::Value::integer(25)) && js::equal(cert.at("q"), js::Value::integer(2)) &&
                  model.cls == std::vector<int>{0, 1} && model.lo == std::vector<Q>{Q(2), near} && model.hi == std::vector<Q>{near, compact} && zeros == 1,
              "wrong typed corner model");
    std::vector<long> counts = {count, 25 - count};
    std::vector<std::pair<std::array<int, 2>, long>> pair_mult;
    for (const auto& key : model.pairs) {
        long m = d4::typed::pair_count(counts, key[0], key[1]);
        if (m) pair_mult.push_back({key, m});
    }
    std::vector<std::pair<std::array<int, 3>, long>> triple_mult;
    for (const auto& key : model.triples) {
        long m = d4::typed::triple_count(counts, key[0], key[1], key[2]);
        if (m) triple_mult.push_back({key, m});
    }
    require_t(checks.is_object(), "missing typed coverage checks");
    auto text2 = [](const std::array<int, 2>& k) { return std::to_string(k[0]) + "," + std::to_string(k[1]); };
    auto text3 = [](const std::array<int, 3>& k) { return std::to_string(k[0]) + "," + std::to_string(k[1]) + "," + std::to_string(k[2]); };
    for (const auto& kv : pair_mult)
        if (!checks.contains(text2(kv.first))) return false;
    for (const auto& kv : triple_mult)
        if (!checks.contains(text3(kv.first))) return false;
    long pair_total = 0, triple_total = 0;
    bool included = true;
    for (const auto& kv : pair_mult) {
        pair_total += kv.second;
        if (!L.beta.count(kv.first)) included = false;
    }
    for (const auto& kv : triple_mult) {
        triple_total += kv.second;
        if (!L.kappa.count(kv.first)) included = false;
    }
    require_t(included && pair_total == 300 && triple_total == 2300, "incomplete typed incidence");
    Q angular_constant(0);
    {
        Q s(0);
        for (const auto& kv : pair_mult) s += Q(kv.second) * L.beta.at(kv.first);
        angular_constant = -s;
        Q t(0);
        for (const auto& kv : triple_mult) t += Q(kv.second) * L.kappa.at(kv.first);
        angular_constant += t;
    }
    Q pair_credit(0);
    if (pair_margin) {
        for (const auto& kv : pair_mult) pair_credit += Q(kv.second) * saved_pair_floor(checks.at(text2(kv.first)), true);
    }
    long zero_index = -1;
    for (size_t i = 0; i < ks.arr.size(); i++)
        if (js::equal(ks.arr[i], js::Value::integer(0))) {
            zero_index = (long)i;
            break;
        }
    const Matrix& zero = L.AR.at((size_t)zero_index);
    Matrix radial(4, std::vector<Q>(4));
    for (size_t row = 0; row < 4; row++)
        for (size_t col = 0; col < 4; col++) {
            Q total(0);
            for (const Matrix& block : L.AR) total += block.at(row).at(col);
            radial[row][col] = total;
        }
    std::vector<std::vector<Arb>> endpoint_weights;
    for (size_t index = 0; index < 2; index++) {
        size_t start = 2 * index;
        const Q& lam = L.lam.at(index);
        require_t(lam <= Q(1), "typed cap coefficient is negative");
        std::vector<Arb> values;
        const long sides[2] = {-1, 1};
        const Q radii[2] = {model.lo[index], model.hi[index]};
        for (int j = 0; j < 2; j++) {
            Q diag = radial[start][start] + Q(2) * Q(sides[j]) * radial[start][start + 1] + radial[start + 1][start + 1];
            values.push_back(os::arb_from_fr(Q(1) - lam) * os::S_arb(radii[j]) + os::arb_from_fr(lam) * os::S_arb(model.hi[index]) +
                             os::arb_from_fr(model.cc((int)index) + diag));
        }
        endpoint_weights.push_back(values);
    }
    Q best_upper;
    std::pair<long, long> best_ends{0, 0};
    bool have = false;
    Q best_lower;
    bool have_lower = false;
    Q both_low;
    long boxes = 0;
    for (long h0 = 0; h0 <= counts[0]; h0++)
        for (long h1 = 0; h1 <= counts[1]; h1++) {
            long ends[2] = {h0, h1};
            std::vector<Q> moment;
            for (int i = 0; i < 2; i++) {
                moment.push_back(Q(counts[i]));
                moment.push_back(Q(2 * ends[i] - counts[i]));
            }
            std::vector<Q> images;
            for (const std::vector<Q>& row : zero) images.push_back(dot(row, moment));
            Q square = dot(moment, images);
            require_t(square >= Q(0), "negative typed PSD contribution");
            Arb value = os::arb_from_fr(angular_constant - square - pair_credit);
            for (int i = 0; i < 2; i++) value += (counts[i] - ends[i]) * endpoint_weights[(size_t)i][0] + ends[i] * endpoint_weights[(size_t)i][1];
            Q up = endpoint(value, true), lowv = endpoint(value, false);
            boxes++;
            std::pair<long, long> key{h0, h1};
            if (!have || up > best_upper || (up == best_upper && key > best_ends)) {
                best_upper = up;
                best_ends = key;
                have = true;
            }
            if (!have_lower || lowv > best_lower) {
                best_lower = lowv;
                have_lower = true;
            }
            if (h0 == 0 && h1 == 0) both_low = lowv;
        }
    Q first = angular_constant + dot({Q(counts[0]), Q(counts[1])}, L.W);
    Q second(0);
    for (int i = 0; i < 2; i++) second += Q(counts[i]) * d4::typed::S_bounds(model.lo[(size_t)i]).second;
    out.upper = best_upper;
    out.lower = best_lower;
    out.old = first < second ? first : second;
    out.corner0 = best_ends.first;
    out.corner1 = best_ends.second;
    out.boxes = boxes;
    out.both_low_lower = both_low;
    out.pair_credit = pair_credit;
    return true;
}

}  // namespace d4s
