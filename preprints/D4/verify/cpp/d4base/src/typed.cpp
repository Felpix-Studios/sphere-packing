#include "typed.hpp"

#include <flint/fmpz.h>

#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <set>

#include "bern.hpp"
#include "d4common.hpp"
#include "d4main.hpp"
#include "geom.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "pynum.hpp"
#include "util.hpp"

namespace d4::typed {

namespace {

const double INF = std::numeric_limits<double>::infinity();
const double U53 = std::ldexp(1.0, -53);   // 2.0 ** -53

double nxt(double x) { return std::nextafter(x, INF); }

bool is_int(const js::Value& v) { return v.is_int(); }

// value of an int in [lo, hi]; false for non-ints and for ints outside the range (also beyond 64 bits)
bool int_in(const js::Value& v, long lo, long hi, long& out) {
    if (!v.is_int()) return false;
    try {
        out = (long)v.as_i64();
    } catch (const py::OverflowError&) {
        return false;
    }
    return lo <= out && out <= hi;
}

// repr() of a decoded JSON value, as Python prints the parsed object
std::string py_repr_value(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Null: return "None";
        case js::Kind::Bool: return v.b ? "True" : "False";
        case js::Kind::Int: return v.num;
        case js::Kind::Float: return py::float_repr(v.f);
        case js::Kind::Str: return d4::py_repr(v.s);
        case js::Kind::Array: {
            std::string s = "[";
            for (size_t i = 0; i < v.arr.size(); i++) s += (i ? ", " : "") + py_repr_value(v.arr[i]);
            return s + "]";
        }
        case js::Kind::Object: {
            std::string s = "{";
            for (size_t i = 0; i < v.keys.size(); i++) s += (i ? ", " : "") + d4::py_repr(v.keys[i]) + ": " + py_repr_value(v.vals[i]);
            return s + "}";
        }
    }
    return "";
}

template <size_t N>
std::string tuple_repr(const std::array<int, N>& key) {
    std::string s = "(";
    for (size_t i = 0; i < N; i++) s += (i ? ", " : "") + std::to_string(key[i]);
    if (N == 1) s += ",";
    return s + ")";
}

std::string tuple_repr_long(const std::vector<long>& v) {
    std::string s = "(";
    for (size_t i = 0; i < v.size(); i++) s += (i ? ", " : "") + std::to_string(v[i]);
    if (v.size() == 1) s += ",";
    return s + ")";
}

Q rational(const js::Value& x, const std::string& name) {
    need(is_int(x) || x.is_str(), name + ": expected an integer or a rational string");
    try {
        if (x.is_int()) return d4::fraction_of_int(x);
        return Q::parse(x.s);
    } catch (const py::ValueError&) {
        throw Reject(name + ": cannot parse " + (x.is_str() ? d4::py_repr(x.s) : x.num));
    } catch (const py::ZeroDivisionError&) {
        throw Reject(name + ": cannot parse " + (x.is_str() ? d4::py_repr(x.s) : x.num));
    }
}

void int_matrix(const js::Value& Mx, long rows, const std::string& name) {
    need(Mx.is_array() && (long)Mx.size() == rows && rows > 0, name + ": expected " + std::to_string(rows) + " rows");
    size_t width = Mx.arr[0].is_array() ? Mx.arr[0].size() : 0;
    need(width > 0, name + ": empty row");
    for (const js::Value& row : Mx.arr) {
        need(row.is_array() && row.size() == width, name + ": ragged rows");
        bool all_int = true;
        for (const js::Value& x : row.arr)
            if (!is_int(x)) all_int = false;
        need(all_int, name + ": factor entries must be integers");
    }
}

Matrix conv_matrix(const js::Value& Mx, long qe) {
    Q scale = Q(2).pow(qe);
    Matrix out;
    for (const js::Value& row : Mx.arr) {
        std::vector<Q> r;
        for (const js::Value& x : row.arr) r.push_back(d4::fraction_of_int(x) / scale);
        out.push_back(r);
    }
    return out;
}

// str.strip().isdigit() for ASCII; digits() returns false for anything else
bool strip_digits(const std::string& p, std::string& digits) {
    auto sp = [](unsigned char c) { return c == ' ' || (c >= 9 && c <= 13) || (c >= 0x1c && c <= 0x1f); };
    size_t i = 0, j = p.size();
    while (i < j && sp((unsigned char)p[i])) i++;
    while (j > i && sp((unsigned char)p[j - 1])) j--;
    if (i == j) return false;
    for (size_t k = i; k < j; k++)
        if (p[k] < '0' || p[k] > '9') return false;
    digits = p.substr(i, j - i);
    return true;
}

// index from decimal digits; anything that cannot be below T is reported as T (out of range)
int small_index(const std::string& digits, int T) {
    size_t i = 0;
    while (i + 1 < digits.size() && digits[i] == '0') i++;
    if (digits.size() - i > 6) return T;
    int v = std::stoi(digits.substr(i));
    return v;
}

template <size_t N>
std::map<std::array<int, N>, Q> keyed(const js::Value& d, int T, const std::string& name) {
    std::map<std::array<int, N>, Q> out;
    for (size_t idx = 0; idx < d.keys.size(); idx++) {
        const std::string& k = d.keys[idx];
        std::vector<std::string> parts;
        size_t start = 0;
        while (true) {
            size_t c = k.find(',', start);
            if (c == std::string::npos) { parts.push_back(k.substr(start)); break; }
            parts.push_back(k.substr(start, c - start));
            start = c + 1;
        }
        std::vector<std::string> digits(parts.size());
        bool ok = parts.size() == N;
        for (size_t i = 0; ok && i < parts.size(); i++) ok = strip_digits(parts[i], digits[i]);
        need(ok, name + ": bad key " + d4::py_repr(k));
        std::array<int, N> key{};
        for (size_t i = 0; i < N; i++) key[i] = small_index(digits[i], T);
        bool good = true;
        for (size_t i = 0; i < N; i++)
            if (!(0 <= key[i] && key[i] < T)) good = false;
        for (size_t i = 1; i < N; i++)
            if (key[i - 1] > key[i]) good = false;      // list(key) == sorted(key)
        if (out.count(key)) good = false;
        need(good, name + ": bad key " + d4::py_repr(k));
        out.emplace(key, rational(d.vals[idx], name + "[" + k + "]"));
    }
    return out;
}

}  // namespace

void need(bool cond, const std::string& msg) {
    if (!cond) throw Reject(msg);
}

long pair_count(const std::vector<long>& n, int s, int t) {
    return s == t ? n[(size_t)s] * (n[(size_t)s] - 1) / 2 : n[(size_t)s] * n[(size_t)t];
}

long triple_count(const std::vector<long>& n, int s1, int s2, int s3) {
    auto at = [&](int i) { return n[(size_t)i]; };
    if (s1 == s2 && s2 == s3) return at(s1) * (at(s1) - 1) * (at(s1) - 2) / 6;
    if (s1 == s2) return at(s1) * (at(s1) - 1) / 2 * at(s3);
    if (s2 == s3) return at(s1) * (at(s2) * (at(s2) - 1) / 2);
    return at(s1) * at(s2) * at(s3);
}

double float_up(const Q& x) {
    double f = x.to_double();
    return Q::from_double(f) < x ? nxt(f) : f;
}

double float_down(const Q& x) {
    double f = x.to_double();
    return Q::from_double(f) > x ? std::nextafter(f, -INF) : f;
}

// ---------------------------------------------------------------- loading and validation
Loaded load(const js::Value& data) {
    need(data.is_object(), "certificate is not an object");
    static const js::Value null_value;
    auto get = [&](const std::string& k) -> const js::Value& {
        const js::Value* v = data.get(k);
        return v ? *v : null_value;
    };
    for (const char* key : {"lo", "hi", "cls", "lam", "L", "LR", "ks"}) need(get(key).is_array(), std::string(key) + " must be a list");
    size_t T = get("lo").size();
    need(T >= 1 && get("hi").size() == T && get("cls").size() == T && get("lam").size() == T, "lo, hi, cls, lam differ in length");
    long deg = 0, qe = 0, M = 0;
    need(int_in(get("deg"), 0, 12, deg), "deg must be an integer in [0, 12]");
    need(is_int(get("q")) && get("q").num == "2", "q must be 2");
    need(int_in(get("qexp"), 0, 200, qe), "qexp must be an integer in [0, 200]");
    need(int_in(get("M"), 2, 100, M), "M must be an integer in [2, 100]");
    const long q = 2;
    std::vector<Q> lo, hi;
    for (const js::Value& x : get("lo").arr) lo.push_back(rational(x, "lo"));
    for (const js::Value& x : get("hi").arr) hi.push_back(rational(x, "hi"));
    for (size_t s = 0; s < T; s++)
        need(Q(2) <= lo[s] && lo[s] < hi[s] && hi[s] * hi[s] < Q(6), "type " + std::to_string(s) + ": need 2 <= lo < hi and hi^2 < 6");
    // cls: nonnegative integers, with values exactly 0..C-1 (set(cls) == set(range(max(cls) + 1)))
    std::vector<int> cls;
    {
        std::vector<long> vals;
        bool huge = false;
        for (const js::Value& c : get("cls").arr) {
            need(is_int(c) && c.num[0] != '-', "cls must hold nonnegative integers");
            long v = 0;
            if (int_in(c, 0, std::numeric_limits<long>::max(), v)) vals.push_back(v);
            else huge = true;                 // beyond 64 bits: more classes than types, so not 0..C-1
        }
        bool ok = !huge;
        if (ok) {
            std::set<long> have(vals.begin(), vals.end());
            long C = *std::max_element(vals.begin(), vals.end()) + 1;
            ok = (long)have.size() == C;      // all values are in 0..C-1, so equal sizes mean equal sets
        }
        need(ok, "classes must be 0..C-1 with none empty");
        for (long v : vals) cls.push_back((int)v);
    }
    const long C = (long)*std::max_element(cls.begin(), cls.end()) + 1;
    std::vector<Q> lam;
    for (const js::Value& x : get("lam").arr) lam.push_back(rational(x, "lam"));
    {
        bool ok = true;
        for (const Q& l : lam) if (l > Q(1)) ok = false;
        need(ok, "lam_s > 1 is not allowed (the proposition needs 1 - lam_s >= 0)");
    }
    std::vector<long> ks;
    {
        const js::Value& kv = get("ks");
        bool ok = true;
        std::set<long> seen;
        for (const js::Value& k : kv.arr) {
            long v = 0;
            if (!int_in(k, 0, 40, v)) { ok = false; continue; }
            ks.push_back(v);
            seen.insert(v);
        }
        need(ok && seen.size() == kv.arr.size(), "ks must be distinct integers in [0, 40]");
    }
    need((long)get("L").size() == C, "L must have one list per class");
    for (long c = 0; c < C; c++) {
        const js::Value& Lc = get("L").arr[(size_t)c];
        need(Lc.is_array() && (long)Lc.size() == deg + 1, "L[" + std::to_string(c) + "] must have deg+1 matrices");
        for (long k = 0; k <= deg; k++)
            int_matrix(Lc.arr[(size_t)k], C * (deg - k + 1), "L[" + std::to_string(c) + "][" + std::to_string(k) + "]");
    }
    need(get("LR").size() == ks.size(), "LR must have one matrix per entry of ks");
    for (size_t i = 0; i < ks.size(); i++) int_matrix(get("LR").arr[i], (long)T * q, "LR[" + std::to_string(i) + "]");

    std::vector<std::vector<Matrix>> Lall;
    for (long c = 0; c < C; c++) {
        std::vector<Matrix> row;
        for (long k = 0; k <= deg; k++) row.push_back(conv_matrix(get("L").arr[(size_t)c].arr[(size_t)k], qe));
        Lall.push_back(row);
    }
    ExactCert ec(lo, hi, cls, (int)deg, Lall);
    std::vector<Matrix> AR;
    for (size_t i = 0; i < ks.size(); i++) AR.push_back(exact::gram(conv_matrix(get("LR").arr[i], qe)));

    const js::Value& cst = get("constants");
    need(cst.is_object(), "constants missing");
    const js::Value* Wv = cst.get("W");
    need(Wv && Wv->is_array() && Wv->size() == T, "constants.W must have one entry per type");
    std::vector<Q> W;
    for (const js::Value& x : Wv->arr) W.push_back(rational(x, "W"));
    const js::Value* bv = cst.get("beta");
    const js::Value* kv = cst.get("kappa");
    need(bv && bv->is_object() && kv && kv->is_object(), "constants.beta and constants.kappa must be objects");
    auto beta = keyed<2>(*bv, (int)T, "beta");
    auto kappa = keyed<3>(*kv, (int)T, "kappa");
    return Loaded{std::move(ec), std::move(AR), std::move(lam), std::move(W), std::move(beta), std::move(kappa)};
}

// ---------------------------------------------------------------- exact polynomial pieces
static Poly gk_mono(long k) { return k == 0 ? Poly{Q(1)} : exact::gegen_mono((int)k); }

PairTensor pair_tensor(ExactCert& ec, const std::vector<Matrix>& AR, const std::vector<long>& ks, int q,
                       const std::array<int, 2>& key) {
    int s = key[0], t = key[1];
    Poly Hg = ec.H_poly(key);
    long kmax = ks.empty() ? 0 : *std::max_element(ks.begin(), ks.end()) + 1;
    int na = (int)std::max<long>((long)Hg.size(), ks.empty() ? 1 : kmax);
    PairTensor C;
    C.na = na;
    C.q = q;
    C.c.assign((size_t)na * (size_t)q * (size_t)q, Q(0));
    for (size_t a = 0; a < Hg.size(); a++) C.at((int)a, 0, 0) += Hg[a];
    for (size_t idx = 0; idx < ks.size(); idx++) {
        Poly g = gk_mono(ks[idx]);
        const Matrix& Ak = AR[idx];
        for (int i = 0; i < q; i++)
            for (int j = 0; j < q; j++) {
                Q coef = Q(2) * Ak[(size_t)(s * q + i)][(size_t)(t * q + j)];
                if (!coef.is_zero())
                    for (size_t a = 0; a < g.size(); a++) C.at((int)a, i, j) += coef * g[a];
            }
    }
    return C;
}

Q tvar(const Q& lo, const Q& hi, const Q& d) { return (Q(2) * d - lo - hi) / (hi - lo); }

Q tau(const Q& d, const Q& e) { return (d * d + e * e - Q(4)) / (Q(2) * d * e); }

namespace {
std::map<Q, std::pair<Q, Q>>& sc_cache() {
    static std::map<Q, std::pair<Q, Q>> c;
    return c;
}
}  // namespace

std::pair<Q, Q> S_bounds(const Q& d) {
    auto& c = sc_cache();
    auto it = c.find(d);
    if (it == c.end()) {
        py::Arb ball = exact::S_arb(d);
        it = c.emplace(d, std::make_pair(exact::lower(ball), exact::upper(ball))).first;
    }
    return it->second;
}

double pi_lower_float(const Q& d, const Q& e, const Q& u) {
    if (u <= Q(-1)) return 0.0;
    py::Arb v;
    try {
        v = exact::Pi_arb(d / Q(2), e / Q(2), u);
    } catch (const py::ValueError&) {
        return 0.0;
    }
    return d4::pymax(0.0, os::arb_lower_float(v));
}

// ---------------------------------------------------------------- weights: exact 1D check
long weight_check(ExactCert& ec, const std::vector<Matrix>& AR, const std::vector<long>& ks, int q,
                  const std::vector<Q>& lam, int s, const Q& W, int max_depth) {
    const Q lo = ec.lo[(size_t)s], hi = ec.hi[(size_t)s];
    Q cc = ec.cc(ec.cls[(size_t)s]);
    Poly poly((size_t)(2 * q - 1), Q(0));
    for (int a = 0; a < q; a++)
        for (int b = 0; b < q; b++) {
            Q sum(0);
            for (size_t i = 0; i < ks.size(); i++) sum += AR[i][(size_t)(s * q + a)][(size_t)(s * q + b)];
            poly[(size_t)(a + b)] += sum;
        }
    Q L = lam[(size_t)s];
    auto shi = S_bounds(hi);
    Q lam_S_hi = L * (L >= Q(0) ? shi.second : shi.first);     // upper bound of lam S(hi)
    struct Item { Q d0, d1; int depth; };
    std::vector<Item> stack{{lo, hi, 0}};
    long n = 0;
    while (!stack.empty()) {
        Item it = std::move(stack.back());
        stack.pop_back();
        n++;
        std::vector<Q> bc = poly.size() > 1 ? exact::bern_coeffs_1d(poly, tvar(lo, hi, it.d0), tvar(lo, hi, it.d1)) : std::vector<Q>{poly[0]};
        Q mx = bc[0];
        for (const Q& x : bc) if (x > mx) mx = x;
        if ((Q(1) - L) * S_bounds(it.d0).second + lam_S_hi + cc + mx <= W) continue;
        need(it.depth < max_depth, "weight W[" + std::to_string(s) + "] is too small near d = " + py::format_f(it.d0.to_double(), 9));
        Q m = (it.d0 + it.d1) / Q(2);
        stack.push_back({m, it.d1, it.depth + 1});
        stack.push_back({it.d0, m, it.depth + 1});
    }
    return n;
}

// ---------------------------------------------------------------- pairs: 3D branch and bound
namespace {

double tensor_maxabs(const py::T3& B) {
    double m = std::fabs(B.a[0]);
    for (double x : B.a)
        if (std::fabs(x) > m) m = std::fabs(x);
    return m;
}

struct PairBox {
    unsigned __int128 iu, idd, ie;
    int nu, nd, ne;
    py::T3 B;
    double err;
};

}  // namespace

PairResult pair_check(ExactCert& ec, const std::vector<Matrix>& AR, const std::vector<long>& ks, int q,
                      const std::vector<Q>& lam, long M, const std::array<int, 2>& key, const Q& beta, long max_boxes,
                      int max_depth, const PairRegion* region, const std::array<Q, 6>* proved_patch) {
    double t0 = util::now();
    const int s = key[0], t = key[1];
    const Q los = ec.lo[(size_t)s], his = ec.hi[(size_t)s], lot = ec.lo[(size_t)t], hit = ec.hi[(size_t)t];
    PairTensor C = pair_tensor(ec, AR, ks, q, key);
    const int na = C.na;
    Q umax = tau(his, hit);
    // slab variant (correlate.prove_pair_band): umax = min(angle_high, tau(his, hit)) and the u range starts at angle_low
    // closed contact complement (contact_bound.off_patch): umax = angle_high and the d, e ranges are the stated spans
    const Q angle_low = region ? region->angle_low : Q(-1);
    if (region && region->has_high) {
        if (region->high_is_min) {
            if (region->angle_high < umax) umax = region->angle_high;
        } else {
            umax = region->angle_high;
        }
    }
    const bool custom = region && region->custom_box;
    const Q dlo = custom ? region->near_lo : los, dhi = custom ? region->near_hi : his;
    const Q elo = custom ? region->wide_lo : lot, ehi = custom ? region->wide_hi : hit;
    need(umax < Q(1), "tau(hi_s, hi_t) must be below 1");
    bool sym = (s == t);
    if (sym)
        for (int a = 0; a < na && sym; a++)
            for (int i = 0; i < q && sym; i++)
                for (int j = 0; j < q; j++)
                    if (C.at(a, i, j) != C.at(a, j, i)) { sym = false; break; }

    // Exact Bernstein tensor on the root box, degrees (na-1, 1, 1) in (u, td, te); td, te in [-1, 1].
    std::vector<std::vector<std::vector<Q>>> bu((size_t)q, std::vector<std::vector<Q>>((size_t)q));
    for (int i = 0; i < q; i++)
        for (int j = 0; j < q; j++) {
            Poly col;
            for (int a = 0; a < na; a++) col.push_back(C.at(a, i, j));
            bu[(size_t)i][(size_t)j] = exact::bern_coeffs_1d(col, angle_low, umax);
        }
    std::vector<Q> B0((size_t)na * 4, Q(0));
    auto B0at = [&](int m, int iy, int iz) -> Q& { return B0[(size_t)m * 4 + (size_t)iy * 2 + (size_t)iz]; };
    for (int m = 0; m < na; m++)
        for (int iy = 0; iy < 2; iy++)
            for (int iz = 0; iz < 2; iz++) {
                Q ty((long)(2 * iy - 1)), tz((long)(2 * iz - 1));          // corner values of td, te
                if (custom) {
                    ty = tvar(los, his, iy ? dhi : dlo);
                    tz = tvar(lot, hit, iz ? ehi : elo);
                }
                Q sum(0);
                for (int i = 0; i < q; i++)
                    for (int j = 0; j < q; j++) sum += bu[(size_t)i][(size_t)j][(size_t)m] * ty.pow(i) * tz.pow(j);
                B0at(m, iy, iz) = sum;
            }
    py::T3 Bf(na, 2, 2);
    for (int m = 0; m < na; m++)
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) Bf(m, i, j) = B0at(m, i, j).to_double();
    Q init_q(0);
    bool first_init = true;
    for (int m = 0; m < na; m++)
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                Q diff = B0at(m, i, j) - Q::from_double(Bf(m, i, j));
                if (diff.sign() < 0) diff = -diff;
                if (first_init || diff > init_q) init_q = diff;
                first_init = false;
            }
    double init_err = float_up(init_q) + 1e-300;

    double beta_up = float_up(beta);
    const double thr0 = std::nextafter(0.0 - beta_up, -INF);          // bound + beta <= 0 <= Pi
    const Q lam_s = lam[(size_t)s], lam_t = lam[(size_t)t];
    const std::pair<Q, Q> S_hi[2] = {S_bounds(his), S_bounds(hit)};
    std::map<std::pair<int, Q>, double> lin_cache;

    auto lin_end = [&](int which, const Q& d) -> double {
        auto k = std::make_pair(which, d);
        auto it = lin_cache.find(k);
        if (it == lin_cache.end()) {
            const Q& L = which == 0 ? lam_s : lam_t;
            auto sb = S_bounds(d);
            const Q& hlo = S_hi[which].first;
            const Q& hup = S_hi[which].second;
            Q psi = L >= Q(0) ? (sb.second - hlo) : (sb.first - hup);   // upper bound of psi if L >= 0, lower if L < 0
            it = lin_cache.emplace(k, float_up(L * psi / Q(M - 1))).first;
        }
        return it->second;
    };
    auto lin_terms = [&](int which, const Q& d0, const Q& d1) -> std::pair<double, double> {
        const Q& L = which == 0 ? lam_s : lam_t;
        if (L.is_zero()) return {0.0, 0.0};
        if (L > Q(0)) return {lin_end(which, d0), lin_end(which, d1)};   // chord of a convex function
        double v = lin_end(which, d1);                                   // lam psi increases when lam < 0
        return {v, v};
    };

    const double wu0 = (umax - angle_low).to_double();
    const double wd0 = (dhi - dlo).to_double() * 0.6;
    const double we0 = (ehi - elo).to_double() * 0.6;
    const double ld[2] = {1.0, 0.0};
    const double le[2] = {1.0, 0.0};
    std::vector<double> lu = d4::linspace(0.0, 1.0, na);
    std::map<std::tuple<Q, Q, Q>, double> pi_memo;
    std::vector<PairBox> stack;
    stack.push_back(PairBox{0, 0, 0, 0, 0, 0, Bf, init_err});
    PairResult res;
    res.worst_margin = -INF;

    while (!stack.empty()) {
        PairBox bx = std::move(stack.back());
        stack.pop_back();
        res.boxes++;
        need(res.boxes <= max_boxes, "pair " + tuple_repr(key) + ": more than " + std::to_string(max_boxes) + " boxes");
        Q u0 = angle_low + (umax - angle_low) * os::dyadic(bx.iu, bx.nu);
        Q u1 = angle_low + (umax - angle_low) * os::dyadic(bx.iu + 1, bx.nu);
        Q d0 = dlo + (dhi - dlo) * os::dyadic(bx.idd, bx.nd);
        Q d1 = dlo + (dhi - dlo) * os::dyadic(bx.idd + 1, bx.nd);
        Q e0 = elo + (ehi - elo) * os::dyadic(bx.ie, bx.ne);
        Q e1 = elo + (ehi - elo) * os::dyadic(bx.ie + 1, bx.ne);
        Q tau1 = tau(d1, e1);
        if (u0 > tau1 || (sym && d0 > e1)) {
            res.dropped++;
            continue;
        }
        if (proved_patch && u0 >= (*proved_patch)[0] && std::min(u1, tau1) <= (*proved_patch)[1] &&
            d0 >= (*proved_patch)[2] && d1 <= (*proved_patch)[3] && e0 >= (*proved_patch)[4] && e1 <= (*proved_patch)[5]) {
            res.closed++;
            res.worst_margin = std::max(res.worst_margin, 0.0);
            continue;
        }
        const py::T3& B = bx.B;
        const double err = bx.err;
        double babs = tensor_maxabs(B);
        double lam_f;
        if (u1 > tau1) {
            Q lam_ex = (tau1 - u0) / (u1 - u0);
            lam_f = lam_ex.to_double();
            while (lam_f < 1.0 && Q::from_double(lam_f) < lam_ex) lam_f = nxt(lam_f);
        } else {
            lam_f = 1.0;
        }
        py::T3 Bc;
        Q u_clip;
        double cerr;
        if (lam_f < 1.0) {
            // clip_bernstein_u_right works on the last axis: move the u axis (axis 0) to the end
            py::T3 Bt(2, 2, na);
            for (int m = 0; m < na; m++)
                for (int i = 0; i < 2; i++)
                    for (int j = 0; j < 2; j++) Bt(i, j, m) = B(m, i, j);
            py::T3 Ct = os::clip_bernstein_u_right(Bt, lam_f);
            Bc = py::T3(na, 2, 2);
            for (int m = 0; m < na; m++)
                for (int i = 0; i < 2; i++)
                    for (int j = 0; j < 2; j++) Bc(m, i, j) = Ct(i, j, m);
            u_clip = u0 + Q::from_double(lam_f) * (u1 - u0);
            cerr = nxt(err + (na - 1) * (8.0 * U53) * (babs + err) * 1.05 + 1e-300);
        } else {
            Bc = B; u_clip = u1; cerr = err;
        }
        auto la = lin_terms(0, d0, d1);
        auto lb = lin_terms(1, e0, e1);
        const double lav[2] = {la.first, la.second};
        const double lbv[2] = {lb.first, lb.second};
        py::T3 Tn(na, 2, 2);
        double tmax = -INF;
        bool first = true;
        for (int m = 0; m < na; m++)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++) {
                    double v = Bc(m, i, j) + (lav[i] + lbv[j]);
                    Tn(m, i, j) = v;
                    if (first || v > tmax) tmax = v;
                    first = false;
                }
        double lin_abs = std::max(std::fabs(la.first), std::fabs(la.second)) + std::max(std::fabs(lb.first), std::fabs(lb.second));
        double sum_err = 8.0 * U53 * (babs + err + lin_abs) + 1e-300;
        double kub = nxt(tmax + cerr + sum_err);
        if (kub <= thr0) {
            res.closed++;
            res.worst_margin = d4::pymax(res.worst_margin, kub - thr0);
            continue;
        }
        double d1f = d1.to_double(), e1f = e1.to_double(), u0f = u0.to_double();
        double pf = u0 > Q(-1) ? geom::Pi(d1f / 2, e1f / 2, u0f) : 0.0;     // float value: decides only whether Arb is tried
        if (pf > 0.0 && kub + beta_up <= pf + 1e-12) {
            auto k3 = std::make_tuple(d1, e1, u0);
            auto hit3 = pi_memo.find(k3);
            if (hit3 == pi_memo.end()) {
                hit3 = pi_memo.emplace(k3, pi_lower_float(d1, e1, u0)).first;
                res.arb_calls++;
            }
            double thr = std::nextafter(hit3->second - beta_up, -INF);
            if (kub <= thr) {
                res.closed++;
                res.worst_margin = d4::pymax(res.worst_margin, kub - thr);
                continue;
            }
        }
        if (pf > 0.0 && u0 > Q(0)) {
            auto g = os::Pi_grad_float_fast(d1f, e1f, u0f);
            double g_dd = g[0], g_de = g[1], g_du = g[2];
            if (g_du > 0.0) {
                double sx = g_dd * (d1 - d0).to_double();
                double sy = g_de * (e1 - e0).to_double();
                double sz = g_du * (u_clip - u0).to_double();
                double best = -INF;
                bool f1 = true;
                for (int m = 0; m < na; m++)
                    for (int i = 0; i < 2; i++)
                        for (int j = 0; j < 2; j++) {
                            double sub_f = (sx * ld[i] + sy * le[j]) + sz * lu[(size_t)m];
                            double v = Tn(m, i, j) - sub_f;
                            if (f1 || v > best) best = v;
                            f1 = false;
                        }
                if (best + beta_up <= pf + 1e-9) {
                    auto gb = os::Pi_grad_bounds_arb(d0, d1, e0, e1, u0, u_clip);
                    res.arb_calls++;
                    if (gb) {
                        const py::Arb& pi0 = (*gb)[0];
                        const py::Arb& neg_dd = (*gb)[1];
                        const py::Arb& neg_de = (*gb)[2];
                        const py::Arb& pos_du = (*gb)[3];
                        double cd = d4::pymax(0.0, os::arb_lower_float(neg_dd * exact::arb_fr(d1 - d0)));
                        double ce = d4::pymax(0.0, os::arb_lower_float(neg_de * exact::arb_fr(e1 - e0)));
                        double cu = d4::pymax(0.0, os::arb_lower_float(pos_du * exact::arb_fr(u_clip - u0)));
                        double sub_err = 16.0 * U53 * (babs + err + lin_abs + cd + ce + cu) + 1e-300;
                        double mxv = -INF;
                        bool f2 = true;
                        for (int m = 0; m < na; m++)
                            for (int i = 0; i < 2; i++)
                                for (int j = 0; j < 2; j++) {
                                    double sub = (cd * ld[i] + ce * le[j]) + cu * lu[(size_t)m];
                                    double v = Tn(m, i, j) - sub;
                                    if (f2 || v > mxv) mxv = v;
                                    f2 = false;
                                }
                        double adj = nxt(mxv + cerr + sum_err + sub_err);
                        double thr = std::nextafter(os::arb_lower_float(pi0) - beta_up, -INF);
                        if (adj <= thr) {
                            res.closed++;
                            res.grad_closed++;
                            res.worst_margin = d4::pymax(res.worst_margin, adj - thr);
                            continue;
                        }
                    }
                }
            }
        }
        int depth = bx.nu + bx.nd + bx.ne;
        need(depth < max_depth, "pair " + tuple_repr(key) + ": beta is too large near u = " + py::format_f(u0f, 9) + ", d = " +
                                    py::format_f(d1f, 9) + ", e = " + py::format_f(e1f, 9) + " (bound " +
                                    py::format_e(kub + beta_up, 6) + ", Pi about " + py::format_e(pf, 6) + ")");
        double wu = wu0 / std::ldexp(1.0, bx.nu), wd = wd0 / std::ldexp(1.0, bx.nd), we = we0 / std::ldexp(1.0, bx.ne);
        int ax = (wu >= wd && wu >= we) ? 0 : ((wd >= we) ? 1 : 2);
        int deg_ax = ax == 0 ? na - 1 : 1;
        double new_err = nxt(err + deg_ax * (2.0 * U53) * (babs + err) * 1.02 + 1e-300);
        auto parts = os::split_bernstein_3d(B, ax);
        PairBox L{bx.iu, bx.idd, bx.ie, bx.nu, bx.nd, bx.ne, parts.first, new_err};
        PairBox R{bx.iu, bx.idd, bx.ie, bx.nu, bx.nd, bx.ne, parts.second, new_err};
        if (ax == 0) { R.iu = 2 * bx.iu + 1; R.nu = bx.nu + 1; L.iu = 2 * bx.iu; L.nu = bx.nu + 1; }
        else if (ax == 1) { R.idd = 2 * bx.idd + 1; R.nd = bx.nd + 1; L.idd = 2 * bx.idd; L.nd = bx.nd + 1; }
        else { R.ie = 2 * bx.ie + 1; R.ne = bx.ne + 1; L.ie = 2 * bx.ie; L.ne = bx.ne + 1; }
        stack.push_back(std::move(R));
        stack.push_back(std::move(L));
    }
    double secs = util::now() - t0;
    char buf[64];
    std::snprintf(buf, sizeof buf, "%.2f", secs);
    res.seconds = std::strtod(buf, nullptr);
    return res;
}

// ---------------------------------------------------------------- triples
namespace {

Q dyadic_up(const Q& x, int bits = 20) {
    Q scale = Q(2).pow(bits);
    fmpz_t z;
    fmpz_init(z);
    Q prod = x * scale;
    fmpz_cdiv_q(z, fmpq_numref(prod.v), fmpq_denref(prod.v));
    Q r = Q::from_fmpz(z) / scale;
    fmpz_clear(z);
    return r;
}

Q comb_q(long n, long k) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_bin_uiui(z, (ulong)n, (ulong)k);
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

// Exact Bernstein tensor of the monomial tensor Rt on a rational box.
exact::Tensor3 exact_bernstein_root(const exact::Tensor3& Rt, const std::array<std::array<Q, 2>, 3>& box) {
    int n = Rt.n - 1;
    exact::Tensor3 B = Rt;
    for (int ax = 0; ax < 3; ax++) {
        const Q& lo = box[(size_t)ax][0];
        const Q& hi = box[(size_t)ax][1];
        Q w = hi - lo;
        std::vector<std::vector<Q>> Aff((size_t)n + 1, std::vector<Q>((size_t)n + 1, Q(0)));
        std::vector<std::vector<Q>> Mb((size_t)n + 1, std::vector<Q>((size_t)n + 1, Q(0)));
        for (int i2 = 0; i2 <= n; i2++)
            for (int i = 0; i <= n; i++)
                if (i2 <= i) Aff[(size_t)i2][(size_t)i] = comb_q(i, i2) * lo.pow(i - i2) * w.pow(i2);
        for (int j = 0; j <= n; j++)
            for (int i = 0; i <= n; i++)
                if (i <= j) Mb[(size_t)j][(size_t)i] = comb_q(j, i) / comb_q(n, i);
        std::vector<std::vector<Q>> Mt((size_t)n + 1, std::vector<Q>((size_t)n + 1));
        for (int j = 0; j <= n; j++)
            for (int i = 0; i <= n; i++) {
                Q s(0);
                for (int l = 0; l <= n; l++) s += Mb[(size_t)j][(size_t)l] * Aff[(size_t)l][(size_t)i];
                Mt[(size_t)j][(size_t)i] = s;
            }
        exact::Tensor3 newB(n + 1);
        for (int a = 0; a <= n; a++)
            for (int b = 0; b <= n; b++)
                for (int j = 0; j <= n; j++) {
                    Q acc(0);
                    for (int i = 0; i <= n; i++) {
                        if (Mt[(size_t)j][(size_t)i].is_zero()) continue;
                        int idx[3] = {a, b, 0};
                        // axis `ax` runs over i, the other two indices are (a, b) in order
                        int p[3];
                        int o = 0;
                        for (int c = 0; c < 3; c++) p[c] = (c == ax) ? i : idx[o++];
                        acc += B.at(p[0], p[1], p[2]) * Mt[(size_t)j][(size_t)i];
                    }
                    int idx[3] = {a, b, 0};
                    int p[3];
                    int o = 0;
                    for (int c = 0; c < 3; c++) p[c] = (c == ax) ? j : idx[o++];
                    newB.at(p[0], p[1], p[2]) = acc;
                }
        B = newB;
    }
    return B;
}

}  // namespace

TripleResult triple_check(ExactCert& ec, const std::array<int, 3>& key, const Q& kappa, long max_boxes) {
    double t0 = util::now();
    int s1 = key[0], s2 = key[1], s3 = key[2];
    std::array<std::array<Q, 2>, 3> box = {std::array<Q, 2>{Q(-1), dyadic_up(ec.amax(s1, s2))},
                                           std::array<Q, 2>{Q(-1), dyadic_up(ec.amax(s1, s3))},
                                           std::array<Q, 2>{Q(-1), dyadic_up(ec.amax(s2, s3))}};
    exact::Tensor3 R = exact_bernstein_root(ec.R_tensor(key), box);
    std::vector<double> Bup;
    Bup.reserve(R.a.size());
    for (const Q& x : R.a) Bup.push_back(float_up(x));
    std::array<std::array<double, 2>, 3> fbox{};
    bool exact_ends = true;
    for (size_t i = 0; i < 3; i++) {
        fbox[i] = {box[i][0].to_double(), box[i][1].to_double()};
        if (Q::from_double(fbox[i][0]) != box[i][0] || Q::from_double(fbox[i][1]) != box[i][1]) exact_ends = false;
    }
    need(exact_ends, "triple box ends are not floats");
    long side = R.n;
    auto result = bern::check_upper(Bup, {side, side, side}, fbox, float_down(kappa), (s1 == s2 && s2 == s3) ? "all" : "", max_boxes);
    need(result.ok, "triple " + tuple_repr(key) + ": kappa is too small or the search is too long (" + result.reason + ")");
    double secs = util::now() - t0;
    char buf[64];
    std::snprintf(buf, sizeof buf, "%.2f", secs);
    return TripleResult{result.nboxes, std::strtod(buf, nullptr)};
}

// ---------------------------------------------------------------- assembly
js::Value run(const std::string& cert_json, const std::string& vectors_arg, const std::string& out_json) {
    double t0 = util::now();
    std::string payload;
    js::Value data;
    try {
        payload = util::read_file(cert_json);
        data = d4::strict_json_loads_bytes(payload);
    } catch (const py::ValueError& exc) {
        throw Reject("cannot read " + cert_json + ": " + exc.what());
    } catch (const py::Exception& exc) {
        const std::string prefix = "FileNotFoundError: ";       // util::read_file reports OSError this way
        std::string m = exc.what();
        if (m.compare(0, prefix.size(), prefix) != 0) throw;
        throw Reject("cannot read " + cert_json + ": " + m.substr(prefix.size()));
    }
    Loaded L = load(data);
    ExactCert& ec = L.ec;
    const long M = data.at("M").as_i64();
    const int q = (int)data.at("q").as_i64();
    std::vector<long> ks;
    for (const js::Value& k : data.at("ks").arr) ks.push_back(k.as_i64());
    const int T = ec.T;
    js::Value raw;
    try {
        raw = d4::strict_json_loads(vectors_arg);
    } catch (const py::ValueError& exc) {
        throw Reject(std::string("cannot parse the count vectors: ") + exc.what());
    }
    need(raw.is_array() && !raw.arr.empty(), "the count vectors must be a nonempty list");
    std::vector<std::vector<long>> vectors;
    std::set<std::vector<long>> seen;
    for (const js::Value& n : raw.arr) {
        bool ok = n.is_array() && n.size() == (size_t)T;
        std::vector<long> vec;
        Q total(0);
        if (ok)
            for (const js::Value& x : n.arr) {
                if (!is_int(x) || x.num[0] == '-') { ok = false; break; }
                total += d4::fraction_of_int(x);
            }
        ok = ok && total == Q(M);
        need(ok, "count vector " + py_repr_value(n) + " does not have " + std::to_string(T) + " nonnegative integer entries with total " + std::to_string(M));
        for (const js::Value& x : n.arr) vec.push_back(x.as_i64());       // total == M <= 100: every entry fits
        need(!seen.count(vec), "duplicate count vector " + py_repr_value(n));
        seen.insert(vec);
        vectors.push_back(vec);
    }
    std::vector<std::array<int, 2>> pairs;
    for (const auto& k : ec.pairs) {
        bool used = false;
        for (const auto& n : vectors) if (pair_count(n, k[0], k[1]) != 0) used = true;
        if (used) pairs.push_back(k);
    }
    std::vector<std::array<int, 3>> triples;
    for (const auto& k : ec.triples) {
        bool used = false;
        for (const auto& n : vectors) if (triple_count(n, k[0], k[1], k[2]) != 0) used = true;
        if (used) triples.push_back(k);
    }
    {
        bool all_beta = true;
        for (const auto& k : pairs) if (!L.beta.count(k)) all_beta = false;
        need(all_beta, "a needed beta is missing");
        bool all_kappa = true;
        for (const auto& k : triples) if (!L.kappa.count(k)) all_kappa = false;
        need(all_kappa, "a needed kappa is missing");
    }

    js::Value info = js::Value::object();
    for (int s = 0; s < T; s++) {
        long n = weight_check(ec, L.AR, ks, q, L.lam, s, L.W[(size_t)s]);
        std::string line = "  W[" + std::to_string(s) + "] = " + py::format_f(L.W[(size_t)s].to_double(), 12) + " holds (" + std::to_string(n) + " intervals)";
        std::cout << line << std::endl;
    }
    for (const auto& key : pairs) {
        PairResult r = pair_check(ec, L.AR, ks, q, L.lam, M, key, L.beta.at(key));
        js::Value o = js::Value::object();
        o.set("boxes", js::Value::integer(r.boxes));
        o.set("closed", js::Value::integer(r.closed));
        o.set("grad_closed", js::Value::integer(r.grad_closed));
        o.set("dropped", js::Value::integer(r.dropped));
        o.set("arb_calls", js::Value::integer(r.arb_calls));
        o.set("worst_margin", js::Value::real(r.worst_margin));
        o.set("seconds", js::Value::real(r.seconds));
        info.set(std::to_string(key[0]) + "," + std::to_string(key[1]), o);
        std::string line = "  pair " + tuple_repr(key) + ": beta = " + py::format_e(L.beta.at(key).to_double(), 10) + " holds (" + std::to_string(r.boxes) +
                           " boxes, " + std::to_string(r.closed) + " closed, " + std::to_string(r.grad_closed) + " by the linear minorant, " +
                           std::to_string(r.dropped) + " dropped, " + std::to_string(r.arb_calls) + " Arb calls, " + py::float_repr(r.seconds) + " s)";
        std::cout << line << std::endl;
    }
    for (const auto& key : triples) {
        TripleResult r = triple_check(ec, key, L.kappa.at(key));
        js::Value o = js::Value::object();
        o.set("boxes", js::Value::integer(r.boxes));
        o.set("seconds", js::Value::real(r.seconds));
        info.set(std::to_string(key[0]) + "," + std::to_string(key[1]) + "," + std::to_string(key[2]), o);
        std::string line = "  triple " + tuple_repr(key) + ": kappa = " + py::format_e(L.kappa.at(key).to_double(), 10) + " holds (" +
                           std::to_string(r.boxes) + " boxes, " + py::float_repr(r.seconds) + " s)";
        std::cout << line << std::endl;
    }

    std::vector<Q> Scap;
    for (int s = 0; s < T; s++) Scap.push_back(S_bounds(ec.lo[(size_t)s]).second);
    bool have = false;
    Q level, b_at, cap_at;
    std::vector<long> at;
    for (const auto& n : vectors) {
        Q b(0);
        for (int s = 0; s < T; s++) b += Q(n[(size_t)s]) * L.W[(size_t)s];
        Q sub(0);
        for (const auto& k : pairs) sub += Q(pair_count(n, k[0], k[1])) * L.beta.at(k);
        b -= sub;
        Q add(0);
        for (const auto& k : triples) add += Q(triple_count(n, k[0], k[1], k[2])) * L.kappa.at(k);
        b += add;
        Q cap(0);
        for (int s = 0; s < T; s++) cap += Q(n[(size_t)s]) * Scap[(size_t)s];
        Q v = cap < b ? cap : b;
        if (!have || v > level) {
            have = true;
            level = v; at = n; b_at = b; cap_at = cap;
        }
    }
    {
        std::string line = "level over " + std::to_string(vectors.size()) + " count vectors: " + py::format_f(level.to_double(), 12) + " at " +
                           tuple_repr_long(at) + " (B = " + py::format_f(b_at.to_double(), 12) + ", cap sum = " + py::format_f(cap_at.to_double(), 6) + ")";
        std::cout << line << std::endl;
    }

    double secs = util::now() - t0;
    char buf[64];
    std::snprintf(buf, sizeof buf, "%.1f", secs);
    double secs1 = std::strtod(buf, nullptr);
    js::Value receipt = js::Value::object();
    receipt.set("status", js::Value::str("PASS"));
    receipt.set("cert", js::Value::str(cert_json));
    receipt.set("cert_sha256", js::Value::str(util::sha256_hex(payload)));
    receipt.set("M", data.at("M"));
    receipt.set("lo", data.at("lo"));
    receipt.set("hi", data.at("hi"));
    receipt.set("cls", data.at("cls"));
    js::Value vecs = js::Value::array();
    for (const auto& v : vectors) {
        js::Value a = js::Value::array();
        for (long x : v) a.push(js::Value::integer(x));
        vecs.push(a);
    }
    receipt.set("vectors", vecs);
    receipt.set("level", js::Value::str(level.str()));
    receipt.set("level_float", js::Value::real(level.to_double()));
    js::Value atv = js::Value::array();
    for (long x : at) atv.push(js::Value::integer(x));
    receipt.set("at", atv);
    receipt.set("checks", info);
    receipt.set("seconds", js::Value::real(secs1));
    {
        std::string line = "PASS: U <= " + py::format_f(level.to_double(), 12) + " [" + py::float_repr(secs1) + " s]";
        std::cout << line << std::endl;
    }
    js::DumpOptions opt;
    opt.indent = 1;
    util::write_file(out_json, js::dump(receipt, opt) + "\n");
    return receipt;
}

int main_verify_typed(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: verify_typed CERT.json VECTORS OUT.json" << std::endl;
        return 2;
    }
    try {
        run(argv[1], argv[2], argv[3]);
    } catch (const Reject& exc) {
        std::cout << "FAIL: " << exc.what() << std::endl;
        return 1;
    }
    return 0;
}

// Exported for the step 26 checker (slack): the helpers of the triple checker.
Q triple_dyadic_up(const Q& x) { return dyadic_up(x); }
exact::Tensor3 triple_bernstein_root(const exact::Tensor3& Rt, const std::array<std::array<Q, 2>, 3>& box) { return exact_bernstein_root(Rt, box); }

}  // namespace d4::typed
