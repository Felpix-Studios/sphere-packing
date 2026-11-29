#include "exact.hpp"

#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/fmpz.h>

#include "pyerr.hpp"

namespace d4::exact {

// ---------------------------------------------------------------- exact polynomial helpers
std::vector<std::vector<long>> cheb_mono(int n) {
    std::vector<std::vector<long>> C((size_t)n, std::vector<long>((size_t)n, 0));
    if (n > 0) C[0][0] = 1;
    if (n > 1) C[1][1] = 1;
    for (int i = 2; i < n; i++)
        for (int a = 0; a < n; a++)
            C[(size_t)i][(size_t)a] = (a >= 1 ? 2 * C[(size_t)i - 1][(size_t)a - 1] : 0) - C[(size_t)i - 2][(size_t)a];
    return C;
}

Poly legendre_mono(int k) {
    Poly P0{Q(1)}, P1{Q(0), Q(1)};
    if (k == 0) return P0;
    for (int n = 1; n < k; n++) {
        // (n+1) P_{n+1} = (2n+1) x P_n - n P_{n-1}
        Poly P2((size_t)n + 2, Q(0));
        for (size_t a = 0; a < P1.size(); a++) P2[a + 1] += Q(2L * n + 1, n + 1) * P1[a];
        for (size_t a = 0; a < P0.size(); a++) P2[a] -= Q(n, n + 1) * P0[a];
        P0 = P1;
        P1 = P2;
    }
    return P1;
}

Poly gegen_mono(int k) {
    Poly U0{Q(1)}, U1{Q(0), Q(2)};
    if (k == 0) return U0;
    for (int it = 0; it < k - 1; it++) {
        Poly U2(U1.size() + 1, Q(0));
        for (size_t a = 0; a < U1.size(); a++) U2[a + 1] += Q(2) * U1[a];
        for (size_t a = 0; a < U0.size(); a++) U2[a] -= U0[a];
        U0 = U1;
        U1 = U2;
    }
    Poly out;
    for (const Q& c : U1) out.push_back(c / Q(k + 1));
    return out;
}

Dict3 pmul3(const Dict3& A, const Dict3& B) {
    Dict3 out;
    for (const auto& a : A)
        for (const auto& b : B) {
            Mono3 key{a.first[0] + b.first[0], a.first[1] + b.first[1], a.first[2] + b.first[2]};
            auto it = out.find(key);
            if (it == out.end()) out.emplace(key, a.second * b.second);
            else it->second += a.second * b.second;
        }
    return out;
}

const Dict3& Q_dict(int k) {
    static std::map<int, Dict3> cache;
    auto hit = cache.find(k);
    if (hit != cache.end()) return hit->second;
    Poly c = legendre_mono(k);
    Dict3 A{{{0, 0, 1}, Q(1)}, {{1, 1, 0}, Q(-1)}};
    Dict3 B{{{0, 0, 0}, Q(1)}, {{2, 0, 0}, Q(-1)}, {{0, 2, 0}, Q(-1)}, {{2, 2, 0}, Q(1)}};
    Dict3 out;
    for (int m = 0; m <= k; m++) {
        if ((k - m) % 2 || c[(size_t)m].is_zero()) continue;
        Dict3 term{{{0, 0, 0}, Q(1)}};
        for (int i = 0; i < m; i++) term = pmul3(term, A);
        for (int i = 0; i < (k - m) / 2; i++) term = pmul3(term, B);
        for (const auto& kv : term) {
            auto it = out.find(kv.first);
            Q add = c[(size_t)m] * kv.second;
            if (it == out.end()) out.emplace(kv.first, add);
            else it->second += add;
        }
    }
    return cache.emplace(k, std::move(out)).first->second;
}

Matrix gram(const Matrix& L) {
    size_t m = L.size();
    Matrix F(m, std::vector<Q>(m));
    size_t w = L[0].size();
    for (size_t i = 0; i < m; i++)
        for (size_t j = 0; j < m; j++) {
            Q s(0);
            for (size_t l = 0; l < w; l++) s += L[i][l] * L[j][l];
            F[i][j] = s;
        }
    return F;
}

// ---------------------------------------------------------------- ExactCert
ExactCert::ExactCert(std::vector<Q> lo_, std::vector<Q> hi_, std::vector<int> cls_, int deg_,
                     const std::vector<std::vector<Matrix>>& L)
    : lo(std::move(lo_)), hi(std::move(hi_)), cls(std::move(cls_)), deg(deg_) {
    T = (int)lo.size();
    int mx = 0;
    for (int c : cls) mx = c > mx ? c : mx;
    C = mx + 1;
    F.resize((size_t)C);
    for (int c = 0; c < C; c++)
        for (int k = 0; k <= deg; k++) F[(size_t)c].push_back(gram(L[(size_t)c][(size_t)k]));
    for (int s = 0; s < T; s++)
        for (int t = s; t < T; t++) pairs.push_back({s, t});
    for (int a = 0; a < T; a++)
        for (int b = a; b < T; b++)
            for (int c = b; c < T; c++) triples.push_back({a, b, c});
}

Q ExactCert::amax(int s, int t) const {
    const Q& a = hi[(size_t)s];
    const Q& b = hi[(size_t)t];
    return (a * a + b * b - Q(4)) / (Q(2) * a * b);
}

const Dict3& ExactCert::r_poly(int c, int a, int b) {
    std::array<int, 3> key{c, a, b};
    auto hit = r_cache_.find(key);
    if (hit != r_cache_.end()) return hit->second;
    Dict3 out;
    for (int k = 0; k <= deg; k++) {
        int n = deg - k + 1;
        auto Cm = cheb_mono(n);
        const Matrix& Fk = F[(size_t)c][(size_t)k];
        Matrix blk((size_t)n, std::vector<Q>((size_t)n));
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) blk[(size_t)i][(size_t)j] = Fk[(size_t)(a * n + i)][(size_t)(b * n + j)];
        Matrix tmp((size_t)n, std::vector<Q>((size_t)n));
        for (int i = 0; i < n; i++)
            for (int y = 0; y < n; y++) {
                Q s(0);
                for (int j = 0; j < n; j++) s += blk[(size_t)i][(size_t)j] * Q(Cm[(size_t)j][(size_t)y]);
                tmp[(size_t)i][(size_t)y] = s;
            }
        Dict3 P;
        for (int x = 0; x < n; x++)
            for (int y = 0; y < n; y++) {
                Q v(0);
                for (int i = 0; i < n; i++) v += Q(Cm[(size_t)i][(size_t)x]) * tmp[(size_t)i][(size_t)y];
                if (!v.is_zero()) P[{x, y, 0}] = v;
            }
        for (const auto& kv : pmul3(P, Q_dict(k))) {
            auto it = out.find(kv.first);
            if (it == out.end()) out.emplace(kv.first, kv.second);
            else it->second += kv.second;
        }
    }
    return r_cache_.emplace(key, std::move(out)).first->second;
}

Tensor3 ExactCert::R_tensor(const std::array<int, 3>& key) {
    int s1 = key[0], s2 = key[1], s3 = key[2];
    int c1 = cls[(size_t)s1], c2 = cls[(size_t)s2], c3 = cls[(size_t)s3];
    int n = deg + 1;
    Tensor3 out(n);
    for (auto& v : out.a) v = Q(0);
    for (const auto& kv : r_poly(c1, c2, c3)) out.at(kv.first[0], kv.first[1], kv.first[2]) += Q(2) * kv.second;   // (u12,u13,u23)
    for (const auto& kv : r_poly(c2, c1, c3)) out.at(kv.first[0], kv.first[2], kv.first[1]) += Q(2) * kv.second;   // (u12,u23,u13)
    for (const auto& kv : r_poly(c3, c1, c2)) out.at(kv.first[2], kv.first[0], kv.first[1]) += Q(2) * kv.second;   // (u13,u23,u12)
    return out;
}

Poly ExactCert::g_poly(int e, int x) const {
    Poly out((size_t)(2 * deg + 2), Q(0));
    int n0 = deg + 1;
    auto C0 = cheb_mono(n0);
    const Matrix& F0 = F[(size_t)e][0];
    for (int j = 0; j < n0; j++) {
        Q col(0);
        for (int i = 0; i < n0; i++) col += F0[(size_t)(e * n0 + i)][(size_t)(x * n0 + j)];   // T_i(1) = 1
        if (!col.is_zero())
            for (int a = 0; a < n0; a++) out[(size_t)a] += Q(2) * col * Q(C0[(size_t)j][(size_t)a]);
    }
    for (int k = 0; k <= deg; k++) {
        int n = deg - k + 1;
        auto Cm = cheb_mono(n);
        const Matrix& Fk = F[(size_t)e][(size_t)k];
        Matrix blk((size_t)n, std::vector<Q>((size_t)n));
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) blk[(size_t)i][(size_t)j] = Fk[(size_t)(x * n + i)][(size_t)(x * n + j)];
        Matrix tmp((size_t)n, std::vector<Q>((size_t)n));
        for (int i = 0; i < n; i++)
            for (int y = 0; y < n; y++) {
                Q s(0);
                for (int j = 0; j < n; j++) s += blk[(size_t)i][(size_t)j] * Q(Cm[(size_t)j][(size_t)y]);
                tmp[(size_t)i][(size_t)y] = s;
            }
        Poly p((size_t)(2 * n - 1), Q(0));
        for (int xx = 0; xx < n; xx++)
            for (int y = 0; y < n; y++) {
                Q s(0);
                for (int i = 0; i < n; i++) s += Q(Cm[(size_t)i][(size_t)xx]) * tmp[(size_t)i][(size_t)y];
                p[(size_t)(xx + y)] += s;
            }
        Poly w{Q(1)};
        for (int i = 0; i < k; i++) {
            Poly w2(w.size() + 2, Q(0));
            for (size_t a = 0; a < w.size(); a++) { w2[a] += w[a]; w2[a + 2] -= w[a]; }
            w = w2;
        }
        for (size_t a = 0; a < p.size(); a++)
            if (!p[a].is_zero())
                for (size_t b = 0; b < w.size(); b++) out[a + b] += p[a] * w[b];
    }
    return out;
}

Poly ExactCert::H_poly(const std::array<int, 2>& key) const {
    int cs = cls[(size_t)key[0]], ct = cls[(size_t)key[1]];
    Poly a = g_poly(cs, ct), b = g_poly(ct, cs), out;
    for (size_t i = 0; i < a.size() && i < b.size(); i++) out.push_back(a[i] + b[i]);
    return out;
}

Q ExactCert::cc(int c) const {
    int n0 = deg + 1;
    Q s(0);
    for (int i = 0; i < n0; i++)
        for (int j = 0; j < n0; j++) s += F[(size_t)c][0][(size_t)(c * n0 + i)][(size_t)(c * n0 + j)];
    return s;
}

// ---------------------------------------------------------------- rigorous geometry (Arb)
Arb arb_fr(const Q& q) { return Arb::from_fmpq(q); }

Arb arb_tan(const Arb& x) { Arb r; arb_tan(r.v, x.v, py::ctx.prec); return r; }
Arb arb_max(const Arb& a, const Arb& b) { Arb r; arb_max(r.v, a.v, b.v, py::ctx.prec); return r; }
Arb arb_min(const Arb& a, const Arb& b) { Arb r; arb_min(r.v, a.v, b.v, py::ctx.prec); return r; }

namespace {

// R2 = arb(3) / 2 and RR = R2.sqrt() are computed once at import time, at 200 bits.
const Arb& R2() { static Arb v = Arb(3) / 2; return v; }
const Arb& RR() {
    static Arb v = [] {
        Arb r;
        arb_sqrt(r.v, R2().v, 200);
        return r;
    }();
    return v;
}

Arb G_arb(const Arb& h, const Arb& x) {
    Arb t = arb_tan(x);
    const Arb& r2 = R2();
    return r2 * r2 * x - 2 * r2 * h * h * t + pow(h, 4) * (t + pow(t, 3) / 3);
}

}  // namespace

Arb S_arb(const Q& d) {
    Arb h = arb_fr(d) / 2;
    const Arb& r2 = R2();
    Arb r = (r2 - h * h).sqrt();
    return (4 * Arb::pi() / 3) * ((3 * r2 * r2 / 8) * (h / RR()).acos() - (h / 8) * (5 * r2 - 2 * h * h) * r);
}

Arb Pi_arb(const Q& h1, const Q& h2, const Q& u) {
    Arb H1 = arb_fr(h1), H2 = arb_fr(h2), U = arb_fr(u);
    Arb g = U.acos();
    Arb a1 = (H1 / RR()).acos(), a2 = (H2 / RR()).acos();
    auto amax_ = [](const Arb& x, const Arb& y) -> Arb {
        if (x > y) return x;
        if (y > x) return y;
        throw py::ValueError("undecided max");
    };
    auto amin_ = [](const Arb& x, const Arb& y) -> Arb {
        if (x < y) return x;
        if (y < x) return y;
        throw py::ValueError("undecided min");
    };
    bool have_L = true, have_U = true;
    Arb L, Uu;
    try { L = amax_(-a1, g - a2); } catch (const py::ValueError&) { have_L = false; }
    try { Uu = amin_(a1, g + a2); } catch (const py::ValueError&) { have_U = false; }
    if (!have_L || !have_U) throw py::ValueError("undecided L/U");
    if (L > Uu) return Arb(0);
    if (!(L < Uu)) throw py::ValueError("undecided L<U");
    Arb pc = ((H2 - H1 * U) / (H1 * (1 - U * U).sqrt())).atan();
    if (pc < L) pc = L;
    else if (pc > Uu) pc = Uu;
    else if (!(pc > L && pc < Uu)) throw py::ValueError("undecided clip");
    return (Arb::pi() / 4) * (G_arb(H2, pc - g) - G_arb(H2, L - g) + G_arb(H1, Uu) - G_arb(H1, pc));
}

Q exact_value(const Arb& x) {
    if (!x.is_finite() || !x.is_exact()) throw py::ValueError("man_exp requires an exact, finite value");
    py::Q r;
    arf_get_fmpq(r.v, arb_midref(x.v));
    return r;
}

static Q floor_q(const Q& x) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_fdiv_q(z, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

static Q ceil_q(const Q& x) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_cdiv_q(z, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

Q lower(const Arb& x) {
    Q lo = exact_value(x.mid()) - exact_value(x.rad());
    Q scale = Q(2).pow(80);
    return floor_q(lo * scale) / scale;
}

Q upper(const Arb& x) {
    Q hi = exact_value(x.mid()) + exact_value(x.rad());
    Q scale = Q(2).pow(80);
    return ceil_q(hi * scale) / scale;
}

// ---------------------------------------------------------------- univariate Bernstein (exact)
std::vector<Q> bern_coeffs_1d(const Poly& p, const Q& a, const Q& b) {
    size_t n = p.size() - 1;
    Q w = b - a;
    Poly q(n + 1, Q(0));
    Poly base{Q(1)};
    for (size_t i = 0; i <= n; i++) {
        if (!p[i].is_zero())
            for (size_t j = 0; j < base.size(); j++) q[j] += p[i] * base[j];
        Poly nb(base.size() + 1, Q(0));
        for (size_t j = 0; j < base.size(); j++) { nb[j] += a * base[j]; nb[j + 1] += w * base[j]; }
        base = nb;
    }
    std::vector<Q> out;
    auto comb = [](size_t nn, size_t kk) {
        fmpz_t z;
        fmpz_init(z);
        fmpz_bin_uiui(z, nn, kk);
        Q r = Q::from_fmpz(z);
        fmpz_clear(z);
        return r;
    };
    for (size_t j = 0; j <= n; j++) {
        Q s(0);
        for (size_t i = 0; i <= j; i++) s += comb(j, i) / comb(n, i) * q[i];
        out.push_back(s);
    }
    return out;
}

}  // namespace d4::exact
