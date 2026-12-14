// P_{k1,k2}(S) for n = 4 by the spinor model of O(4). Derivation in ../FORMAT.md, section
// "How P(S) is computed". Summary of the formula implemented here:
//
//   P_{k1,k2}(S) = 2^m/(m+1) * avg_{family} sum_{l,p} [1/C(m,l)] [p!(L-p)!/(L+1)!]
//                  * conj(X_{l,k1,p}) * Y_{l,k2,p}(S)
//
// with m = l1 - l2, L = l1 + l2, and X_{l,k,p} (Y_{l,k,p}) the coefficient of e1^{m-l} e2^l b1^p b2^{L-p}
// in rho_lambda(Nt) applied as in eq. (rhomatrixcoeffs): det(Nt)^{l2} (Nt11 e1 + Nt21 e2)^{m-k} (Nt12 e1 + Nt22 e2)^k,
// where column c of the 2x2 matrix Nt is adj(Q(v_c))^T b for the frame vectors v_1 = e_1, v_2 = e_2 (X side) or
// v_1 = (S11,S21,S31,0), v_2 = (S12,S22,S32,S42) (Y side), and Q(x) = [[x0+i x1, x2+i x3], [-x2+i x3, x0-i x1]].
// The second family (other coset of SO(4) in O(4)) is the first one with x3 -> -x3, i.e. S42 -> -S42, so the
// family average keeps the terms even in S42. All arithmetic is exact (Gaussian integers, then rationals).
#include "ps.hpp"
#include <flint/fmpz_mpoly.h>
#include <chrono>
#include <fstream>
#include <map>
#include <sstream>
#include <vector>

namespace b24 {

namespace {

// 9 variables of the integrand: y (= e2 with e1 = 1), tau (= b1 with b2 = 1), then S entries.
enum { VY = 0, VT = 1, V11 = 2, V21 = 3, V31 = 4, V12 = 5, V22 = 6, V32 = 7, V42 = 8, NV9 = 9 };

struct Ctx9 {
    fmpz_mpoly_ctx_t c;
    Ctx9() { fmpz_mpoly_ctx_init(c, NV9, ORD_LEX); }
    ~Ctx9() { fmpz_mpoly_ctx_clear(c); }
};

struct CP {  // complex polynomial re + i im
    fmpz_mpoly_t re, im;
    const fmpz_mpoly_ctx_struct* c;
    explicit CP(const fmpz_mpoly_ctx_t ctx) : c(ctx) { fmpz_mpoly_init(re, ctx); fmpz_mpoly_init(im, ctx); }
    ~CP() { fmpz_mpoly_clear(re, c); fmpz_mpoly_clear(im, c); }
    CP(const CP&) = delete;
    CP& operator=(const CP&) = delete;
    void set(const CP& o) { fmpz_mpoly_set(re, o.re, c); fmpz_mpoly_set(im, o.im, c); }
    void one() { fmpz_mpoly_one(re, c); fmpz_mpoly_zero(im, c); }
    long length() const { return fmpz_mpoly_length(re, c) + fmpz_mpoly_length(im, c); }
};

// r = a * b (r may alias a or b)
void cmul(CP& r, const CP& a, const CP& b) {
    const auto* c = r.c;
    fmpz_mpoly_t t1, t2, t3;
    fmpz_mpoly_init(t1, c); fmpz_mpoly_init(t2, c); fmpz_mpoly_init(t3, c);
    fmpz_mpoly_mul(t1, a.re, b.re, c);
    fmpz_mpoly_mul(t2, a.im, b.im, c);
    fmpz_mpoly_sub(t3, t1, t2, c);  // real part
    fmpz_mpoly_mul(t1, a.re, b.im, c);
    fmpz_mpoly_mul(t2, a.im, b.re, c);
    fmpz_mpoly_add(r.im, t1, t2, c);
    fmpz_mpoly_swap(r.re, t3, c);
    fmpz_mpoly_clear(t1, c); fmpz_mpoly_clear(t2, c); fmpz_mpoly_clear(t3, c);
}
void csub(CP& r, const CP& a, const CP& b) {
    fmpz_mpoly_sub(r.re, a.re, b.re, r.c);
    fmpz_mpoly_sub(r.im, a.im, b.im, r.c);
}
void cadd(CP& r, const CP& a, const CP& b) {
    fmpz_mpoly_add(r.re, a.re, b.re, r.c);
    fmpz_mpoly_add(r.im, a.im, b.im, r.c);
}

// Column of Nt for a real vector x (4 real polynomials): (adj(Q(x))^T b) with b = (tau, 1).
//   row1 = (x0 - i x1) tau + (x2 - i x3)
//   row2 = (-x2 - i x3) tau + (x0 + i x1)
void ncolumn(CP& r1, CP& r2, fmpz_mpoly_struct* const x[4], const fmpz_mpoly_ctx_t c) {
    fmpz_mpoly_t tau, t;
    fmpz_mpoly_init(tau, c); fmpz_mpoly_init(t, c);
    fmpz_mpoly_gen(tau, VT, c);
    // r1.re = x0 tau + x2 ; r1.im = -x1 tau - x3
    fmpz_mpoly_mul(t, x[0], tau, c); fmpz_mpoly_add(r1.re, t, x[2], c);
    fmpz_mpoly_mul(t, x[1], tau, c); fmpz_mpoly_neg(t, t, c); fmpz_mpoly_sub(r1.im, t, x[3], c);
    // r2.re = -x2 tau + x0 ; r2.im = -x3 tau + x1
    fmpz_mpoly_mul(t, x[2], tau, c); fmpz_mpoly_neg(t, t, c); fmpz_mpoly_add(r2.re, t, x[0], c);
    fmpz_mpoly_mul(t, x[3], tau, c); fmpz_mpoly_neg(t, t, c); fmpz_mpoly_add(r2.im, t, x[1], c);
    fmpz_mpoly_clear(tau, c); fmpz_mpoly_clear(t, c);
}

// g_k = det(N)^{l2} * L1^{m-k} * L2^k, L1 = N11 + N21 y, L2 = N12 + N22 y.
void build_g(CP& g, const CP& N11, const CP& N21, const CP& N12, const CP& N22, const Lambda& L, int k, long* maxterms) {
    const auto* c = g.c;
    CP y(c), L1(c), L2(c), D(c), t(c);
    fmpz_mpoly_gen(y.re, VY, c);
    cmul(t, N21, y); cadd(L1, N11, t);
    cmul(t, N22, y); cadd(L2, N12, t);
    CP a(c), b(c);
    cmul(a, N11, N22); cmul(b, N12, N21); csub(D, a, b);
    g.one();
    int m = L.m();
    for (int i = 0; i < L.l2; i++) cmul(g, g, D);
    for (int i = 0; i < m - k; i++) cmul(g, g, L1);
    for (int i = 0; i < k; i++) cmul(g, g, L2);
    if (maxterms && g.length() > *maxterms) *maxterms = g.length();
}

struct Gauss {  // Gaussian rational
    fmpq_t re, im;
    Gauss() { fmpq_init(re); fmpq_init(im); }
    ~Gauss() { fmpq_clear(re); fmpq_clear(im); }
    Gauss(const Gauss&) = delete;
    Gauss& operator=(const Gauss&) = delete;
};

}  // namespace

std::string ps_filename(const Lambda& L, int k1, int k2) {
    return "P_" + std::to_string(L.l1) + "_" + std::to_string(L.l2) + "_" + std::to_string(k1) + "_" + std::to_string(k2) + ".txt";
}

void compute_PS(const Lambda& L, const PSContext& PC, std::map<std::pair<int, int>, PSPoly*>& out, bool check_symmetry,
                PSStats* stats) {
    auto t0 = std::chrono::steady_clock::now();
    Ctx9 C9;
    const auto* c = C9.c;
    const int m = L.m(), LL = L.size();
    const auto ws = weven(L);

    // Frame vectors as polynomials.
    fmpz_mpoly_t zero, onep, gS[7];
    fmpz_mpoly_init(zero, c); fmpz_mpoly_init(onep, c); fmpz_mpoly_one(onep, c);
    int sv[7] = {V11, V21, V31, V12, V22, V32, V42};
    for (int i = 0; i < 7; i++) { fmpz_mpoly_init(gS[i], c); fmpz_mpoly_gen(gS[i], sv[i], c); }
    fmpz_mpoly_struct* e1v[4] = {onep, zero, zero, zero};
    fmpz_mpoly_struct* e2v[4] = {zero, onep, zero, zero};
    fmpz_mpoly_struct* s1v[4] = {gS[0], gS[1], gS[2], zero};
    fmpz_mpoly_struct* s2v[4] = {gS[3], gS[4], gS[5], gS[6]};

    CP NX11(c), NX21(c), NX12(c), NX22(c), NY11(c), NY21(c), NY12(c), NY22(c);
    ncolumn(NX11, NX21, e1v, c);
    ncolumn(NX12, NX22, e2v, c);
    ncolumn(NY11, NY21, s1v, c);
    ncolumn(NY12, NY22, s2v, c);

    long maxt9 = 0, maxt7 = 0;

    // X side: Xc[k1][l][p] Gaussian integers.
    std::map<int, std::vector<std::vector<std::pair<fmpz*, fmpz*>>>> Xc;
    for (int k1 : ws) {
        CP g(c);
        build_g(g, NX11, NX21, NX12, NX22, L, k1, &maxt9);
        auto& tab = Xc[k1];
        tab.assign(m + 1, std::vector<std::pair<fmpz*, fmpz*>>(LL + 1, {nullptr, nullptr}));
        for (int l = 0; l <= m; l++)
            for (int p = 0; p <= LL; p++) {
                auto* a = new fmpz; fmpz_init(a);
                auto* b = new fmpz; fmpz_init(b);
                tab[l][p] = {a, b};
            }
        ulong ex[NV9];
        fmpz_t cf;
        fmpz_init(cf);
        for (int part = 0; part < 2; part++) {
            const fmpz_mpoly_struct* P = part == 0 ? g.re : g.im;
            for (slong i = 0; i < fmpz_mpoly_length(P, c); i++) {
                fmpz_mpoly_get_term_exp_ui(ex, P, i, c);
                fmpz_mpoly_get_term_coeff_fmpz(cf, P, i, c);
                for (int v = V11; v < NV9; v++)
                    if (ex[v]) fail("compute_PS: X side depends on S");
                if ((int)ex[VY] > m || (int)ex[VT] > LL) fail("compute_PS: X side degree");
                auto& slot = tab[ex[VY]][ex[VT]];
                fmpz_add(part == 0 ? slot.first : slot.second, part == 0 ? slot.first : slot.second, cf);
            }
        }
        fmpz_clear(cf);
    }

    // 4-variable integer context for the reduction: (S11, S21, S12, S22).
    fmpz_mpoly_ctx_t c4;
    fmpz_mpoly_ctx_init(c4, 4, ORD_LEX);
    fmpz_mpoly_t R1, R2, Cp, tmp4;
    fmpz_mpoly_init(R1, c4); fmpz_mpoly_init(R2, c4); fmpz_mpoly_init(Cp, c4); fmpz_mpoly_init(tmp4, c4);
    {
        fmpz_mpoly_t a, b;
        fmpz_mpoly_init(a, c4); fmpz_mpoly_init(b, c4);
        // R1 = 1 - S11^2 - S21^2
        fmpz_mpoly_one(R1, c4);
        fmpz_mpoly_gen(a, 0, c4); fmpz_mpoly_mul(a, a, a, c4); fmpz_mpoly_sub(R1, R1, a, c4);
        fmpz_mpoly_gen(a, 1, c4); fmpz_mpoly_mul(a, a, a, c4); fmpz_mpoly_sub(R1, R1, a, c4);
        // R2 = 1 - S12^2 - S22^2
        fmpz_mpoly_one(R2, c4);
        fmpz_mpoly_gen(a, 2, c4); fmpz_mpoly_mul(a, a, a, c4); fmpz_mpoly_sub(R2, R2, a, c4);
        fmpz_mpoly_gen(a, 3, c4); fmpz_mpoly_mul(a, a, a, c4); fmpz_mpoly_sub(R2, R2, a, c4);
        // Cp = -(S11 S12 + S21 S22)
        fmpz_mpoly_gen(a, 0, c4); fmpz_mpoly_gen(b, 2, c4); fmpz_mpoly_mul(Cp, a, b, c4);
        fmpz_mpoly_gen(a, 1, c4); fmpz_mpoly_gen(b, 3, c4); fmpz_mpoly_mul(a, a, b, c4);
        fmpz_mpoly_add(Cp, Cp, a, c4); fmpz_mpoly_neg(Cp, Cp, c4);
        fmpz_mpoly_clear(a, c4); fmpz_mpoly_clear(b, c4);
    }
    auto powc = [&](std::vector<fmpz_mpoly_struct*>& cache, const fmpz_mpoly_t base, int e) -> const fmpz_mpoly_struct* {
        while ((int)cache.size() <= e) {
            auto* q = new fmpz_mpoly_struct;
            fmpz_mpoly_init(q, c4);
            if (cache.empty()) fmpz_mpoly_one(q, c4);
            else fmpz_mpoly_mul(q, cache.back(), base, c4);
            cache.push_back(q);
        }
        return cache[e];
    };
    std::vector<fmpz_mpoly_struct*> pR1, pR2, pCp;

    // Weights w_{l,p} = 2^m/(m+1) / C(m,l) * p!(L-p)!/(L+1)!  (rational, real).
    std::vector<std::vector<fmpq*>> wlp(m + 1, std::vector<fmpq*>(LL + 1));
    {
        fmpz_t f1, f2, f3, num, den;
        fmpz_init(f1); fmpz_init(f2); fmpz_init(f3); fmpz_init(num); fmpz_init(den);
        for (int l = 0; l <= m; l++)
            for (int p = 0; p <= LL; p++) {
                auto* q = new fmpq; fmpq_init(q);
                fmpz_fac_ui(f1, p); fmpz_fac_ui(f2, LL - p); fmpz_mul(num, f1, f2);
                fmpz_mul_2exp(num, num, m);
                fmpz_fac_ui(f3, LL + 1);
                fmpz_bin_uiui(f1, m, l);
                fmpz_mul(den, f3, f1);
                fmpz_mul_ui(den, den, m + 1);
                fmpq_set_fmpz_frac(q, num, den);
                wlp[l][p] = q;
            }
        fmpz_clear(f1); fmpz_clear(f2); fmpz_clear(f3); fmpz_clear(num); fmpz_clear(den);
    }

    for (int k2 : ws) {
        CP g(c);
        build_g(g, NY11, NY21, NY12, NY22, L, k2, &maxt9);
        for (int k1 : ws) {
            // c_{l,p} = w_{l,p} conj(X_{l,k1,p}); common denominator D.
            fmpz_t D;
            fmpz_init(D);
            fmpz_one(D);
            for (int l = 0; l <= m; l++)
                for (int p = 0; p <= LL; p++) fmpz_lcm(D, D, fmpq_denref(wlp[l][p]));
            // integer Gaussian cD_{l,p} = D * w * conj(X) = D*w*(Xre - i Xim)
            std::vector<std::vector<std::pair<fmpz*, fmpz*>>> cD(m + 1, std::vector<std::pair<fmpz*, fmpz*>>(LL + 1));
            fmpz_t sc;
            fmpz_init(sc);
            for (int l = 0; l <= m; l++)
                for (int p = 0; p <= LL; p++) {
                    // sc = D * w (integer since D is a multiple of den(w))
                    fmpz_divexact(sc, D, fmpq_denref(wlp[l][p]));
                    fmpz_mul(sc, sc, fmpq_numref(wlp[l][p]));
                    auto* a = new fmpz; fmpz_init(a);
                    auto* b = new fmpz; fmpz_init(b);
                    fmpz_mul(a, sc, Xc[k1][l][p].first);
                    fmpz_mul(b, sc, Xc[k1][l][p].second);
                    fmpz_neg(b, b);
                    cD[l][p] = {a, b};
                }
            fmpz_clear(sc);

            // F*D in 7 variables (S11,S21,S31,S12,S22,S32,S42) = 9-var exps minus y, tau.
            fmpz_mpoly_ctx_t c7;
            fmpz_mpoly_ctx_init(c7, 7, ORD_LEX);
            fmpz_mpoly_t Fre, Fim;
            fmpz_mpoly_init(Fre, c7); fmpz_mpoly_init(Fim, c7);
            ulong ex[NV9], e7[7];
            fmpz_t cf, t;
            fmpz_init(cf); fmpz_init(t);
            for (int part = 0; part < 2; part++) {
                const fmpz_mpoly_struct* P = part == 0 ? g.re : g.im;
                for (slong i = 0; i < fmpz_mpoly_length(P, c); i++) {
                    fmpz_mpoly_get_term_exp_ui(ex, P, i, c);
                    int l = (int)ex[VY], p = (int)ex[VT];
                    if (l > m || p > LL) fail("compute_PS: Y side degree");
                    const auto& cc = cD[l][p];
                    if (fmpz_is_zero(cc.first) && fmpz_is_zero(cc.second)) continue;
                    fmpz_mpoly_get_term_coeff_fmpz(cf, P, i, c);
                    for (int v = 0; v < 7; v++) e7[v] = ex[V11 + v];
                    // (cr + i ci) * (cf or i*cf)
                    if (part == 0) {
                        fmpz_mul(t, cc.first, cf); fmpz_mpoly_push_term_fmpz_ui(Fre, t, e7, c7);
                        fmpz_mul(t, cc.second, cf); fmpz_mpoly_push_term_fmpz_ui(Fim, t, e7, c7);
                    } else {
                        fmpz_mul(t, cc.second, cf); fmpz_neg(t, t); fmpz_mpoly_push_term_fmpz_ui(Fre, t, e7, c7);
                        fmpz_mul(t, cc.first, cf); fmpz_mpoly_push_term_fmpz_ui(Fim, t, e7, c7);
                    }
                }
            }
            fmpz_clear(cf); fmpz_clear(t);
            fmpz_mpoly_sort_terms(Fre, c7); fmpz_mpoly_combine_like_terms(Fre, c7);
            fmpz_mpoly_sort_terms(Fim, c7); fmpz_mpoly_combine_like_terms(Fim, c7);
            long len7 = fmpz_mpoly_length(Fre, c7);
            if (len7 > maxt7) maxt7 = len7;
            if (!fmpz_mpoly_is_zero(Fim, c7))
                fail("compute_PS: imaginary part not zero for lambda=(" + std::to_string(L.l1) + "," +
                     std::to_string(L.l2) + ") k1=" + std::to_string(k1) + " k2=" + std::to_string(k2));

            // Group by lower exponents (S31, S32, S42) -> top polynomial in 4 vars.
            std::map<std::tuple<int, int, int>, fmpz_mpoly_struct*> groups;
            ulong e4[4];
            for (slong i = 0; i < fmpz_mpoly_length(Fre, c7); i++) {
                fmpz_mpoly_get_term_exp_ui(e7, Fre, i, c7);
                if (e7[6] % 2 == 1) continue;  // family average: odd in S42 cancels
                auto key = std::make_tuple((int)e7[2], (int)e7[5], (int)e7[6]);
                auto it = groups.find(key);
                if (it == groups.end()) {
                    auto* q = new fmpz_mpoly_struct;
                    fmpz_mpoly_init(q, c4);
                    it = groups.emplace(key, q).first;
                }
                e4[0] = e7[0]; e4[1] = e7[1]; e4[2] = e7[3]; e4[3] = e7[4];
                fmpz_mpoly_push_term_fmpz_ui(it->second, fmpz_mpoly_term_coeff_ref(Fre, i, c7), e4, c4);
            }
            fmpz_mpoly_clear(Fre, c7); fmpz_mpoly_clear(Fim, c7);
            fmpz_mpoly_ctx_clear(c7);

            fmpz_mpoly_t res, contrib;
            fmpz_mpoly_init(res, c4); fmpz_mpoly_init(contrib, c4);
            std::map<std::pair<int, int>, fmpz_mpoly_struct*> garbage;
            fmpz_t bin;
            fmpz_init(bin);
            for (auto& [key, T] : groups) {
                fmpz_mpoly_sort_terms(T, c4);
                fmpz_mpoly_combine_like_terms(T, c4);
                auto [cc, f, gg] = key;
                int h = gg / 2;
                for (int j = 0; j <= h; j++) {
                    // T * C(h,j) (-1)^j R2^{h-j}
                    fmpz_bin_uiui(bin, h, j);
                    if (j % 2) fmpz_neg(bin, bin);
                    fmpz_mpoly_mul(contrib, T, powc(pR2, R2, h - j), c4);
                    fmpz_mpoly_scalar_mul_fmpz(contrib, contrib, bin, c4);
                    int fp = f + 2 * j;
                    int k = std::min(cc, fp);
                    int a = cc - k, b = fp - k;
                    fmpz_mpoly_mul(contrib, contrib, powc(pCp, Cp, k), c4);
                    if (b > 0 || a % 2 == 1) {
                        auto key2 = std::make_pair(a, b);
                        auto it = garbage.find(key2);
                        if (it == garbage.end()) {
                            auto* q = new fmpz_mpoly_struct;
                            fmpz_mpoly_init(q, c4);
                            it = garbage.emplace(key2, q).first;
                        }
                        fmpz_mpoly_add(it->second, it->second, contrib, c4);
                    } else {
                        fmpz_mpoly_mul(contrib, contrib, powc(pR1, R1, a / 2), c4);
                        fmpz_mpoly_add(res, res, contrib, c4);
                    }
                }
                fmpz_mpoly_clear(T, c4);
                delete T;
            }
            fmpz_clear(bin);
            bool garbage_ok = true;
            for (auto& [k, G] : garbage) {
                if (!fmpz_mpoly_is_zero(G, c4)) garbage_ok = false;
                fmpz_mpoly_clear(G, c4);
                delete G;
            }
            if (!garbage_ok)
                fail("compute_PS: O(2) reduction left lower-entry terms for lambda=(" + std::to_string(L.l1) + "," +
                     std::to_string(L.l2) + ") k1=" + std::to_string(k1) + " k2=" + std::to_string(k2));

            // P = res / D as fmpq_mpoly in the same variable order.
            auto* P = new PSPoly(PC);
            fmpq_t q;
            fmpq_init(q);
            for (slong i = 0; i < fmpz_mpoly_length(res, c4); i++) {
                fmpz_mpoly_get_term_exp_ui(e4, res, i, c4);
                fmpq_set_fmpz_frac(q, fmpz_mpoly_term_coeff_ref(res, i, c4), D);
                fmpq_mpoly_push_term_fmpq_ui(P->p, q, e4, PC.ctx);
            }
            fmpq_clear(q);
            fmpq_mpoly_sort_terms(P->p, PC.ctx);
            fmpq_mpoly_combine_like_terms(P->p, PC.ctx);
            fmpz_mpoly_clear(res, c4); fmpz_mpoly_clear(contrib, c4);
            for (auto& row : cD)
                for (auto& pr : row) { fmpz_clear(pr.first); fmpz_clear(pr.second); delete pr.first; delete pr.second; }
            fmpz_clear(D);
            auto key = std::make_pair(k1, k2);
            if (out.count(key)) { delete out[key]; }
            out[key] = P;
        }
    }

    if (check_symmetry) {
        // P_{k1,k2}(S) == P_{k2,k1}(S^T): swap S21 <-> S12 (variables 1 and 2).
        for (int k1 : ws)
            for (int k2 : ws) {
                if (k1 < k2) continue;
                PSPoly A(PC);
                const fmpq_mpoly_struct* B = out.at({k2, k1})->p;
                ulong e[4];
                fmpq_t q;
                fmpq_init(q);
                for (slong i = 0; i < fmpq_mpoly_length(B, PC.ctx); i++) {
                    fmpq_mpoly_get_term_exp_ui(e, B, i, PC.ctx);
                    std::swap(e[1], e[2]);
                    fmpq_mpoly_get_term_coeff_fmpq(q, B, i, PC.ctx);
                    fmpq_mpoly_push_term_fmpq_ui(A.p, q, e, PC.ctx);
                }
                fmpq_clear(q);
                fmpq_mpoly_sort_terms(A.p, PC.ctx);
                fmpq_mpoly_combine_like_terms(A.p, PC.ctx);
                if (!fmpq_mpoly_equal(A.p, out.at({k1, k2})->p, PC.ctx))
                    fail("compute_PS: symmetry P_{k1,k2}(S) = P_{k2,k1}(S^T) fails for lambda=(" + std::to_string(L.l1) +
                         "," + std::to_string(L.l2) + ") k1=" + std::to_string(k1) + " k2=" + std::to_string(k2));
            }
    }

    for (auto& [k, tab] : Xc)
        for (auto& row : tab)
            for (auto& pr : row) { fmpz_clear(pr.first); fmpz_clear(pr.second); delete pr.first; delete pr.second; }
    for (auto& row : wlp)
        for (auto* q : row) { fmpq_clear(q); delete q; }
    for (auto* v : {&pR1, &pR2, &pCp})
        for (auto* q : *v) { fmpz_mpoly_clear(q, c4); delete q; }
    fmpz_mpoly_clear(R1, c4); fmpz_mpoly_clear(R2, c4); fmpz_mpoly_clear(Cp, c4); fmpz_mpoly_clear(tmp4, c4);
    fmpz_mpoly_ctx_clear(c4);
    for (int i = 0; i < 7; i++) fmpz_mpoly_clear(gS[i], c);
    fmpz_mpoly_clear(zero, c); fmpz_mpoly_clear(onep, c);
    if (stats) {
        stats->max_terms_9var = std::max(stats->max_terms_9var, maxt9);
        stats->max_terms_7var = std::max(stats->max_terms_7var, maxt7);
        stats->seconds += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    }
}

void write_PS(const std::string& path, const PSPoly& P) {
    std::string tmp = path + ".tmp";
    {
        std::ofstream f(tmp);
        if (!f) fail("cannot write " + tmp);
        ulong e[4];
        fmpq_t q;
        fmpq_init(q);
        for (slong i = 0; i < fmpq_mpoly_length(P.p, P.C->ctx); i++) {
            fmpq_mpoly_get_term_exp_ui(e, P.p, i, P.C->ctx);
            fmpq_mpoly_get_term_coeff_fmpq(q, P.p, i, P.C->ctx);
            char* s = fmpz_get_str(nullptr, 10, fmpq_numref(q));
            f << e[0] << ' ' << e[1] << ' ' << e[2] << ' ' << e[3] << ' ' << s;
            flint_free(s);
            if (!fmpz_is_one(fmpq_denref(q))) {
                s = fmpz_get_str(nullptr, 10, fmpq_denref(q));
                f << "//" << s;
                flint_free(s);
            }
            f << '\n';
        }
        fmpq_clear(q);
        f << "# end " << fmpq_mpoly_length(P.p, P.C->ctx) << '\n';
        if (!f.good()) fail("write error on " + tmp);
    }
    if (std::rename(tmp.c_str(), path.c_str()) != 0) fail("cannot rename " + tmp);
}

void read_PS(const std::string& path, PSPoly& P) {
    std::ifstream f(path);
    if (!f) fail("cannot open " + path);
    std::string s;
    fmpq_mpoly_zero(P.p, P.C->ctx);
    fmpq_t q;
    fmpq_init(q);
    long nterms = 0;
    bool ended = false;
    long lineno = 0;
    while (std::getline(f, s)) {
        lineno++;
        if (ended) { fmpq_clear(q); fail(path + ": data after end marker"); }
        auto tok = split_ws(s);
        if (tok.size() == 3 && tok[0] == "#" && tok[1] == "end") {
            long n;
            if (!parse_long(tok[2], n) || n != nterms) { fmpq_clear(q); fail(path + ": end marker count mismatch"); }
            ended = true;
            continue;
        }
        if (tok.size() != 5) { fmpq_clear(q); fail(path + ":" + std::to_string(lineno) + ": expected 5 fields"); }
        ulong e[4];
        for (int v = 0; v < 4; v++) {
            long x;
            if (!parse_long(tok[v], x) || x < 0 || x > 1000) { fmpq_clear(q); fail(path + ": bad exponent"); }
            e[v] = (ulong)x;
        }
        if (!parse_fmpq(tok[4], q)) { fmpq_clear(q); fail(path + ": bad coefficient"); }
        fmpq_mpoly_push_term_fmpq_ui(P.p, q, e, P.C->ctx);
        nterms++;
    }
    fmpq_clear(q);
    // A truncated file (no end marker) proves nothing.
    if (!ended) fail(path + ": missing end marker (truncated file?)");
    fmpq_mpoly_sort_terms(P.p, P.C->ctx);
    fmpq_mpoly_combine_like_terms(P.p, P.C->ctx);
}

}  // namespace b24
