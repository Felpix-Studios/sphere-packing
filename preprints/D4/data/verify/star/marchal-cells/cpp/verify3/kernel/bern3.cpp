// bern3.cpp: implementation of bern3.hpp. See ../NOTES-A.md for the semantics and README.md for the tests.
//
// Error model of the double tier (round to nearest, no FMA: compiled with -ffp-contract=off, no fast-math, the
// rounding mode is never changed). A DTensor holds doubles c_i and one bound E with |true_i - c_i| <= E for all i.
// U = 2^-53 is the unit roundoff, ETA = 2^-1074 the smallest subnormal. Facts used:
//   (F1) fl(a + b) = (a + b)(1 + d), |d| <= U, if no overflow (a subnormal sum is exact).
//   (F2) fl(a * b) = a b (1 + d) + e, |d| <= U, |e| <= ETA, if no overflow.
//   (F3) for a, b >= 0: up_add(a, b) = nextafter(fl(a + b), +inf) >= a + b, up_mul likewise >= a b.
//   (F4) recursive summation of k products: |fl(sum m_j c_j) - sum m_j c_j| <= gamma_k sum |m_j c_j| + 2 k ETA,
//        gamma_k = k U / (1 - k U) <= k U (1 + 2^-40) for k <= 2^12.
// Overflow gives inf or NaN; every test checks that all c_i and E are finite before it accepts.
// Every bound below is computed with up_add / up_mul, so it is an upper bound of the exact expression.
#include "bern3.hpp"

#include <flint/fmpz.h>

#include <algorithm>
#include <atomic>
#include <cfloat>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <map>
#include <thread>

namespace bern3 {

#ifdef BERN3_TRACE
TraceFn g_trace = nullptr;     // audit builds only (audit/trace_run.cpp); the production build has no hook
#endif

// ----------------------------------------------------------------------------------------------------------------
// Small RAII helpers
// ----------------------------------------------------------------------------------------------------------------
namespace {

struct Arb {
    arb_t v;
    Arb() { arb_init(v); }
    ~Arb() { arb_clear(v); }
    Arb(const Arb&) = delete;
    Arb& operator=(const Arb&) = delete;
};
struct Arf {
    arf_t v;
    Arf() { arf_init(v); }
    ~Arf() { arf_clear(v); }
    Arf(const Arf&) = delete;
    Arf& operator=(const Arf&) = delete;
};
struct Fmpq {
    fmpq_t v;
    Fmpq() { fmpq_init(v); }
    ~Fmpq() { fmpq_clear(v); }
    Fmpq(const Fmpq&) = delete;
    Fmpq& operator=(const Fmpq&) = delete;
};
struct Fmpz {
    fmpz_t v;
    Fmpz() { fmpz_init(v); }
    ~Fmpz() { fmpz_clear(v); }
    Fmpz(const Fmpz&) = delete;
    Fmpz& operator=(const Fmpz&) = delete;
};
// Owning arb vector.
struct ArbVec {
    arb_ptr a = nullptr;
    slong n = 0;
    ArbVec() = default;
    explicit ArbVec(slong n_) : a(n_ ? _arb_vec_init(n_) : nullptr), n(n_) {}
    ~ArbVec() { if (a) _arb_vec_clear(a, n); }
    ArbVec(const ArbVec&) = delete;
    ArbVec& operator=(const ArbVec&) = delete;
    ArbVec(ArbVec&& o) noexcept : a(o.a), n(o.n) { o.a = nullptr; o.n = 0; }
    ArbVec& operator=(ArbVec&& o) noexcept {
        if (this != &o) { if (a) _arb_vec_clear(a, n); a = o.a; n = o.n; o.a = nullptr; o.n = 0; }
        return *this;
    }
};

constexpr double U = 0x1p-53;
constexpr double ETA = 0x1p-1074;
// Per-step constants of the de Casteljau bound (proof: ../PROOF-double-tier.md, Lemma B). A chain of k <= deg
// steps has total rounding error at most M ((1 + U)^k - 1) + k ETA <= k (g M + ETA) if ((1 + U)^k - 1) / k <= g.
//   U_GROW32 = U (1 + 2^-49): holds for k <= 32 (checked in exact arithmetic by tests/proof_margins.py).
//   U_GROW64 = U (1 + 2^-45): holds for k <= 64.
// The original code used U (1 + 2^-49) for every degree up to 63, with a comment claiming 2^-45; for deg >= 33 that
// was not proved (verify3-proof, 2026-12-03). Degrees <= 32 keep the old constant, so their results do not change.
constexpr double U_GROW32 = 0x1.0000000000008p-53;
constexpr double U_GROW64 = 0x1.0000000000080p-53;

inline double up_add(double a, double b) { return std::nextafter(a + b, INFINITY); }   // a, b >= 0
inline double up_mul(double a, double b) { return std::nextafter(a * b, INFINITY); }   // a, b >= 0

double d_near(arb_srcptr x) { return arf_get_d(arb_midref(x), ARF_RND_NEAR); }   // Python float(x.mid())

// Exact binomial as fmpz.
void binom(fmpz_t r, ulong n, ulong k) {
    if (k > n) fmpz_zero(r);
    else fmpz_bin_uiui(r, n, k);
}

}  // namespace

// ----------------------------------------------------------------------------------------------------------------
// ArbTensor, Real
// ----------------------------------------------------------------------------------------------------------------
ArbTensor::ArbTensor(int n0, int n1, int n2) {
    if (n0 < 1 || n1 < 1 || n2 < 1) throw std::invalid_argument("ArbTensor: dimensions must be >= 1");
    n[0] = n0; n[1] = n1; n[2] = n2;
    a = _arb_vec_init(size());
}
ArbTensor::ArbTensor(const ArbTensor& o) {
    std::memcpy(n, o.n, sizeof n);
    if (o.a) { a = _arb_vec_init(size()); _arb_vec_set(a, o.a, size()); }
}
ArbTensor& ArbTensor::operator=(const ArbTensor& o) {
    if (this != &o) { ArbTensor t(o); *this = std::move(t); }
    return *this;
}
ArbTensor::ArbTensor(ArbTensor&& o) noexcept : a(o.a) {
    std::memcpy(n, o.n, sizeof n);
    o.a = nullptr; o.n[0] = o.n[1] = o.n[2] = 0;
}
ArbTensor& ArbTensor::operator=(ArbTensor&& o) noexcept {
    if (this != &o) {
        if (a) _arb_vec_clear(a, size());
        a = o.a; std::memcpy(n, o.n, sizeof n);
        o.a = nullptr; o.n[0] = o.n[1] = o.n[2] = 0;
    }
    return *this;
}
ArbTensor::~ArbTensor() { if (a) _arb_vec_clear(a, size()); }

Real::Real() : exact_(true) { fmpq_init(q_); arb_init(x_); }
Real Real::rational(const fmpq_t q) {
    Real r;
    fmpq_set(r.q_, q);
    arb_set_fmpq(r.x_, q, PREC);
    return r;
}
Real Real::rational(slong p, ulong q) {
    Fmpq t;
    fmpq_set_si(t.v, p, q);
    return rational(t.v);
}
Real Real::ball(const arb_t x) {
    Real r;
    r.exact_ = false;
    arb_set(r.x_, x);
    return r;
}
Real::Real(const Real& o) : exact_(o.exact_) {
    fmpq_init(q_); arb_init(x_);
    fmpq_set(q_, o.q_); arb_set(x_, o.x_);
}
Real& Real::operator=(const Real& o) {
    if (this != &o) { exact_ = o.exact_; fmpq_set(q_, o.q_); arb_set(x_, o.x_); }
    return *this;
}
Real::~Real() { fmpq_clear(q_); arb_clear(x_); }
std::string Real::str() const {
    char* s = exact_ ? fmpq_get_str(nullptr, 10, q_) : arb_get_str(x_, 66, 0);   // Python f'{x}' at 224 bits
    std::string r(s);
    flint_free(s);
    return r;
}
Real Real::midpoint(const Real& a, const Real& b) {
    Real r;
    if (a.exact_ && b.exact_) {
        fmpq_add(r.q_, a.q_, b.q_);
        fmpq_div_2exp(r.q_, r.q_, 1);
        arb_set_fmpq(r.x_, r.q_, PREC);
    } else {
        r.exact_ = false;
        arb_add(r.x_, a.x_, b.x_, PREC);
        arb_mul_2exp_si(r.x_, r.x_, -1);
    }
    return r;
}

// ----------------------------------------------------------------------------------------------------------------
// 224-bit building blocks
// ----------------------------------------------------------------------------------------------------------------
namespace {

// Strides of a mode product along axis: outer * n[axis] * inner.
void strides(const int n[3], int axis, size_t& outer, size_t& inner) {
    outer = 1; inner = 1;
    for (int k = 0; k < axis; ++k) outer *= n[k];
    for (int k = axis + 1; k < 3; ++k) inner *= n[k];
}

// out = M applied along axis; M is rows x n[axis], row-major.
ArbTensor mode_mul_arb(const ArbTensor& T, arb_srcptr M, int rows, int axis) {
    int m[3] = {T.n[0], T.n[1], T.n[2]};
    m[axis] = rows;
    ArbTensor out(m[0], m[1], m[2]);
    size_t outer, inner;
    strides(T.n, axis, outer, inner);
    const int na = T.n[axis];
    for (size_t o = 0; o < outer; ++o)
        for (int i = 0; i < rows; ++i)
            for (size_t in = 0; in < inner; ++in)
                arb_dot(out.a + (o * rows + i) * inner + in, nullptr, 0, M + (size_t)i * na, 1,
                        T.a + o * na * inner + in, (slong)inner, na, PREC);
    return out;
}

// Monomial -> Bernstein matrix on [lo, hi] (Python mono_to_bern_1d_arb), n x n with n = deg + 1:
// M[i][k] = sum_{j <= min(i, k)} C(i, j) C(k, j) / C(deg, j) lo^(k - j) span^j, span = hi - lo.
// Rational coefficient table c[(i * n + k) * n + j] = C(i, j) C(k, j) / C(deg, j) at PREC, cached per thread.
const ArbVec& m2b_table(int deg) {
    thread_local std::map<int, ArbVec> cache;
    auto it = cache.find(deg);
    if (it != cache.end()) return it->second;
    const int n = deg + 1;
    ArbVec c((slong)n * n * n);
    Fmpz a, b, d;
    Fmpq q;
    for (int i = 0; i < n; ++i)
        for (int k = 0; k < n; ++k)
            for (int j = 0; j <= std::min(i, k); ++j) {
                binom(a.v, i, j); binom(b.v, k, j); binom(d.v, deg, j);
                fmpz_mul(a.v, a.v, b.v);
                fmpq_set_fmpz_frac(q.v, a.v, d.v);
                arb_set_fmpq(c.a + ((size_t)i * n + k) * n + j, q.v, PREC);
            }
    return cache.emplace(deg, std::move(c)).first->second;
}

ArbVec mono_to_bern_1d(int deg, arb_srcptr lo, arb_srcptr hi) {
    const int n = deg + 1;
    ArbVec M(n * n), lop(n), spp(n), P((slong)n * n);
    Arb span;
    arb_sub(span.v, hi, lo, PREC);
    arb_one(lop.a); arb_one(spp.a);
    for (int p = 1; p < n; ++p) {
        arb_mul(lop.a + p, lop.a + p - 1, lo, PREC);
        arb_mul(spp.a + p, spp.a + p - 1, span.v, PREC);
    }
    for (int k = 0; k < n; ++k)                                   // P[k][j] = lo^(k - j) span^j
        for (int j = 0; j <= k; ++j) arb_mul(P.a + (size_t)k * n + j, lop.a + (k - j), spp.a + j, PREC);
    const ArbVec& c = m2b_table(deg);
    for (int i = 0; i < n; ++i)
        for (int k = 0; k < n; ++k)
            arb_dot(M.a + (size_t)i * n + k, nullptr, 0, c.a + ((size_t)i * n + k) * n, 1, P.a + (size_t)k * n, 1,
                    std::min(i, k) + 1, PREC);
    return M;
}

// Degree elevation matrix from degree a to degree b (b >= a): (b+1) x (a+1),
// W[k][j] = C(a, j) C(b - a, k - j) / C(b, k).
ArbVec elevation_matrix(int a, int b) {
    ArbVec W((b + 1) * (a + 1));
    Fmpz x, y, z;
    Fmpq q;
    for (int k = 0; k <= b; ++k)
        for (int j = 0; j <= a; ++j) {
            arb_ptr e = W.a + k * (a + 1) + j;
            if (k - j < 0 || k - j > b - a) { arb_zero(e); continue; }
            binom(x.v, a, j); binom(y.v, b - a, k - j); binom(z.v, b, k);
            fmpz_mul(x.v, x.v, y.v);
            fmpq_set_fmpz_frac(q.v, x.v, z.v);
            arb_set_fmpq(e, q.v, PREC);
        }
    return W;
}

// Python clip_right_1d_arb: entry (i, j) = comb(i, j) * t^j * (1 - t)^(i - j), j <= i.
ArbVec clip_matrix_arb(int deg, const fmpq_t t) {
    const int n = deg + 1;
    ArbVec M(n * n), tp(n), omtp(n);
    Arb ta, omt, cij;
    arb_set_fmpq(ta.v, t, PREC);
    arb_one(omt.v);
    arb_sub(omt.v, omt.v, ta.v, PREC);
    arb_one(tp.a); arb_one(omtp.a);
    for (int p = 1; p < n; ++p) {
        arb_mul(tp.a + p, tp.a + p - 1, ta.v, PREC);
        arb_mul(omtp.a + p, omtp.a + p - 1, omt.v, PREC);
    }
    Fmpz b;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            arb_ptr e = M.a + i * n + j;
            if (j > i) { arb_zero(e); continue; }
            binom(b.v, i, j);
            arb_set_fmpz(cij.v, b.v);
            arb_mul(e, cij.v, tp.a + j, PREC);
            arb_mul(e, e, omtp.a + (i - j), PREC);
        }
    return M;
}

// Python decasteljau_fmpq: exact dyadic left/right bisection matrices.
void decasteljau_arb(int deg, ArbVec& L, ArbVec& R) {
    const int n = deg + 1;
    L = ArbVec(n * n);
    R = ArbVec(n * n);
    Fmpz b;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            binom(b.v, i, j);
            arb_set_fmpz(L.a + i * n + j, b.v);
            arb_mul_2exp_si(L.a + i * n + j, L.a + i * n + j, -i);
        }
        for (int j = i; j < n; ++j) {
            binom(b.v, deg - i, j - i);
            arb_set_fmpz(R.a + i * n + j, b.v);
            arb_mul_2exp_si(R.a + i * n + j, R.a + i * n + j, -(deg - i));
        }
    }
}

// Python's lambda proposal from float mids. Returns false where Python returns False, or where Python would raise
// (non-finite lambda): neither ever accepts. r is the integer max(1, round(lam * 2^30)) as a double.
bool propose_lambda(const double* t, const double* g, size_t N, double& r) {
    double lo = 0.0, hi = INFINITY;
    bool neg = false;
    for (size_t i = 0; i < N; ++i) {
        const double tv = t[i], gv = g[i];
        if (gv < -1e-15) {
            neg = true;
            if (tv > 0.0) { double v = -tv / gv; if (v > lo) lo = v; }          // Python max(lo, v)
        } else if (tv > 0.0) {
            return false;
        } else if (gv > 1e-15) {
            double v = -tv / gv; if (v < hi) hi = v;                            // Python min(hi, v)
        }
    }
    if (!neg || !(lo < hi)) return false;
    const double lam = hi < 1e12 ? 0.5 * (lo + hi) : lo + 1.0;
    const double x = lam * 1073741824.0;
    // The Python reference ends here with OverflowError (int(round(inf))) or ValueError (NaN): no certificate.
    // Do the same: the run ends with an internal error instead of bisecting on (review-cat3, class LAMBDA-OVERFLOW).
    if (!std::isfinite(x)) throw std::overflow_error("s_procedure: lam * 2^30 is not finite");
    double rr = std::nearbyint(x);       // default rounding mode: ties to even, as Python round()
    if (!(rr >= 1.0)) rr = 1.0;          // Python max(1, ...)
    r = rr;
    return true;
}

}  // namespace

ArbTensor mono_to_bern_arb_x(const ArbTensor& C, arb_srcptr lo[3], arb_srcptr hi[3]) {
    ArbTensor T = C;
    for (int ax = 0; ax < 3; ++ax) {
        ArbVec M = mono_to_bern_1d(C.n[ax] - 1, lo[ax], hi[ax]);
        T = mode_mul_arb(T, M.a, C.n[ax], ax);
    }
    return T;
}

ArbTensor mono_to_bern_arb(const ArbTensor& C, const Real lo[3], const Real hi[3]) {
    arb_srcptr l[3] = {lo[0].x(), lo[1].x(), lo[2].x()};
    arb_srcptr h[3] = {hi[0].x(), hi[1].x(), hi[2].x()};
    return mono_to_bern_arb_x(C, l, h);
}

void bisect_arb(const ArbTensor& T, int axis, ArbTensor& Lt, ArbTensor& Rt) {
    ArbVec L, R;
    decasteljau_arb(T.n[axis] - 1, L, R);
    Lt = mode_mul_arb(T, L.a, T.n[axis], axis);
    Rt = mode_mul_arb(T, R.a, T.n[axis], axis);
}

ArbTensor clip_right_arb(const ArbTensor& T, int axis, const fmpq_t t) {
    ArbVec M = clip_matrix_arb(T.n[axis] - 1, t);
    return mode_mul_arb(T, M.a, T.n[axis], axis);
}

ArbTensor elevate_arb(const ArbTensor& T, const int to[3]) {
    ArbTensor X = T;
    for (int ax = 0; ax < 3; ++ax) {
        if (to[ax] < T.n[ax]) throw std::invalid_argument("elevate: target degree below source degree");
        if (to[ax] == T.n[ax]) continue;
        ArbVec W = elevation_matrix(T.n[ax] - 1, to[ax] - 1);
        X = mode_mul_arb(X, W.a, to[ax], ax);
    }
    return X;
}

bool s_procedure_arb(const ArbTensor& T, const ArbTensor& G) {
    const size_t N = T.size();
    if (G.size() != N) throw std::invalid_argument("s_procedure: shapes differ");
    std::vector<double> tv(N), gv(N);
    for (size_t i = 0; i < N; ++i) { tv[i] = d_near(T.a + i); gv[i] = d_near(G.a + i); }
    double r;
    if (!propose_lambda(tv.data(), gv.data(), N, r)) return false;
    Arb lam, s;
    arb_set_d(lam.v, r);                        // r is an integer-valued double: exact
    arb_mul_2exp_si(lam.v, lam.v, -30);
    for (size_t i = 0; i < N; ++i) {
        arb_mul(s.v, lam.v, G.a + i, PREC);     // Python: t + lam_a * g
        arb_add(s.v, T.a + i, s.v, PREC);
        if (!arb_is_nonpositive(s.v)) return false;   // == (..).upper() <= 0
    }
    return true;
}

// ----------------------------------------------------------------------------------------------------------------
// Double tier
// ----------------------------------------------------------------------------------------------------------------
namespace {

struct ScanD {
    double max = -INFINITY, maxabs = 0.0;
    bool finite = true;
};
ScanD scan(const DTensor& T) {
    ScanD s;
    double mx = -INFINITY, ma = 0.0, z = 0.0;
    const double* c = T.c.data();
    const size_t N = T.c.size();
    for (size_t i = 0; i < N; ++i) {
        const double v = c[i];
        z += v - v;                          // NaN iff some entry is inf or NaN
        mx = v > mx ? v : mx;
        const double a = std::fabs(v);
        ma = a > ma ? a : ma;
    }
    s.max = mx; s.maxabs = ma;
    s.finite = (z == 0.0) && std::isfinite(T.E);
    return s;
}

// A double matrix with entrywise error: |W_true - m| <= e entrywise, W_true >= 0.
struct DMat {
    int rows = 0, cols = 0;
    std::vector<double> m, e;
    double S = 0.0;    // >= max_i sum_j W_true[i][j]
    double Er = 0.0;   // >= max_i sum_j e[i][j]
    std::vector<int> jlo, jhi;   // row i: m[i][j] == 0 outside [jlo, jhi) (skipping exact zero terms is exact)
    bool ok = false;
};
DMat dmat_from_arb(arb_srcptr W, int rows, int cols) {
    DMat D;
    D.rows = rows; D.cols = cols;
    D.m.resize((size_t)rows * cols);
    D.e.resize((size_t)rows * cols);
    Arb d;
    Arf ub;
    bool ok = true;
    for (int i = 0; i < rows; ++i) {
        double rs = 0.0, re = 0.0;
        for (int j = 0; j < cols; ++j) {
            arb_srcptr w = W + (size_t)i * cols + j;
            const double m = d_near(w);
            arb_set_d(d.v, m);
            arb_sub(d.v, w, d.v, PREC);
            arb_get_abs_ubound_arf(ub.v, d.v, 53);
            const double e = arf_get_d(ub.v, ARF_RND_UP);
            if (!std::isfinite(m) || !std::isfinite(e) || m < 0.0) ok = false;
            D.m[(size_t)i * cols + j] = m;
            D.e[(size_t)i * cols + j] = e;
            rs = up_add(rs, up_add(m, e));
            re = up_add(re, e);
        }
        D.S = std::max(D.S, rs);
        D.Er = std::max(D.Er, re);
        int lo = cols, hi = 0;
        for (int j = 0; j < cols; ++j)
            if (D.m[(size_t)i * cols + j] != 0.0) { lo = std::min(lo, j); hi = j + 1; }
        if (lo > hi) lo = hi;
        D.jlo.push_back(lo);
        D.jhi.push_back(hi);
    }
    D.ok = ok && std::isfinite(D.S) && std::isfinite(D.Er);
    return D;
}

// out = W applied along axis, with the error bound
//   E' = S E + Mc Er + gamma_k Mc S + 2 k ETA,
// from |sum W x - fl(sum m c)| <= sum W |x - c| + sum |W - m| |c| + |sum m c - fl(sum m c)| and (F4), k = cols.
DTensor mode_mul_d(const DTensor& T, const DMat& W, int axis) {
    DTensor out;
    std::memcpy(out.n, T.n, sizeof out.n);
    out.n[axis] = W.rows;
    out.c.assign((size_t)out.n[0] * out.n[1] * out.n[2], 0.0);
    const ScanD s = scan(T);
    if (!W.ok || !s.finite || W.cols != T.n[axis] || W.cols > 4096) { out.E = INFINITY; return out; }
    size_t outer, inner;
    strides(T.n, axis, outer, inner);
    const int na = T.n[axis], rows = W.rows;
    if (inner == 1) {
        for (size_t o = 0; o < outer; ++o) {
            const double* x = T.c.data() + o * na;
            double* y = out.c.data() + o * rows;
            for (int i = 0; i < rows; ++i) {
                const double* mi = W.m.data() + (size_t)i * na;
                double acc = 0.0;
                for (int j = W.jlo[i]; j < W.jhi[i]; ++j) acc = acc + mi[j] * x[j];
                y[i] = acc;
            }
        }
    } else for (size_t o = 0; o < outer; ++o) {
        const double* x = T.c.data() + o * na * inner;
        double* y = out.c.data() + o * rows * inner;
        for (int i = 0; i < rows; ++i) {
            const double* mi = W.m.data() + (size_t)i * na;
            double* yi = y + (size_t)i * inner;
            for (size_t in = 0; in < inner; ++in) yi[in] = 0.0;
            for (int j = W.jlo[i]; j < W.jhi[i]; ++j) {
                const double w = mi[j];
                const double* xj = x + (size_t)j * inner;
                for (size_t in = 0; in < inner; ++in) yi[in] = yi[in] + w * xj[in];
            }
        }
    }
    const double k = (double)na;
    const double gamma = up_mul(up_mul(k, U), 1.0 + 0x1p-40);
    double E = up_mul(W.S, T.E);
    E = up_add(E, up_mul(s.maxabs, W.Er));
    E = up_add(E, up_mul(up_mul(gamma, s.maxabs), W.S));
    E = up_add(E, up_mul(2.0 * k, ETA));
    out.E = E;
    return out;
}

}  // namespace

bool to_double(const ArbTensor& T, DTensor& D) {
    std::memcpy(D.n, T.n, sizeof D.n);
    const size_t N = T.size();
    D.c.resize(N);
    D.E = 0.0;
    Arb d;
    Arf ub;
    for (size_t i = 0; i < N; ++i) {
        const double m = d_near(T.a + i);
        if (!std::isfinite(m)) { D.E = INFINITY; return false; }
        arb_set_d(d.v, m);
        arb_sub(d.v, T.a + i, d.v, PREC);           // |true - m| <= |d|
        arb_get_abs_ubound_arf(ub.v, d.v, 53);
        const double e = arf_get_d(ub.v, ARF_RND_UP);
        if (!std::isfinite(e)) { D.E = INFINITY; return false; }
        D.c[i] = m;
        D.E = std::max(D.E, e);
    }
    return true;
}

// de Casteljau bisection at t = 1/2. Each step computes (a + b) * 0.5; by (F1) and exact halving (up to ETA / 2 on
// underflow) its rounding error is <= U B + ETA / 2, where B bounds the computed values of the previous level, and
// B_l <= (1 + U)^l (M + l ETA / 2), M = max |c|. The input error E is averaged, never amplified. A chain has at most
// deg steps, so (Lemma B of ../PROOF-double-tier.md)
//   E' = E + deg (U_GROW M + ETA),  U_GROW = U_GROW32 if deg <= 32, else U_GROW64.
void bisect_d(const DTensor& T, int axis, DTensor& L, DTensor& R) {
    std::memcpy(L.n, T.n, sizeof L.n);
    std::memcpy(R.n, T.n, sizeof R.n);
    const size_t N = T.c.size();
    L.c.resize(N); R.c.resize(N);
    const ScanD s = scan(T);
    size_t outer, inner;
    strides(T.n, axis, outer, inner);
    const int n = T.n[axis], deg = n - 1;
    size_t o0 = 0;
    if (inner == 1) {                 // 4 fibers at a time, the same operations per lane
        constexpr int LN = 4;
        double w4[64][LN];
        for (; o0 + LN <= outer; o0 += LN) {
            const double* x = T.c.data() + o0 * n;
            double* l = L.c.data() + o0 * n;
            double* r = R.c.data() + o0 * n;
            for (int i = 0; i < n; ++i)
                for (int q = 0; q < LN; ++q) w4[i][q] = x[(size_t)q * n + i];
            for (int q = 0; q < LN; ++q) { l[(size_t)q * n] = w4[0][q]; r[(size_t)q * n + deg] = w4[deg][q]; }
            for (int k = 1; k <= deg; ++k) {
                for (int i = 0; i <= deg - k; ++i)
                    for (int q = 0; q < LN; ++q) w4[i][q] = (w4[i][q] + w4[i + 1][q]) * 0.5;
                for (int q = 0; q < LN; ++q) {
                    l[(size_t)q * n + k] = w4[0][q];
                    r[(size_t)q * n + (deg - k)] = w4[deg - k][q];
                }
            }
        }
    }
    if (inner == 1) {
        double w[64];
        for (size_t o = o0; o < outer; ++o) {
            const double* x = T.c.data() + o * n;
            double* l = L.c.data() + o * n;
            double* r = R.c.data() + o * n;
            for (int i = 0; i < n; ++i) w[i] = x[i];
            l[0] = w[0];
            r[deg] = w[deg];
            for (int k = 1; k <= deg; ++k) {
                for (int i = 0; i <= deg - k; ++i) w[i] = (w[i] + w[i + 1]) * 0.5;
                l[k] = w[0];
                r[deg - k] = w[deg - k];
            }
        }
    }
    std::vector<double> w(inner == 1 ? 0 : (size_t)n * inner);
    for (size_t o = 0; o < outer && inner != 1; ++o) {
        const double* x = T.c.data() + o * n * inner;
        double* l = L.c.data() + o * n * inner;
        double* r = R.c.data() + o * n * inner;
        std::memcpy(w.data(), x, sizeof(double) * n * inner);
        std::memcpy(l, x, sizeof(double) * inner);                                 // left[0] = b_0
        std::memcpy(r + (size_t)deg * inner, x + (size_t)deg * inner, sizeof(double) * inner);   // right[deg] = b_deg
        for (int k = 1; k <= deg; ++k) {
            for (int i = 0; i <= deg - k; ++i) {
                double* wi = w.data() + (size_t)i * inner;
                const double* wj = wi + inner;
                for (size_t in = 0; in < inner; ++in) wi[in] = (wi[in] + wj[in]) * 0.5;
            }
            std::memcpy(l + (size_t)k * inner, w.data(), sizeof(double) * inner);
            std::memcpy(r + (size_t)(deg - k) * inner, w.data() + (size_t)(deg - k) * inner, sizeof(double) * inner);
        }
    }
    double E = INFINITY;
    if (s.finite) {
        const double U_GROW = deg <= 32 ? U_GROW32 : U_GROW64;
        const double step = up_add(up_mul(U_GROW, s.maxabs), ETA);
        E = up_add(T.E, up_mul((double)deg, step));
    }
    L.E = R.E = E;
}

namespace {

// Clip matrix W_ij = C(i, j) t^j s^(i-j), s = 1 - t, in doubles with a rigorous entrywise error bound.
// t_d = nearest double to t, |t - t_d| <= et (from a 128-bit ball); s_d = fl(1 - t_d), |s - s_d| <= et + U s_d.
// So t = t_d (1 + alpha), s = s_d (1 + beta) with |alpha|, |beta| <= r. The entry is computed as
// m_ij = fl(fl(fl(C p_j) q_(i-j))) with p_j = fl(p_(j-1) t_d), q_k = fl(q_(k-1) s_d): at most i + 1 roundings, all
// on normal numbers (guard below), so m_ij = C t_d^j s_d^(i-j) (1 + theta), |theta| <= gamma_(i+1). Then
//   |W_ij - m_ij| <= m_ij / (1 - gamma) ((1 + r)^i - 1 + gamma) <= m_ij (i r (1 + i r) + gamma_(i+1)) (1 + 2^-20)
// when i r <= 2^-40 and gamma <= 2^-40. Outside the guards it falls back to the 224-bit matrix.
DMat clip_matrix_d(int deg, const fmpq_t t) {
    const int n = deg + 1;
    Arb ta, d;
    Arf ub;
    arb_set_fmpq(ta.v, t, 128);
    const double td = d_near(ta.v);
    arb_set_d(d.v, td);
    arb_sub(d.v, ta.v, d.v, 128);
    arb_get_abs_ubound_arf(ub.v, d.v, 53);
    const double et = arf_get_d(ub.v, ARF_RND_UP);
    const double sd = 1.0 - td;
    bool ok = std::isfinite(td) && std::isfinite(et) && td > 0.0 && sd > 0.0 && td <= 1.0;
    double r = 0.0;
    std::vector<double> p(n), q(n);
    if (ok) {
        const double a = std::nextafter(et / td, INFINITY);
        const double b = std::nextafter(up_add(et, up_mul(U, sd)) / sd, INFINITY);
        r = std::max(a, b);
        p[0] = q[0] = 1.0;
        for (int k = 1; k < n; ++k) { p[k] = p[k - 1] * td; q[k] = q[k - 1] * sd; }
        // deg <= 56: every entry of Pascal row i <= 56 is below 2^53, so the double recurrence below is exact
        // (C(56,28) = 7.6e15 < 2^53 = 9.0e15; C(57,28) = 1.5e16 is not). Above that the 224-bit matrix is used.
        ok = std::isfinite(r) && up_mul((double)deg, r) <= 0x1p-40 && p[deg] * q[deg] >= 0x1p-1000
             && (double)(deg + 1) * U <= 0x1p-41 && deg <= 56;
    }
    if (!ok) {
        ArbVec M = clip_matrix_arb(deg, t);
        return dmat_from_arb(M.a, n, n);
    }
    DMat D;
    D.rows = D.cols = n;
    D.m.assign((size_t)n * n, 0.0);
    D.e.assign((size_t)n * n, 0.0);
    double binom_row[64];
    for (int i = 0; i < n; ++i) {
        binom_row[i] = 1.0;                                    // Pascal row i, exact in double (deg <= 63)
        for (int j = i - 1; j > 0; --j) binom_row[j] = binom_row[j] + binom_row[j - 1];
        const double ir = up_mul((double)i, r);
        const double gam = up_mul(up_mul((double)(i + 1), U), 1.0 + 0x1p-40);
        const double rho = up_mul(up_add(up_mul(ir, 1.0 + 0x1p-40), gam), 1.0 + 0x1p-20);
        double rs = 0.0, re = 0.0;
        for (int j = 0; j <= i; ++j) {
            const double m = (binom_row[j] * p[j]) * q[i - j];
            const double e = up_mul(m, rho);
            D.m[(size_t)i * n + j] = m;
            D.e[(size_t)i * n + j] = e;
            rs = up_add(rs, up_add(m, e));
            re = up_add(re, e);
        }
        D.S = std::max(D.S, rs);
        D.Er = std::max(D.Er, re);
        D.jlo.push_back(0);
        D.jhi.push_back(i + 1);
    }
    D.ok = std::isfinite(D.S) && std::isfinite(D.Er);
    return D;
}

}  // namespace

DTensor clip_right_d(const DTensor& T, int axis, const fmpq_t t) {
    DMat W = clip_matrix_d(T.n[axis] - 1, t);
    return mode_mul_d(T, W, axis);
}

namespace {
// Elevation with precomputed matrices W[ax] (nullptr: axis unchanged).
DTensor elevate_with(const DTensor& T, const DMat* const W[3]) {
    DTensor X = T;
    for (int ax = 2; ax >= 0; --ax)
        if (W[ax]) X = mode_mul_d(X, *W[ax], ax);
    return X;
}
}  // namespace

DTensor elevate_d(const DTensor& T, const int to[3]) {
    DTensor X = T;
    for (int ax = 0; ax < 3; ++ax) {
        if (to[ax] < T.n[ax]) throw std::invalid_argument("elevate_d: target degree below source degree");
        if (to[ax] == T.n[ax]) continue;
        ArbVec Wa = elevation_matrix(T.n[ax] - 1, to[ax] - 1);
        DMat W = dmat_from_arb(Wa.a, to[ax], T.n[ax]);
        X = mode_mul_d(X, W, ax);
    }
    return X;
}

// true_i <= c_i + E <= 0  <=>  c_i <= -E (exact comparison).
bool all_le0_d(const DTensor& T) {
    const ScanD s = scan(T);
    return s.finite && s.max <= -T.E;
}
bool all_lt0_d(const DTensor& T) {
    const ScanD s = scan(T);
    return s.finite && s.max < -T.E;
}

// S-procedure in doubles. lambda = r 2^-30 is exact. For each i, p = fl(lam cg_i), s = fl(ct_i + p). Then
//   true_i = t_i + lam g_i <= ct_i + lam cg_i + ET + lam EG
//          <= s + U (1 + 2U) |s| + (U lam Mg + ETA) + ET + lam EG          by (F1), (F2)
// so with K = ET + lam EG + U lam Mg + ETA and K2 >= K (1 + 4U): s <= -K2 implies true_i <= 0.
namespace {
bool s_proc_d_impl(const DTensor& T, const DTensor& G, const ScanD& st, const ScanD& sg) {
    const size_t N = T.c.size();
    if (G.c.size() != N) return false;
    if (!st.finite || !sg.finite) return false;
    double r;
    if (!propose_lambda(T.c.data(), G.c.data(), N, r)) return false;
    if (!(r <= 0x1p53)) return false;
    const double lam = r * 0x1p-30;
    double K = up_add(T.E, up_mul(lam, G.E));
    K = up_add(K, up_add(up_mul(up_mul(U, lam), sg.maxabs), ETA));
    const double K2 = up_mul(K, 1.0 + 0x1p-51);
    if (!std::isfinite(K2)) return false;
    const double neg = -K2;
    const double* t = T.c.data();
    const double* g = G.c.data();
    bool ok = true;
    for (size_t i = 0; i < N; ++i) {
        const double p = lam * g[i];
        const double s = t[i] + p;
        // false for NaN. s = -inf is refused too: it comes from an overflow of lam * g[i] or of the sum, where the
        // rounding facts (F1), (F2) do not hold (review-cat3 D1: with fl(lam g) = -inf the true t + lam g can be > 0).
        ok &= (s <= neg) & (s >= -DBL_MAX);
    }
    return ok;
}
}  // namespace

bool s_procedure_d(const DTensor& T, const DTensor& G) {
    if (G.c.size() != T.c.size()) return false;
    return s_proc_d_impl(T, G, scan(T), scan(G));
}

// ----------------------------------------------------------------------------------------------------------------
// Branch and bound
// ----------------------------------------------------------------------------------------------------------------
namespace {

struct Node {
    DTensor T, G;          // T at full degree; G at its true degree
    Real lo[3], hi[3];
    int depth = 0;
};

struct Frag {
    long cert = 0, pruned = 0, nodes = 0, closed_double = 0, arb_calls = 0, closed_arb = 0, overruled = 0;
    int deepest = 0;
    std::vector<OpenBox> open;
    bool failed = false;
    std::string fail;
};

struct Ctx {
    const Problem* P;
    int tn[3];                    // T shape
    DMat elev[3];                 // double elevation matrices of G (true degree -> T degree)
    const DMat* elevp[3] = {nullptr, nullptr, nullptr};
    bool double_decides = true;   // false: strict switch, see Problem::double_decides
};

// Necessary condition for the 224-bit tier to accept, from the double data (used only to skip work; a wrong
// answer here can only change which boxes are bisected, never make a box accepted). The 224-bit enclosures contain
// the true coefficients, which lie within E of the doubles. Slack: E inflated 4x, and a relative 1e-9 margin.
// The filter in three parts, so that process() can share the scans and one flag pass with the S-procedure:
//   (1) non-finite data, or sg.max < EG (G prune possible), or st.max <= ET (T <= 0 possible): might accept;
//   (2) robust_bad (some i with g_i - EG >= 0 and t_i - ET > 0: no lambda >= 0 works): cannot accept;
//   (3) otherwise the 1D LP below decides.
// ET = 4 E_T + 1e-280, EG = 4 E_G + 1e-280.
struct Flags { bool py_bad, robust_bad; };
// py_bad: Python's s_procedure returns False at once (some g >= -1e-15, or NaN, with t > 0).
Flags sproc_flags(const DTensor& T, const DTensor& Gel, double ET, double EG) {
    int pb = 0, rb = 0;
    const double* t = T.c.data();
    const double* g = Gel.c.data();
    const size_t N = T.c.size();
    for (size_t i = 0; i < N; ++i) {
        pb |= (int)!(g[i] < -1e-15) & (int)(t[i] > 0.0);
        rb |= (int)(g[i] - EG >= 0.0) & (int)(t[i] - ET > 0.0);
    }
    return Flags{pb != 0, rb != 0};
}
bool lp_feasible(const DTensor& T, const DTensor& Gel, double ET, double EG) {
    const size_t N = T.c.size();
    double lo = 0.0, hi = INFINITY;    // feasible lambda >= 0 for a_i + lam b_i <= 0, a = t lower, b = g lower
    for (size_t i = 0; i < N; ++i) {
        const double a = T.c[i] - ET, b = Gel.c[i] - EG;
        if (b >= 0.0) {
            if (a > 0.0) return false;
            if (b > 0.0) hi = std::min(hi, -a / b);
        } else if (a > 0.0) {
            lo = std::max(lo, a / -b);
        }
    }
    return !(lo > hi * (1.0 + 1e-9) + 1e-280);
}

double max_upper_arb(const ArbTensor& T, std::string* text = nullptr) {
    Arf best, u;
    bool first = true;
    for (size_t i = 0; i < T.size(); ++i) {
        arb_get_ubound_arf(u.v, T.a + i, PREC);       // Python val.upper()
        if (first || arf_cmp(u.v, best.v) > 0) { arf_set(best.v, u.v); first = false; }
    }
    if (text) {                                       // Python tensor3_max_upper_arb(T).str(8)
        Arb b;
        arb_set_arf(b.v, best.v);
        char* c = arb_get_str(b.v, 8, 0);
        *text = c;
        flint_free(c);
    }
    return arf_get_d(best.v, ARF_RND_NEAR);           // Python float(arb)
}

double mid_double(const Real& a, const Real& b, bool arb_style) {
    if (!arb_style && a.exact() && b.exact()) {        // Python float((a + b) / 2) of fmpq
        Fmpq q; Arb x;
        fmpq_add(q.v, a.q(), b.q());
        fmpq_div_2exp(q.v, q.v, 1);
        arb_set_fmpq(x.v, q.v, PREC);
        return d_near(x.v);
    }
    Arb x;                                              // Python float(arb(a + (b - a) / 2).mid())
    arb_sub(x.v, b.x(), a.x(), PREC);
    arb_mul_2exp_si(x.v, x.v, -1);
    arb_add(x.v, a.x(), x.v, PREC);
    return d_near(x.v);
}

// Python's failure text: triple "[u0,u1]x[v0,v1]x[w0,w1]", pair "d1=[a0,a1] d2=[b0,b1] u=[u0,u1]".
std::string box_str(const Node& nd, Kind kind) {
    std::string s;
    static const char* pair_names[3] = {"d1=", " d2=", " u="};
    for (int a = 0; a < 3; ++a) {
        if (kind == Kind::Triple) { if (a) s += "x"; }
        else s += pair_names[a];
        s += "[" + nd.lo[a].str() + "," + nd.hi[a].str() + "]";
    }
    return s;
}

// a < b provably (exact if both rational).
bool real_lt(const Real& a, const Real& b) {
    if (a.exact() && b.exact()) return fmpq_cmp(a.q(), b.q()) < 0;
    return arb_lt(a.x(), b.x());
}

enum Outcome { CLOSED, OPEN, SPLIT, FAIL };

// Process one box. On SPLIT, L and R hold the children (left is processed first).
Outcome process(const Ctx& C, Node& nd, Frag& f, Node& Lc, Node& Rc) {
    const Problem& P = *C.P;
    f.nodes++;
    f.deepest = std::max(f.deepest, nd.depth);

    // Domain geometry, exactly as Python.
    if (P.kind == Kind::Triple) {
        if (real_lt(nd.hi[0], nd.lo[1]) || real_lt(nd.hi[1], nd.lo[2])) { f.pruned++; return CLOSED; }
    } else {
        if (P.pair_sym && arb_gt(nd.lo[0].x(), nd.hi[1].x())) { f.pruned++; return CLOSED; }
        Arb cap, t1, t2;
        arb_mul(t1.v, nd.hi[0].x(), nd.hi[0].x(), PREC);
        arb_mul(t2.v, nd.hi[1].x(), nd.hi[1].x(), PREC);
        arb_add(cap.v, t1.v, t2.v, PREC);
        arb_sub_ui(cap.v, cap.v, 4, PREC);
        arb_mul_2exp_si(t1.v, nd.hi[0].x(), 1);
        arb_mul(t1.v, t1.v, nd.hi[1].x(), PREC);
        arb_div(cap.v, cap.v, t1.v, PREC);
        if (arb_gt(nd.lo[2].x(), cap.v)) { f.pruned++; return CLOSED; }
        Arb diff, tol;
        arb_sub(diff.v, nd.hi[2].x(), cap.v, PREC);
        arb_set_d(tol.v, 1e-12);
        if (arb_gt(diff.v, tol.v)) {
            Arf ub;
            arb_get_ubound_arf(ub.v, cap.v, PREC);
            arf_mul_2exp_si(ub.v, ub.v, 40);
            if (arf_is_finite(ub.v)) {
                arf_ceil(ub.v, ub.v);
                Fmpz num;
                arf_get_fmpz(num.v, ub.v, ARF_RND_CEIL);
                Fmpq uc;
                fmpz_one(fmpq_denref(uc.v));
                fmpz_set(fmpq_numref(uc.v), num.v);
                fmpq_div_2exp(uc.v, uc.v, 40);
                Arb ua;
                arb_set_fmpq(ua.v, uc.v, PREC);
                if (fmpq_cmp(nd.lo[2].q(), uc.v) < 0 && fmpq_cmp(uc.v, nd.hi[2].q()) < 0 && arb_ge(ua.v, cap.v)) {
                    Fmpq t, w;
                    fmpq_sub(t.v, uc.v, nd.lo[2].q());
                    fmpq_sub(w.v, nd.hi[2].q(), nd.lo[2].q());
                    fmpq_div(t.v, t.v, w.v);
                    if (P.use_double) {
                        nd.T = clip_right_d(nd.T, 2, t.v);
                        nd.G = clip_right_d(nd.G, 2, t.v);
                    }
                    nd.hi[2] = Real::rational(uc.v);
                }
            }
        }
    }

    // Tier 1: doubles. With C.double_decides false (strict switch) an accept here only sends the box to tier 2
    // (d_accept); the box is closed only if a 224-bit test accepts it.
    bool need_arb = true;
    bool d_accept = false;
    DTensor Gel;
    if (P.use_double) do {
        // Same tests as all_lt0_d, all_le0_d, s_procedure_d, sharing the scans.
        const ScanD sG = scan(nd.G);
        if (sG.finite && sG.max < -nd.G.E) {   // true degree: sufficient
#ifdef BERN3_TRACE
            if (g_trace) g_trace(TraceKind::GPruneTrue, P, nd.lo, nd.hi, nd.T, nd.G, nd.G, 0.0);
#endif
            if (!C.double_decides) { d_accept = true; break; }
            f.pruned++; f.closed_double++; return CLOSED;
        }
        Gel = elevate_with(nd.G, C.elevp);
        const ScanD sGel = scan(Gel);
#ifdef BERN3_TRACE
        if (g_trace) g_trace(TraceKind::Node, P, nd.lo, nd.hi, nd.T, nd.G, Gel, 0.0);
#endif
        if (sGel.finite && sGel.max < -Gel.E) {
#ifdef BERN3_TRACE
            if (g_trace) g_trace(TraceKind::GPruneElev, P, nd.lo, nd.hi, nd.T, nd.G, Gel, 0.0);
#endif
            if (!C.double_decides) { d_accept = true; break; }
            f.pruned++; f.closed_double++; return CLOSED;
        }
        const ScanD sT = scan(nd.T);
        if (sT.finite && sT.max <= -nd.T.E) {
#ifdef BERN3_TRACE
            if (g_trace) g_trace(TraceKind::TLe0, P, nd.lo, nd.hi, nd.T, nd.G, Gel, 0.0);
#endif
            if (!C.double_decides) { d_accept = true; break; }
            f.cert++; f.closed_double++; return CLOSED;
        }
        const bool fin = sT.finite && sGel.finite && Gel.c.size() == nd.T.c.size();
        const double ETf = 4.0 * nd.T.E + 1e-280, EGf = 4.0 * Gel.E + 1e-280;
        const Flags fl = fin ? sproc_flags(nd.T, Gel, ETf, EGf) : Flags{true, false};
        if (fin && !fl.py_bad && s_proc_d_impl(nd.T, Gel, sT, sGel)) {
#ifdef BERN3_TRACE
            if (g_trace) {
                double rr = 0.0;
                propose_lambda(nd.T.c.data(), Gel.c.data(), nd.T.c.size(), rr);
                g_trace(TraceKind::SProc, P, nd.lo, nd.hi, nd.T, nd.G, Gel, rr);
            }
#endif
            if (!C.double_decides) { d_accept = true; break; }
            f.cert++; f.closed_double++; return CLOSED;
        }
        if (!P.use_filter || !fin) need_arb = true;
        else if (sGel.max < EGf || sT.max <= ETf) need_arb = true;
        else if (fl.robust_bad) need_arb = false;
        else need_arb = lp_feasible(nd.T, Gel, ETf, EGf);
    } while (false);
    if (d_accept) need_arb = true;

    // Tier 2: 224 bits, Python's tests verbatim on tensors converted directly on the box. G is converted and tested
    // first, so a pruned box never pays for the conversion of T (same tests, same order, same decisions).
    bool have_arb = false;
    ArbTensor Ta;
    if (need_arb) {
        f.arb_calls++;
        ArbTensor Ga = elevate_arb(mono_to_bern_arb(P.Gmono, nd.lo, nd.hi), C.tn);
        bool gneg = true;
        for (size_t i = 0; i < Ga.size() && gneg; ++i) gneg = arb_is_negative(Ga.a + i);
        if (gneg) { f.pruned++; f.closed_arb++; return CLOSED; }
        Ta = mono_to_bern_arb(P.Tmono, nd.lo, nd.hi);
        have_arb = true;
        bool tle = true;
        for (size_t i = 0; i < Ta.size() && tle; ++i) tle = arb_is_nonpositive(Ta.a + i);
        if (tle || s_procedure_arb(Ta, Ga)) { f.cert++; f.closed_arb++; return CLOSED; }
    }
    if (d_accept) f.overruled++;

    if (nd.depth >= P.max_depth) {
        double mu;
        std::string mtext;
        if (P.mode == Mode::Strict && !have_arb) {     // the failure text reports Python's 224-bit value
            Ta = mono_to_bern_arb(P.Tmono, nd.lo, nd.hi);
            have_arb = true;
        }
        if (have_arb) {
            mu = max_upper_arb(Ta, &mtext);
        } else {
            const ScanD s = scan(nd.T);   // nextafter(fl(max + E), +inf) >= max + E for any signs
            mu = s.finite ? std::nextafter(s.max + nd.T.E, INFINITY) : INFINITY;
        }
        OpenBox ob;
        const bool arb_style = (P.kind == Kind::Pair);
        ob.mid[0] = mid_double(nd.lo[0], nd.hi[0], arb_style);
        ob.mid[1] = mid_double(nd.lo[1], nd.hi[1], arb_style);
        ob.mid[2] = mid_double(nd.lo[2], nd.hi[2], false);
        ob.max_upper = mu;
        ob.depth = nd.depth;
        ob.box = box_str(nd, P.kind);
        if (P.mode == Mode::Strict) {
            f.failed = true;
            f.fail = "failed: " + ob.box + " max " + mtext;
            return FAIL;
        }
        f.open.push_back(std::move(ob));
        return OPEN;
    }

    // Split axis, as Python.
    int axis;
    if (P.kind == Kind::Triple) {
        Fmpq s[3];
        for (int a = 0; a < 3; ++a) fmpq_sub(s[a].v, nd.hi[a].q(), nd.lo[a].q());
        axis = (fmpq_cmp(s[0].v, s[1].v) >= 0 && fmpq_cmp(s[0].v, s[2].v) >= 0) ? 0
             : (fmpq_cmp(s[1].v, s[2].v) >= 0 ? 1 : 2);
    } else {
        double w[3];
        const double fac[3] = {3.0, 3.0, 1.5};
        for (int a = 0; a < 3; ++a) {
            Arb d;
            arb_sub(d.v, nd.hi[a].x(), nd.lo[a].x(), PREC);
            w[a] = d_near(d.v) * fac[a];
        }
        axis = (w[2] >= w[0] && w[2] >= w[1]) ? 2 : (w[0] >= w[1] ? 0 : 1);
    }
    const Real m = Real::midpoint(nd.lo[axis], nd.hi[axis]);
    for (int a = 0; a < 3; ++a) {
        Lc.lo[a] = nd.lo[a]; Lc.hi[a] = nd.hi[a];
        Rc.lo[a] = nd.lo[a]; Rc.hi[a] = nd.hi[a];
    }
    Lc.hi[axis] = m;
    Rc.lo[axis] = m;
    Lc.depth = Rc.depth = nd.depth + 1;
    if (P.use_double) {
        bisect_d(nd.T, axis, Lc.T, Rc.T);
        bisect_d(nd.G, axis, Lc.G, Rc.G);
    }
    return SPLIT;
}

// DFS from one node, Python's order (left child first). stop: abort when a failure with a smaller index exists.
void dfs(const Ctx& C, Node&& root, Frag& f, const std::atomic<long>* min_fail, long my_index) {
    std::vector<Node> stack;
    stack.push_back(std::move(root));
    long counter = 0;
    while (!stack.empty()) {
        if (min_fail && (++counter & 63) == 0 && min_fail->load() < my_index) return;
        Node nd = std::move(stack.back());
        stack.pop_back();
        Node L, R;
        const Outcome o = process(C, nd, f, L, R);
        if (o == FAIL) return;
        if (o == SPLIT) {
            stack.push_back(std::move(R));
            stack.push_back(std::move(L));
        }
    }
}

void merge(Result& r, Frag& f) {
    r.certified += f.cert;
    r.pruned += f.pruned;
    r.nodes += f.nodes;
    r.closed_double += f.closed_double;
    r.arb_calls += f.arb_calls;
    r.closed_arb += f.closed_arb;
    r.overruled += f.overruled;
    r.deepest = std::max(r.deepest, f.deepest);
    for (auto& b : f.open) r.open.push_back(std::move(b));
}

bool check_shapes(const Problem& P, std::string& err) {
    if (P.Tmono.empty() || P.Gmono.empty()) { err = "missing T or G monomial tensor"; return false; }
    for (int a = 0; a < 3; ++a) {
        if (P.Gmono.n[a] > P.Tmono.n[a]) { err = "G degree exceeds T degree"; return false; }
        if (P.Tmono.n[a] > 64) { err = "degree above 63 not supported"; return false; }
    }
    if (!P.Tbern.empty() && std::memcmp(P.Tbern.n, P.Tmono.n, sizeof P.Tbern.n) != 0) { err = "Tbern shape"; return false; }
    if (!P.Gbern.empty() && std::memcmp(P.Gbern.n, P.Gmono.n, sizeof P.Gbern.n) != 0) { err = "Gbern shape"; return false; }
    if (P.max_depth < 0 || P.max_depth > 200) { err = "max_depth out of range"; return false; }
    for (int a = 0; a < 3; ++a) {
        if (!arb_is_finite(P.lo[a].x()) || !arb_is_finite(P.hi[a].x())) { err = "box endpoint not finite"; return false; }
        if (!arb_lt(P.lo[a].x(), P.hi[a].x())) { err = "box endpoints not provably ordered"; return false; }
    }
    if (P.kind == Kind::Triple) {
        for (int a = 0; a < 3; ++a)
            if (!P.lo[a].exact() || !P.hi[a].exact()) { err = "triple box endpoints must be exact"; return false; }
    } else {
        if (!P.lo[2].exact() || !P.hi[2].exact()) { err = "pair u endpoints must be exact"; return false; }
    }
    for (size_t i = 0; i < P.Tmono.size(); ++i)
        if (!arb_is_finite(P.Tmono.a + i)) { err = "T monomial not finite"; return false; }
    for (size_t i = 0; i < P.Gmono.size(); ++i)
        if (!arb_is_finite(P.Gmono.a + i)) { err = "G monomial not finite"; return false; }
    return true;
}

// Root Bernstein tensor. The kernel always uses its OWN 224-bit conversion of the monomial tensor. A tensor handed in
// (Python's root balls) is only a consistency check: every entry must overlap ours, else the run ends in an internal
// error. (An earlier version used the handed-in balls once they overlapped; data from a file should not enter the
// error bound of the double tier.)
bool root_bern(const ArbTensor& mono, const ArbTensor& given, const Problem& P, ArbTensor& out, std::string& err,
               const char* name) {
    ArbTensor mine = mono_to_bern_arb(mono, P.lo, P.hi);
    if (given.empty()) { out = std::move(mine); return true; }
    for (size_t i = 0; i < mine.size(); ++i)
        if (!arb_overlaps(mine.a + i, given.a + i)) {
            err = std::string(name) + " does not match the monomial tensor on the root box";
            return false;
        }
    out = std::move(mine);
    return true;
}

}  // namespace

namespace {
// The error model of the double tier assumes IEEE binary64 with round to nearest and gradual underflow (no flush to
// zero, no denormals-are-zero). The program never changes the rounding mode; this check refuses to run if the
// environment it inherited breaks the assumption. The volatile operands stop the compiler from folding the tests.
// Strict switch from the environment: BERN3_DOUBLE_DECIDES=0 turns double-tier decisions off. It can only remove
// accepts (a box the double tier would close goes to the 224-bit tier), never add one.
bool env_double_decides_off() {
    const char* e = std::getenv("BERN3_DOUBLE_DECIDES");
    if (!e || std::strcmp(e, "1") == 0) return false;
    if (std::strcmp(e, "0") == 0) return true;
    // review-cat3 D2: any other value used to keep the default silently, so a mistyped strict request ran unstrict.
    throw std::invalid_argument("BERN3_DOUBLE_DECIDES must be 0 or 1");
}

bool fp_env_ok() {
    volatile double one = 1.0, half_ulp = 0x1p-53, above = 0x1.0000000000001p-53;
    volatile double a = one + half_ulp;                 // tie: rounds to even, 1.0
    volatile double b = one + above;                    // just above the tie: rounds up to 1 + 2^-52
    volatile double c = -one - half_ulp;                // tie, negative side: -1.0
    volatile double d = -one - above;                   // -(1 + 2^-52)
    if (!(a == 1.0 && b == 1.0 + 0x1p-52 && c == -1.0 && d == -(1.0 + 0x1p-52))) return false;
    volatile double tiny = 0x1p-1022, two = 2.0;
    volatile double e = tiny / two;                     // subnormal, must not flush to 0
    volatile double eta = 0x1p-1074;
    volatile double f = eta + eta;                      // subnormal sum, must not read as 0
    return e == 0x1p-1023 && e > 0.0 && f == 0x1p-1073;
}
}  // namespace

Result run(const Problem& P, int threads) {
    Result res;
    try {
        if (!fp_env_ok()) {
            res.ok = false;
            res.error = "internal error: floating-point environment is not round-to-nearest with gradual underflow";
            return res;
        }
        std::string err;
        if (!check_shapes(P, err)) { res.ok = false; res.error = "internal error: " + err; return res; }
        Ctx C;
        C.P = &P;
        C.double_decides = P.double_decides && !env_double_decides_off();
        std::memcpy(C.tn, P.Tmono.n, sizeof C.tn);
        for (int a = 0; a < 3; ++a)
            if (P.Gmono.n[a] < C.tn[a]) {
                ArbVec Wa = elevation_matrix(P.Gmono.n[a] - 1, C.tn[a] - 1);
                C.elev[a] = dmat_from_arb(Wa.a, C.tn[a], P.Gmono.n[a]);
                C.elevp[a] = &C.elev[a];
            }
        Node root;
        for (int a = 0; a < 3; ++a) { root.lo[a] = P.lo[a]; root.hi[a] = P.hi[a]; }
        root.depth = 0;
        if (P.use_double) {
            ArbTensor Tb, Gb;
            if (!root_bern(P.Tmono, P.Tbern, P, Tb, err, "Tbern") || !root_bern(P.Gmono, P.Gbern, P, Gb, err, "Gbern")) {
                res.ok = false; res.error = "internal error: " + err; return res;
            }
            if (!to_double(Tb, root.T) || !to_double(Gb, root.G)) {
                res.ok = false; res.error = "internal error: root tensor not finite in double"; return res;
            }
        }
        if (threads < 1) threads = 1;

        // Frontier: a sequence of items in DFS order; an item is a finished fragment or a pending node.
        struct Item { bool pending; Node node; Frag frag; };
        std::vector<Item> items;
        items.push_back(Item{true, std::move(root), Frag{}});
        const size_t want = threads > 1 ? (size_t)16 * threads : 1;
        for (int round = 0; round < 12; ++round) {
            size_t npend = 0;
            for (auto& it : items) npend += it.pending;
            if (npend == 0 || npend >= want) break;
            std::vector<Item> next;
            bool failed = false;
            for (auto& it : items) {
                if (!it.pending || failed) { next.push_back(std::move(it)); continue; }
                Item done{false, Node{}, Frag{}};
                Node L, R;
                const Outcome o = process(C, it.node, done.frag, L, R);
                next.push_back(std::move(done));
                if (o == FAIL) { failed = true; continue; }
                if (o == SPLIT) {
                    next.push_back(Item{true, std::move(L), Frag{}});
                    next.push_back(Item{true, std::move(R), Frag{}});
                }
            }
            items = std::move(next);
            if (failed && P.mode == Mode::Strict) break;
        }

        // Earliest failure so far (in DFS order).
        std::atomic<long> min_fail{(long)items.size()};
        for (size_t i = 0; i < items.size(); ++i)
            if (!items[i].pending && items[i].frag.failed) { min_fail = (long)i; break; }

        std::vector<size_t> todo;
        for (size_t i = 0; i < items.size(); ++i)
            if (items[i].pending && (long)i < min_fail.load()) todo.push_back(i);
        std::atomic<size_t> next_job{0};
        std::mutex emu;
        std::string thread_error;
        auto worker = [&]() {
            for (;;) {
                const size_t j = next_job.fetch_add(1);
                if (j >= todo.size()) return;
                const size_t i = todo[j];
                if (P.mode == Mode::Strict && (long)i > min_fail.load()) continue;
                try {
                    dfs(C, std::move(items[i].node), items[i].frag, P.mode == Mode::Strict ? &min_fail : nullptr, (long)i);
                    items[i].pending = false;
                    if (items[i].frag.failed) {
                        long cur = min_fail.load();
                        while ((long)i < cur && !min_fail.compare_exchange_weak(cur, (long)i)) {}
                    }
                } catch (const std::exception& e) {
                    std::lock_guard<std::mutex> g(emu);
                    thread_error = e.what();
                } catch (...) {
                    std::lock_guard<std::mutex> g(emu);
                    thread_error = "unknown exception";
                }
            }
        };
        const int nth = (int)std::min<size_t>((size_t)threads, std::max<size_t>(todo.size(), 1));
        if (nth <= 1) {
            worker();
        } else {
            std::vector<std::thread> pool;
            for (int t = 0; t < nth; ++t) pool.emplace_back(worker);
            for (auto& th : pool) th.join();
        }
        if (!thread_error.empty()) { res.ok = false; res.error = "internal error: " + thread_error; return res; }

        // Merge in DFS order. Strict: stop at the earliest failure.
        for (size_t i = 0; i < items.size(); ++i) {
            Item& it = items[i];
            if (it.frag.failed) {
                merge(res, it.frag);
                res.ok = false;
                res.error = it.frag.fail;
                return res;
            }
            if (it.pending) {   // only skipped items after a failure can remain pending
                res.ok = false;
                res.error = "internal error: unprocessed subtree";
                return res;
            }
            merge(res, it.frag);
        }
        res.ok = true;
        return res;
    } catch (const std::exception& e) {
        res.ok = false;
        res.error = std::string("internal error: ") + e.what();
        res.open.clear();
        return res;
    }
}

ArbTensor triple_gram_G() {
    ArbTensor G(3, 3, 3);
    arb_set_si(G.at(0, 0, 0), 1);
    arb_set_si(G.at(1, 1, 1), 2);
    arb_set_si(G.at(2, 0, 0), -1);
    arb_set_si(G.at(0, 2, 0), -1);
    arb_set_si(G.at(0, 0, 2), -1);
    return G;
}

ArbTensor pair_legal_G() {
    ArbTensor G(3, 3, 2);
    arb_set_si(G.at(0, 0, 0), -4);
    arb_set_si(G.at(2, 0, 0), 1);
    arb_set_si(G.at(0, 2, 0), 1);
    arb_set_si(G.at(1, 1, 1), -2);
    return G;
}

}  // namespace bern3
