#include <cmath>
extern thread_local unsigned scale_warning;
// Degree-4 Taylor models on lanes of 4 boxes: implementation. See tm4.hpp for the model and the interface.
//
// Rigour. Every formula for rem below is the one of tmjet4.py, written in the same order of operations, so the
// error analysis in the docstring of tmjet4.py applies unchanged. The differences from the reference are only in
// which float operations compute the coefficients, and none of them changes a bound:
// - Products are gathered per target monomial. A coefficient is still a float sum of at most 16 float products
//   (fewer in the sparse and symmetric forms), accumulated from 0 in some order. For any order the error of such a
//   sum of n products is at most gamma_n = n u / (1 - n u) times the sum of the absolute values of the products
//   (Higham, Accuracy and Stability, 2nd ed., eq. (3.5)); with n <= 16 this is below 17 u, and the code charges
//   RND = 4e-15 > 36 u times the product of the coefficient 1-norms, exactly as tmjet4.jmul.
// - sqr (symmetric square) sums the off-diagonal products a_i a_j (i < j) once, doubles the float sum (exact, a
//   power of two) and adds the diagonal a_s^2. The error is at most 2 gamma_n sum_{i<j}|a_i a_j| + u (2 S + a_s^2)
//   <= gamma_{n+1} (sum over all ordered pairs of |a_i a_j|): the same charge as mul(a, a) covers it.
// - Rows outside the row set R(mask, lo, deg) are exactly zero in the mathematical model, so skipping products
//   with such rows changes no value: the reference adds exact zeros there.
// - The remainder formulas read the same 1-norms as the reference (sequential sums over the rows of one degree in
//   row order; adding the zero rows the reference also visits does not change a float sum of nonnegative terms).
// - tau^5 and (1 - tau)^4 are computed by repeated multiplication instead of numpy's pow. The relative error is
//   at most 4 u, far below the INFL = 1 + 1e-10 margin applied to the whole remainder (sqrt also has 1 + 1e-9).
// - bound() is new: see its comment. bound_ref() is tmjet4.bound.
// - Non-finite values propagate: every max used on data propagates NaN (npmax), so a NaN coefficient or remainder
//   gives a NaN bound, which the callers treat as "nothing proved".
#include "tm4.hpp"

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <unordered_map>
#include <vector>

namespace tm4 {

const double PI_LO = 3.141592653589793;                 // float(pi) < pi
const double PI_HI = std::nextafter(3.141592653589793, INFINITY);
const double SQ2_LO = std::nextafter(1.4142135623730951, -INFINITY);
const double SQ2_HI = std::nextafter(1.4142135623730951, INFINITY);

namespace {

// ---------------------------------------------------------------- monomial tables
int16_t g_tup[NR][4];        // sorted variable tuple (unused entries -1)
int8_t g_mdeg[NR];
uint16_t g_mmask[NR];
int8_t g_mexp[NR][NV];
int16_t g_code2row[14641];   // base-11 code of the tuple (entries + 1) -> row
bool g_even[NR];             // every exponent even

// Row sets per mask: rows (in row order) using only the variables of the mask, with offsets per degree.
int16_t g_rows[1 << NV][NR];
int g_roff[1 << NV][6];

// Full pair lists per target (sorted by degree of the a-row, then a-row).
std::vector<std::pair<int16_t, int16_t>> g_pairs[NR];

std::once_flag g_once;

int code_of(const int *v, int n)
{
    int c = 0;
    for (int i = 0; i < n; i++) c = c * 11 + (v[i] + 1);
    return c;
}

void build()
{
    int r = 0;
    // degree 0
    for (int i = 0; i < 4; i++) g_tup[0][i] = -1;
    g_mdeg[0] = 0;
    r = 1;
    // degree d: combinations_with_replacement(range(10), d) in lexicographic order
    for (int d = 1; d <= K; d++) {
        int v[4] = {0, 0, 0, 0};
        while (true) {
            for (int i = 0; i < 4; i++) g_tup[r][i] = (int16_t)(i < d ? v[i] : -1);
            g_mdeg[r] = (int8_t)d;
            r++;
            // next nondecreasing tuple
            int i = d - 1;
            while (i >= 0 && v[i] == NV - 1) i--;
            if (i < 0) break;
            v[i]++;
            for (int j = i + 1; j < d; j++) v[j] = v[i];
        }
    }
    if (r != NR) std::abort();
    for (int d = 0; d <= K; d++)
        if (g_mdeg[ROWSTART[d]] != d || g_mdeg[ROWSTART[d + 1] - 1] != d) std::abort();
    for (int i = 0; i < 14641; i++) g_code2row[i] = -1;
    for (int q = 0; q < NR; q++) {
        int v[4], n = g_mdeg[q];
        g_mmask[q] = 0;
        for (int k = 0; k < NV; k++) g_mexp[q][k] = 0;
        for (int i = 0; i < n; i++) {
            v[i] = g_tup[q][i];
            g_mmask[q] |= (uint16_t)(1u << v[i]);
            g_mexp[q][v[i]]++;
        }
        g_code2row[code_of(v, n)] = (int16_t)q;
        g_even[q] = true;
        for (int k = 0; k < NV; k++)
            if (g_mexp[q][k] & 1) g_even[q] = false;
    }
    for (int m = 0; m < (1 << NV); m++) {
        int n = 0;
        for (int d = 0; d <= K; d++) {
            g_roff[m][d] = n;
            for (int q = ROWSTART[d]; q < ROWSTART[d + 1]; q++)
                if ((g_mmask[q] & ~m) == 0) g_rows[m][n++] = (int16_t)q;
        }
        g_roff[m][K + 1] = n;
    }
    for (int ia = 0; ia < NR; ia++)
        for (int ib = 0; ib < NR; ib++) {
            int da = g_mdeg[ia], db = g_mdeg[ib];
            if (da + db > K) continue;
            int v[4], n = 0, i = 0, j = 0;
            while (i < da || j < db) {
                if (j >= db || (i < da && g_tup[ia][i] <= g_tup[ib][j])) v[n++] = g_tup[ia][i++];
                else v[n++] = g_tup[ib][j++];
            }
            int t = g_code2row[code_of(v, n)];
            if (t < 0) std::abort();
            g_pairs[t].push_back({(int16_t)ia, (int16_t)ib});
        }
    size_t total = 0;
    for (int t = 0; t < NR; t++) {
        std::stable_sort(g_pairs[t].begin(), g_pairs[t].end(), [](auto x, auto y) {
            return g_mdeg[x.first] != g_mdeg[y.first] ? g_mdeg[x.first] < g_mdeg[y.first] : x.first < y.first;
        });
        if (g_pairs[t].size() > 16) std::abort();
        total += g_pairs[t].size();
    }
    if (total != 10626) std::abort();
}

inline void ensure() { std::call_once(g_once, build); }

alignas(64) const double ZROW[L] = {0.0, 0.0, 0.0, 0.0};

inline double npmax(double x, double y) { return (x != x) ? x : ((y != y) ? y : (x > y ? x : y)); }
inline double npmin(double x, double y) { return (x != x) ? x : ((y != y) ? y : (x < y ? x : y)); }

// ---------------------------------------------------------------- model views
struct Meta {
    uint16_t mask;
    int lo, deg;
};

struct Ref {
    const double (*C)[L];
    Meta m;
    double n[K + 1][L];   // norms; n[0] = |c0| as used by the remainder formulas
    double rem[L];
};

inline Meta meta(const TM &a) { return Meta{a.mask, a.lo, a.deg}; }

inline Ref ref(const TM &a)
{
    Ref r;
    r.C = a.C;
    r.m = meta(a);
    std::memcpy(r.n, a.nrm, sizeof r.n);
    std::memcpy(r.rem, a.rem, sizeof r.rem);
    return r;
}

inline double nsum(const double (*n)[L], int l) { return ((n[1][l] + n[2][l]) + n[3][l]) + n[4][l]; }
inline double cnorm(const double (*n)[L], int l) { return n[0][l] + nsum(n, l); }

inline const double *rowp(const double (*C)[L], const Meta &m, int r, int d, uint16_t om)
{
    if (d < m.lo || d > m.deg) return ZROW;
    if (m.mask != om && (g_mmask[r] & ~m.mask)) return ZROW;
    return C[r];
}

// Calls f(r, d, s) for the rows of degree >= 1 of R(om, olo, odeg), in row order; s = (position in the row set) % 4
// selects one of four partial sums for the norms.
template <class F>
inline void rows_of(uint16_t om, int olo, int odeg, F f)
{
    const int16_t *rows = g_rows[om];
    const int *off = g_roff[om];
    for (int d = olo < 1 ? 1 : olo; d <= odeg; d++)
        for (int i = off[d]; i < off[d + 1]; i++) f((int)rows[i], d, i & 3);
}

// Norms are summed as four partial sums per degree (rows_norm). The reference sums sequentially; any order of
// summation of n nonnegative floats has relative error at most (n - 1) u, so the bound used by the remainder
// formulas (sums of at most 715 terms, relative error < 8e-14) holds unchanged.

// Like rows_of, and also sums v = f(row) (NO values per lane) into four partial sums per degree, then folds them
// into n1 (and n2) for d >= 1. Rows are taken four at a time so the partial sums stay in registers.
template <int NO, class F>
inline void rows_norm(uint16_t om, int olo, int odeg, double (*n1)[L], double (*n2)[L], F f)
{
    const int16_t *rows = g_rows[om];
    const int *off = g_roff[om];
    for (int d = 1; d <= K; d++)
        for (int l = 0; l < L; l++) {
            n1[d][l] = 0.0;
            if (NO > 1) n2[d][l] = 0.0;
        }
    for (int d = olo < 1 ? 1 : olo; d <= odeg; d++) {
        double acc[NO][4][L] = {};
        int i = off[d];
        const int e = off[d + 1];
        for (; i + 4 <= e; i += 4)
            for (int s = 0; s < 4; s++) {
                double v[NO][L];
                f((int)rows[i + s], d, v);
                for (int o = 0; o < NO; o++)
                    for (int l = 0; l < L; l++) acc[o][s][l] = acc[o][s][l] + v[o][l];
            }
        for (; i < e; i++) {
            double v[NO][L];
            f((int)rows[i], d, v);
            for (int o = 0; o < NO; o++)
                for (int l = 0; l < L; l++) acc[o][0][l] = acc[o][0][l] + v[o][l];
        }
        for (int l = 0; l < L; l++) {
            n1[d][l] = (acc[0][0][l] + acc[0][1][l]) + (acc[0][2][l] + acc[0][3][l]);
            if (NO > 1) n2[d][l] = (acc[NO - 1][0][l] + acc[NO - 1][1][l]) + (acc[NO - 1][2][l] + acc[NO - 1][3][l]);
        }
    }
}

// Row loop with inputs. For each degree block d of the output row set, each input gets a view: its rows (stride L)
// when d is inside its degree range, else the zero row with stride 0; when its mask differs from the output mask,
// rows that use other variables are replaced by the zero row (a per-row test that is skipped when the masks agree).
// f(x, r, nv) gets the input rows x[i] and returns NO values per lane in nv; they are summed as in rows_norm.
struct BV {
    const double (*p)[L];
    int st;
    uint16_t mask;
    bool chk;
};

inline BV bview(const double (*C)[L], const Meta &m, int d, uint16_t om)
{
    if (d < m.lo || d > m.deg) return BV{&ZROW, 0, 0, false};
    return BV{C, 1, m.mask, m.mask != om};
}

__attribute__((always_inline)) inline const double *at(const BV &v, int r)
{
    if (v.chk && (g_mmask[r] & ~v.mask)) return ZROW;
    return v.p[r * v.st];
}

template <int NI, int NO, class F>
__attribute__((always_inline)) inline void rows_eval(uint16_t om, int olo, int odeg, const double (*const *Cs)[L],
                                                     const Meta *ms, double (*n1)[L], double (*n2)[L], F f)
{
    const int16_t *rows = g_rows[om];
    const int *off = g_roff[om];
    for (int d = 1; d <= K; d++)
        for (int l = 0; l < L; l++) {
            n1[d][l] = 0.0;
            if (NO > 1) n2[d][l] = 0.0;
        }
    for (int d = olo < 1 ? 1 : olo; d <= odeg; d++) {
        BV v[NI];
        for (int i = 0; i < NI; i++) v[i] = bview(Cs[i], ms[i], d, om);
        double acc[NO][4][L] = {};
        int i = off[d];
        const int e = off[d + 1];
        for (; i + 4 <= e; i += 4)
            for (int s = 0; s < 4; s++) {
                const int r = rows[i + s];
                const double *x[NI];
                for (int q = 0; q < NI; q++) x[q] = at(v[q], r);
                double nv[NO][L];
                f(x, r, nv);
                for (int o = 0; o < NO; o++)
                    for (int l = 0; l < L; l++) acc[o][s][l] = acc[o][s][l] + nv[o][l];
            }
        for (; i < e; i++) {
            const int r = rows[i];
            const double *x[NI];
            for (int q = 0; q < NI; q++) x[q] = at(v[q], r);
            double nv[NO][L];
            f(x, r, nv);
            for (int o = 0; o < NO; o++)
                for (int l = 0; l < L; l++) acc[o][0][l] = acc[o][0][l] + nv[o][l];
        }
        for (int l = 0; l < L; l++) {
            n1[d][l] = (acc[0][0][l] + acc[0][1][l]) + (acc[0][2][l] + acc[0][3][l]);
            if (NO > 1) n2[d][l] = (acc[NO - 1][0][l] + acc[NO - 1][1][l]) + (acc[NO - 1][2][l] + acc[NO - 1][3][l]);
        }
    }
}

inline void set_meta(TM &o, uint16_t mask, int lo, int deg)
{
    if (lo > K + 1) lo = K + 1;
    o.mask = mask;
    o.lo = (int8_t)lo;
    o.deg = (int8_t)deg;
}

// ---------------------------------------------------------------- product tables
struct PTab {
    std::vector<int16_t> tg;    // target rows
    std::vector<int16_t> dg;    // sym: diagonal row s with s^2 = target (or -1)
    std::vector<int32_t> off;   // 6 per target: pairs with deg(a-row) = i at [off[6 t + i], off[6 t + i + 1])
    std::vector<uint32_t> pr;   // a-row | b-row << 16
    int tdeg[K + 2];            // targets of degree d at [tdeg[d], tdeg[d + 1])
};

std::unique_ptr<PTab> build_tab(uint16_t A, uint16_t B, bool sym)
{
    auto T = std::make_unique<PTab>();
    uint16_t U = A | B;
    const int16_t *rows = g_rows[U];
    for (int d = 0; d <= K + 1; d++) T->tdeg[d] = g_roff[U][d];
    int nt = g_roff[U][K + 1];
    T->tg.resize(nt);
    T->dg.assign(nt, -1);
    T->off.resize(6 * (size_t)nt);
    for (int ti = 0; ti < nt; ti++) {
        int t = rows[ti];
        T->tg[ti] = (int16_t)t;
        const auto &P = g_pairs[t];
        size_t p = 0;
        for (int i = 0; i <= K; i++) {
            T->off[6 * ti + i] = (int32_t)T->pr.size();
            for (; p < P.size() && g_mdeg[P[p].first] == i; p++) {
                int ia = P[p].first, ib = P[p].second;
                if ((g_mmask[ia] & ~A) || (g_mmask[ib] & ~B)) continue;
                if (sym) {
                    if (ia == ib) {
                        T->dg[ti] = (int16_t)ia;
                        continue;
                    }
                    if (ia > ib) continue;
                }
                T->pr.push_back((uint32_t)ia | ((uint32_t)ib << 16));
            }
        }
        T->off[6 * ti + 5] = (int32_t)T->pr.size();
    }
    return T;
}

thread_local uint64_t t_pairs = 0;

const PTab &get_tab(uint16_t A, uint16_t B, bool sym)
{
    thread_local std::unordered_map<uint32_t, std::unique_ptr<PTab>> cache;
    thread_local uint32_t last_key = 0xffffffffu;
    thread_local const PTab *last = nullptr;
    uint32_t key = (uint32_t)A | ((uint32_t)B << 10) | ((uint32_t)sym << 20);
    if (key == last_key) return *last;
    auto it = cache.find(key);
    if (it == cache.end()) it = cache.emplace(key, build_tab(A, B, sym)).first;
    last_key = key;
    last = it->second.get();
    return *last;
}

// Remainder of a product (tmjet4.jmul), from the norms and remainders of the factors.
inline void mul_rem(TM &o, const Ref &a, const Ref &b)
{
    for (int l = 0; l < L; l++) {
        const double na = a.n[0][l] + nsum(a.n, l), nb = b.n[0][l] + nsum(b.n, l);
    if (!(na==0 || na>=0x1p-900 || nb<=0x1p100)) scale_warning |= 16u;
        double drop = 0.0;   // dropped terms: degree i of a times degree j of b with i + j > 4
        for (int i = 1; i <= K; i++) {
            double tail = 0.0;
            for (int j = K + 1 - i; j <= K; j++) tail = tail + b.n[j][l];
            drop = drop + a.n[i][l] * tail;
        }
        const double rem = a.rem[l] * (nb + b.rem[l]) + b.rem[l] * na + drop + RND * na * nb;
        o.rem[l] = rem * INFL + TINY;
    }
}

bool g_simple = false;   // testing switch: use the plain per-target kernel below

// O = a * b (or a * a with sym), coefficients and norms; remainder by the tmjet4.jmul formula.
// Plain per-target gather (kept as the test reference for the scheduled kernel mul_sched).
void mul_simple(TM &o, const Ref &a, const Ref &b, bool sym)
{
    const int la = a.m.lo, da = a.m.deg, lb = b.m.lo, db = b.m.deg;
    const int dlo = la + lb, dhi = std::min(K, da + db);
    const uint16_t om = a.m.mask | b.m.mask;
    const PTab &T = get_tab(a.m.mask, b.m.mask, sym);
    double nk[K + 1][L];
    for (int d = 0; d <= K; d++)
        for (int l = 0; l < L; l++) nk[d][l] = 0.0;
    if (dlo > 0)
        for (int l = 0; l < L; l++) o.C[0][l] = 0.0;
    const double(*A)[L] = a.C;
    const double(*Bc)[L] = b.C;
    const uint32_t *pr = T.pr.data();
    const int32_t *off = T.off.data();
    uint64_t np = 0;
    for (int d = dlo; d <= dhi; d++) {
        const int ilo = std::max(la, d - db), ihi = std::min(da, d - lb);
        for (int ti = T.tdeg[d]; ti < T.tdeg[d + 1]; ti++) {
            double acc[L] = {0.0, 0.0, 0.0, 0.0};
            if (ilo <= ihi) {
                const int p0 = off[6 * ti + ilo], p1 = off[6 * ti + ihi + 1];
                np += (uint64_t)(p1 - p0);
                for (int p = p0; p < p1; p++) {
                    const uint32_t q = pr[p];
                    const double *x = A[q & 0xffffu], *y = Bc[q >> 16];
                    for (int l = 0; l < L; l++) acc[l] = acc[l] + x[l] * y[l];
                }
            }
            if (sym) {
                for (int l = 0; l < L; l++) acc[l] = acc[l] + acc[l];
                const int s = T.dg[ti];
                if (s >= 0 && g_mdeg[s] >= la && g_mdeg[s] <= da) {
                    const double *x = A[s];
                    for (int l = 0; l < L; l++) acc[l] = acc[l] + x[l] * x[l];
                }
            }
            double *out = o.C[T.tg[ti]];
            for (int l = 0; l < L; l++) {
                out[l] = acc[l];
                nk[d][l] = nk[d][l] + std::fabs(acc[l]);
            }
        }
    }
    t_pairs += np;
    mul_rem(o, a, b);
    for (int l = 0; l < L; l++) nk[0][l] = std::fabs(o.C[0][l]);
    std::memcpy(o.nrm, nk, sizeof nk);
    set_meta(o, om, dlo, dhi);
}

// ---------------------------------------------------------------- scheduled product kernel
// A schedule is built once per (mask A, mask B, sym, lo/deg of A, lo/deg of B) and cached per thread. It lists,
// for every target row of the output row set, the pairs (a-row, b-row) that contribute, in the same order as
// mul_simple (degree of the a-row, then a-row; in sym the off-diagonal pairs a-row < b-row and then the diagonal).
// Targets are grouped by their number n of pairs (and, in sym, by whether they have a diagonal pair). A group is
// processed CH targets at a time with CH independent accumulators and a fixed trip count n, so there is no
// per-target loop exit to mispredict. The float operations for one target are exactly those of mul_simple:
// acc = 0; acc = acc + x * y over the pairs in the same order; in sym then acc = acc + acc and acc = acc + d * d.
// The test checks that both kernels give bitwise equal coefficients.
// Entries hold byte offsets (row * 32 <= 32000 < 2^15) of the a-row in the low and the b-row in the high 16 bits.
struct Sched {
    struct Group {
        int n = 0, ntg = 0;
        bool diag = false;
        std::vector<int16_t> tg;      // target rows
        std::vector<uint32_t> e;      // chunks of CH targets: e[(c * n + j) * CH + k]; then the tail targets: [t][j]
        std::vector<uint16_t> dg;     // sym with diag: byte offset of the diagonal row, per target (order of tg)
    };
    std::vector<Group> groups;
    std::vector<int16_t> zero;        // targets of the output row set with no pair
    uint64_t npairs = 0;
};

constexpr uint32_t ROWB = sizeof(double) * L;   // bytes per row
constexpr int CH = 8;                             // targets per chunk (independent accumulators)
static_assert(ROWB * NR < 32768, "byte offsets must fit in 15 bits");

std::unique_ptr<Sched> build_sched(uint16_t A, uint16_t B, bool sym, int la, int da, int lb, int db)
{
    auto S = std::make_unique<Sched>();
    const uint16_t U = A | B;
    const int dlo = la + lb, dhi = std::min(K, da + db);
    std::vector<std::vector<uint32_t>> lists;
    std::vector<int> diags;
    std::vector<int16_t> tgs;
    for (int d = dlo; d <= dhi; d++)
        for (int i = g_roff[U][d]; i < g_roff[U][d + 1]; i++) {
            const int t = g_rows[U][i];
            std::vector<uint32_t> lst;
            int diag = -1;
            for (auto [ia, ib] : g_pairs[t]) {
                const int ga = g_mdeg[ia], gb = g_mdeg[ib];
                if ((g_mmask[ia] & ~A) || (g_mmask[ib] & ~B)) continue;
                if (ga < la || ga > da || gb < lb || gb > db) continue;
                if (sym) {
                    if (ia == ib) {
                        diag = ia;
                        continue;
                    }
                    if (ia > ib) continue;
                }
                lst.push_back((uint32_t)ia * ROWB | (((uint32_t)ib * ROWB) << 16));
            }
            if (lst.empty() && diag < 0) S->zero.push_back((int16_t)t);
            else {
                tgs.push_back((int16_t)t);
                diags.push_back(diag);
                lists.push_back(std::move(lst));
            }
        }
    size_t tot = 0;
    for (int hd = 0; hd < (sym ? 2 : 1); hd++)
        for (int n = 0; n <= 16; n++) {
            Sched::Group G;
            G.n = n;
            G.diag = hd != 0;
            std::vector<size_t> idx;
            for (size_t q = 0; q < lists.size(); q++)
                if ((int)lists[q].size() == n && (diags[q] >= 0) == G.diag) idx.push_back(q);
            if (idx.empty()) continue;
            G.ntg = (int)idx.size();
            const size_t full = idx.size() / CH * CH;
            for (size_t c = 0; c < full; c += CH) {
                for (int k = 0; k < CH; k++) G.tg.push_back(tgs[idx[c + k]]);
                for (int j = 0; j < n; j++)
                    for (int k = 0; k < CH; k++) G.e.push_back(lists[idx[c + k]][j]);
            }
            for (size_t c = full; c < idx.size(); c++) {
                G.tg.push_back(tgs[idx[c]]);
                for (int j = 0; j < n; j++) G.e.push_back(lists[idx[c]][j]);
            }
            if (G.diag)
                for (size_t c = 0; c < idx.size(); c++) G.dg.push_back((uint16_t)(diags[idx[c]] * ROWB));
            S->npairs += (uint64_t)(n + (G.diag ? 1 : 0)) * idx.size();
            tot += idx.size();
            S->groups.push_back(std::move(G));
        }
    if (tot != lists.size()) std::abort();
    return S;
}

const Sched &get_sched(uint16_t A, uint16_t B, bool sym, int la, int da, int lb, int db)
{
    thread_local std::unordered_map<uint64_t, std::unique_ptr<Sched>> cache;
    thread_local uint64_t last_key = ~0ull;
    thread_local const Sched *last = nullptr;
    const uint64_t key = (uint64_t)A | ((uint64_t)B << 10) | ((uint64_t)sym << 20) | ((uint64_t)la << 24)
                         | ((uint64_t)da << 28) | ((uint64_t)lb << 32) | ((uint64_t)db << 36);
    if (key == last_key) return *last;
    auto it = cache.find(key);
    if (it == cache.end()) it = cache.emplace(key, build_sched(A, B, sym, la, da, lb, db)).first;
    last_key = key;
    last = it->second.get();
    return *last;
}

inline const double *rowat(const double (*base)[L], uint32_t byteoff)
{
    return base[byteoff / ROWB];
}

template <bool SYM>
inline void sched_kernel(const Sched &S, const double (*A)[L], const double (*B)[L], double (*O)[L])
{
    for (const int t : S.zero)
        for (int l = 0; l < L; l++) O[t][l] = 0.0;
    for (const Sched::Group &G : S.groups) {
        const int n = G.n;
        const uint32_t *e = G.e.data();
        const int16_t *tg = G.tg.data();
        const uint16_t *dg = G.dg.data();
        const int full = G.ntg / CH * CH;
        for (int c = 0; c < full; c += CH) {
            double acc[CH][L] = {};
            for (int j = 0; j < n; j++, e += CH) {
                for (int k = 0; k < CH; k++) {
                    const uint32_t q = e[k];
                    const double *x = rowat(A, q & 0xffffu), *y = rowat(B, q >> 16);
                    for (int l = 0; l < L; l++) acc[k][l] = acc[k][l] + x[l] * y[l];
                }
            }
            if (SYM) {
                for (int k = 0; k < CH; k++)
                    for (int l = 0; l < L; l++) acc[k][l] = acc[k][l] + acc[k][l];
                if (G.diag)
                    for (int k = 0; k < CH; k++) {
                        const double *x = rowat(A, dg[c + k]);
                        for (int l = 0; l < L; l++) acc[k][l] = acc[k][l] + x[l] * x[l];
                    }
            }
            for (int k = 0; k < CH; k++)
                for (int l = 0; l < L; l++) O[tg[c + k]][l] = acc[k][l];
        }
        for (int c = full; c < G.ntg; c++) {
            double acc[L] = {};
            for (int j = 0; j < n; j++, e++) {
                const uint32_t q = *e;
                const double *x = rowat(A, q & 0xffffu), *y = rowat(B, q >> 16);
                for (int l = 0; l < L; l++) acc[l] = acc[l] + x[l] * y[l];
            }
            if (SYM) {
                for (int l = 0; l < L; l++) acc[l] = acc[l] + acc[l];
                if (G.diag) {
                    const double *x = rowat(A, dg[c]);
                    for (int l = 0; l < L; l++) acc[l] = acc[l] + x[l] * x[l];
                }
            }
            for (int l = 0; l < L; l++) O[tg[c]][l] = acc[l];
        }
    }
}

void mul_ref(TM &o, const Ref &a, const Ref &b, bool sym)
{
    if (g_simple) {
        mul_simple(o, a, b, sym);
        return;
    }
    const int la = a.m.lo, da = a.m.deg, lb = b.m.lo, db = b.m.deg;
    const int dlo = la + lb, dhi = std::min(K, da + db);
    const uint16_t om = a.m.mask | b.m.mask;
    if (dlo > 0)
        for (int l = 0; l < L; l++) o.C[0][l] = 0.0;
    if (dlo <= dhi) {
        const Sched &S = get_sched(a.m.mask, b.m.mask, sym, la, da, lb, db);
        if (sym) sched_kernel<true>(S, a.C, a.C, o.C);
        else sched_kernel<false>(S, a.C, b.C, o.C);
        t_pairs += S.npairs;
    }
    double nk[K + 1][L] = {};
    {
        const double(*Cs[1])[L] = {o.C};
        const Meta ms[1] = {Meta{om, dlo, dhi}};
        rows_eval<1, 1>(om, dlo, dhi, Cs, ms, nk, nk, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
            for (int l = 0; l < L; l++) nv[0][l] = std::fabs(x[0][l]);
        });
    }
    for (int l = 0; l < L; l++) nk[0][l] = std::fabs(o.C[0][l]);
    mul_rem(o, a, b);
    std::memcpy(o.nrm, nk, sizeof nk);
    set_meta(o, om, dlo, dhi);
}

// ---------------------------------------------------------------- scratch for recip, sqrt, atan
TM *scratch()
{
    thread_local std::unique_ptr<TM[]> s;
    if (!s) s.reset(new TM[4]);
    return s.get();
}

// s = abar / a0 given r0 = fl(1 / a0) (tmjet4._unit_part)
void unit_part(TM &s, const TM &a, const double r0[L])
{
    const Meta m = meta(a);
    double nk[K + 1][L] = {};
    for (int l = 0; l < L; l++) s.C[0][l] = 0.0;
    const double(*Cs[1])[L] = {a.C};
    rows_eval<1, 1>(m.mask, m.lo, m.deg, Cs, &m, nk, nk, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        for (int l = 0; l < L; l++) {
            const double v = x[0][l] * r0[l];
            s.C[r][l] = v;
            nv[0][l] = std::fabs(v);
        }
    });
    for (int l = 0; l < L; l++) {
        const double ar = std::fabs(r0[l]);
        s.rem[l] = (ar * a.rem[l] + 4 * RND * ar * nsum(a.nrm, l)) * INFL + TINY;
    }
    std::memcpy(s.nrm, nk, sizeof nk);
    set_meta(s, m.mask, std::max(1, m.lo), m.deg);
}

// p2 = s^2, p3 = p2 s, p4 = p2^2 (tmjet4._powers)
void powers(const Ref &s, TM &p2, TM &p3, TM &p4)
{
    mul_ref(p2, s, s, true);
    const Ref r2 = ref(p2);
    mul_ref(p3, r2, s, false);
    mul_ref(p4, r2, r2, true);
}

inline int maxdeg(std::initializer_list<Meta> ms)
{
    int d = 0;
    for (const Meta &m : ms)
        if (m.lo <= m.deg) d = std::max(d, m.deg);
    return d;
}

}  // namespace

const uint16_t *MMASK = g_mmask;
const int8_t *MDEG = g_mdeg;
const int8_t (*MEXP)[NV] = g_mexp;

void init() { ensure(); }

uint64_t pair_count() { return t_pairs; }

void set_simple_kernel(bool on) { g_simple = on; }

// ---------------------------------------------------------------- constructors
void var(TM &o, int k, const double lo[L], const double hi[L])
{
    ensure();
    for (int l = 0; l < L; l++) {
        double c = 0.5 * (lo[l] + hi[l]);
        c = npmin(npmax(c, lo[l]), hi[l]);
        const double r = up(npmax(c - lo[l], hi[l] - c));
        o.C[0][l] = c;
        o.C[1 + k][l] = r;
        o.rem[l] = 0.0;
        o.nrm[0][l] = std::fabs(c);
        o.nrm[1][l] = std::fabs(r);
        for (int d = 2; d <= K; d++) o.nrm[d][l] = 0.0;
    }
    set_meta(o, (uint16_t)(1u << k), 0, 1);
}

void cnst(TM &o, const double clo[L], const double chi[L])
{
    ensure();
    for (int l = 0; l < L; l++) {
        const double c = 0.5 * (clo[l] + chi[l]);
        double r = up(npmax(c - clo[l], chi[l] - c));
        if (clo[l] == chi[l]) r = 0.0;
        o.C[0][l] = c;
        o.rem[l] = r;
        o.nrm[0][l] = std::fabs(c);
        for (int d = 1; d <= K; d++) o.nrm[d][l] = 0.0;
    }
    set_meta(o, 0, 0, 0);
}

void cnst(TM &o, double clo, double chi)
{
    const double a[L] = {clo, clo, clo, clo}, b[L] = {chi, chi, chi, chi};
    cnst(o, a, b);
}

void copy(TM &o, const TM &a)
{
    if (&o == &a) return;
    const Meta m = meta(a);
    for (int l = 0; l < L; l++) o.C[0][l] = a.C[0][l];
    rows_of(m.mask, m.lo, m.deg, [&](int r, int, int) {
        for (int l = 0; l < L; l++) o.C[r][l] = a.C[r][l];
    });
    std::memcpy(o.rem, a.rem, sizeof o.rem);
    std::memcpy(o.nrm, a.nrm, sizeof o.nrm);
    set_meta(o, m.mask, m.lo, m.deg);
}

bool copy_lane(TM &o, int lo, const TM &a, int la)
{
    if (o.mask != a.mask || o.lo != a.lo || o.deg != a.deg || lo < 0 || lo >= L || la < 0 || la >= L) return false;
    const Meta m = meta(a);
    o.C[0][lo] = a.C[0][la];
    rows_of(m.mask, m.lo, m.deg, [&](int r, int, int) { o.C[r][lo] = a.C[r][la]; });
    o.rem[lo] = a.rem[la];
    for (int d = 0; d <= K; d++) o.nrm[d][lo] = a.nrm[d][la];
    return true;
}

// ---------------------------------------------------------------- elementwise
template <bool SUB>
static void addsub(TM &o, const TM &a, const TM &b)
{
    ensure();
    const Meta ma = meta(a), mb = meta(b);
    const uint16_t om = ma.mask | mb.mask;
    const int olo = std::min(ma.lo, mb.lo), odeg = std::max(ma.deg, mb.deg);
    double rem[L], nk[K + 1][L] = {};
    for (int l = 0; l < L; l++)
        rem[l] = (a.rem[l] + b.rem[l] + RND * (cnorm(a.nrm, l) + cnorm(b.nrm, l))) * INFL + TINY;
    {
        const double *x = rowp(a.C, ma, 0, 0, om), *y = rowp(b.C, mb, 0, 0, om);
        for (int l = 0; l < L; l++) {
            const double v = SUB ? x[l] - y[l] : x[l] + y[l];
            o.C[0][l] = v;
            nk[0][l] = std::fabs(v);
        }
    }
    const double(*Cs[2])[L] = {a.C, b.C};
    const Meta ms[2] = {ma, mb};
    rows_eval<2, 1>(om, olo, odeg, Cs, ms, nk, nk, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        double *z = o.C[r];
        for (int l = 0; l < L; l++) {
            const double v = SUB ? x[0][l] - x[1][l] : x[0][l] + x[1][l];
            z[l] = v;
            nv[0][l] = std::fabs(v);
        }
    });
    std::memcpy(o.rem, rem, sizeof rem);
    std::memcpy(o.nrm, nk, sizeof nk);
    set_meta(o, om, olo, odeg);
}

void add(TM &o, const TM &a, const TM &b) { addsub<false>(o, a, b); }
void sub(TM &o, const TM &a, const TM &b) { addsub<true>(o, a, b); }

void neg(TM &o, const TM &a)
{
    const Meta m = meta(a);
    for (int l = 0; l < L; l++) o.C[0][l] = -a.C[0][l];
    rows_of(m.mask, m.lo, m.deg, [&](int r, int, int) {
        for (int l = 0; l < L; l++) o.C[r][l] = -a.C[r][l];
    });
    if (&o != &a) {
        std::memcpy(o.rem, a.rem, sizeof o.rem);
        std::memcpy(o.nrm, a.nrm, sizeof o.nrm);
    }
    set_meta(o, m.mask, m.lo, m.deg);
}

void scale(TM &o, const TM &a, const double c[L])
{
    const Meta m = meta(a);
    double rem[L], nk[K + 1][L] = {};
    for (int l = 0; l < L; l++) {
        const double ac = std::fabs(c[l]);
    if (!(ac==0 || ac>=0x1p-900)) scale_warning |= 32u;
        rem[l] = (ac * a.rem[l] + RND * ac * cnorm(a.nrm, l)) * INFL + TINY;
    }
    for (int l = 0; l < L; l++) {
        o.C[0][l] = a.C[0][l] * c[l];
        nk[0][l] = std::fabs(o.C[0][l]);
    }
    const double(*Cs[1])[L] = {a.C};
    rows_eval<1, 1>(m.mask, m.lo, m.deg, Cs, &m, nk, nk, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        for (int l = 0; l < L; l++) {
            const double v = x[0][l] * c[l];
            o.C[r][l] = v;
            nv[0][l] = std::fabs(v);
        }
    });
    std::memcpy(o.rem, rem, sizeof rem);
    std::memcpy(o.nrm, nk, sizeof nk);
    set_meta(o, m.mask, m.lo, m.deg);
}

void scale(TM &o, const TM &a, double c)
{
    const double cc[L] = {c, c, c, c};
    scale(o, a, cc);
}

void scale_iv(TM &o, const TM &a, double clo, double chi)
{
    const double c = 0.5 * (clo + chi);
    const double w = up(npmax(c - clo, chi - c));
    double extra[L];
    for (int l = 0; l < L; l++) extra[l] = w * (cnorm(a.nrm, l) + a.rem[l]);
    scale(o, a, c);
    for (int l = 0; l < L; l++) o.rem[l] = (o.rem[l] + extra[l]) * INFL + TINY;
}

void where(TM &o, const bool sel[L], const TM &a, const TM &b)
{
    const Meta ma = meta(a), mb = meta(b);
    const uint16_t om = ma.mask | mb.mask;
    const int olo = std::min(ma.lo, mb.lo), odeg = std::max(ma.deg, mb.deg);
    double rem[L], nk[K + 1][L] = {};
    for (int l = 0; l < L; l++) rem[l] = sel[l] ? a.rem[l] : b.rem[l];
    {
        const double *x = rowp(a.C, ma, 0, 0, om), *y = rowp(b.C, mb, 0, 0, om);
        for (int l = 0; l < L; l++) {
            o.C[0][l] = sel[l] ? x[l] : y[l];
            nk[0][l] = std::fabs(o.C[0][l]);
        }
    }
    const double(*Cs[2])[L] = {a.C, b.C};
    const Meta ms[2] = {ma, mb};
    rows_eval<2, 1>(om, olo, odeg, Cs, ms, nk, nk, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        for (int l = 0; l < L; l++) {
            const double v = sel[l] ? x[0][l] : x[1][l];
            o.C[r][l] = v;
            nv[0][l] = std::fabs(v);
        }
    });
    std::memcpy(o.rem, rem, sizeof rem);
    std::memcpy(o.nrm, nk, sizeof nk);
    set_meta(o, om, olo, odeg);
}

// ---------------------------------------------------------------- products
void mul(TM &o, const TM &a, const TM &b)
{
    ensure();
    if (&o == &a || &o == &b) std::abort();
    mul_ref(o, ref(a), ref(b), false);
}

void sqr(TM &o, const TM &a)
{
    ensure();
    if (&o == &a) std::abort();
    const Ref r = ref(a);
    mul_ref(o, r, r, true);
}

// ---------------------------------------------------------------- functions
void recip(Ctx &ctx, TM &o, const TM &a)
{
    ensure();
    if (&o == &a) std::abort();
    TM *W = scratch();
    TM &s = W[0], &p2 = W[1], &p3 = W[2], &p4 = W[3];
    double r0[L], tau[L];
    bool bad[L];
    for (int l = 0; l < L; l++) {
        double B = (nsum(a.nrm, l) + a.rem[l]) * INFL;           // _split
        double A0 = std::fabs(a.C[0][l]);
        bad[l] = !(A0 > B * (1.0 + 1e-9));
        if (bad[l]) ctx.bad[l] = 1;
        const double a0 = bad[l] ? 1.0 : a.C[0][l];
    if (!(std::fabs(a0)>=0x1p-300 && std::fabs(a0)<=0x1p300)) scale_warning |= 64u;
        if (bad[l]) {
            A0 = 1.0;
            B = 0.0;
        }
        r0[l] = 1.0 / a0;
        tau[l] = B / A0 * (1.0 + 1e-12);
    }
    unit_part(s, a, r0);
    const Ref rs = ref(s);
    powers(rs, p2, p3, p4);
    const Meta ms = meta(s), m2 = meta(p2), m3 = meta(p3), m4 = meta(p4);
    const uint16_t om = a.mask;
    const int odeg = maxdeg({ms, m2, m3, m4});
    double qrem[L], qn[K + 1][L] = {}, on[K + 1][L] = {};
    for (int l = 0; l < L; l++) {
        const double t = tau[l], t2 = t * t, t5 = t2 * t2 * t;
        qrem[l] = (s.rem[l] + p2.rem[l] + p3.rem[l] + p4.rem[l]
                   + RND * (1.0 + cnorm(s.nrm, l) + cnorm(p2.nrm, l) + cnorm(p3.nrm, l) + cnorm(p4.nrm, l))
                   + t5 / (1.0 - t)) * INFL + TINY;
    }
    // q = 1 - s + p2 - p3 + p4, written as the reference: ((p2 - s) - p3) + p4, then c0 += 1; o = q * r0
    for (int l = 0; l < L; l++) {
        const double q = 1.0;           // all of s, p2, p3, p4 have lowest degree >= 1
        qn[0][l] = q;
        o.C[0][l] = q * r0[l];
        on[0][l] = std::fabs(o.C[0][l]);
    }
    const double(*Cs[4])[L] = {s.C, p2.C, p3.C, p4.C};
    const Meta mv[4] = {ms, m2, m3, m4};
    rows_eval<4, 2>(om, 1, odeg, Cs, mv, qn, on, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        const double *xs = x[0], *x2 = x[1], *x3 = x[2], *x4 = x[3];
        for (int l = 0; l < L; l++) {
            const double q = ((x2[l] - xs[l]) - x3[l]) + x4[l];
            nv[0][l] = std::fabs(q);
            const double v = q * r0[l];
            o.C[r][l] = v;
            nv[1][l] = std::fabs(v);
        }
    });
    for (int l = 0; l < L; l++) {
        const double ar = std::fabs(r0[l]), qc = cnorm(qn, l);
        double rem = (ar * qrem[l] + RND * ar * qc) * INFL + TINY;          // jscale(q, r0)
        rem = (rem + 4 * RND * ar * (qc + qrem[l])) * INFL + TINY;          // 1/a0 is rounded
        o.rem[l] = bad[l] ? 0.0 : rem;
    }
    std::memcpy(o.nrm, on, sizeof on);
    set_meta(o, om, 0, odeg);
}

void sqrt(Ctx &ctx, TM &o, const TM &a)
{
    ensure();
    if (&o == &a) std::abort();
    TM *W = scratch();
    TM &s = W[0], &p2 = W[1], &p3 = W[2], &p4 = W[3];
    double r0[L], tau[L], a0v[L];
    bool bad[L];
    for (int l = 0; l < L; l++) {
        double B = (nsum(a.nrm, l) + a.rem[l]) * INFL;
        bad[l] = !(a.C[0][l] > B * (1.0 + 1e-9));
        if (bad[l]) ctx.bad[l] = 1;
        const double a0 = bad[l] ? 1.0 : a.C[0][l];
    if (!(std::fabs(a0)>=0x1p-300 && std::fabs(a0)<=0x1p300)) scale_warning |= 64u;
        if (bad[l]) B = 0.0;
        a0v[l] = a0;
        r0[l] = 1.0 / a0;
        tau[l] = B / a0 * (1.0 + 1e-12);
    }
    unit_part(s, a, r0);
    const Ref rs = ref(s);
    powers(rs, p2, p3, p4);
    const Meta ms = meta(s), m2 = meta(p2), m3 = meta(p3), m4 = meta(p4);
    const uint16_t om = a.mask;
    const int odeg = maxdeg({ms, m2, m3, m4});
    double qrem[L], g[L], qn[K + 1][L] = {}, on[K + 1][L] = {};
    for (int l = 0; l < L; l++) {
        const double t = tau[l], t2 = t * t, t5 = t2 * t2 * t, u = 1.0 - t, u2 = u * u;
        const double R = 7.0 / 256.0 * t5 / ((u2 * u2) * std::sqrt(u)) * (1.0 + 1e-9);
        qrem[l] = (0.5 * s.rem[l] + 0.125 * p2.rem[l] + 0.0625 * p3.rem[l] + 0.0390625 * p4.rem[l]
                   + RND * (1.0 + cnorm(s.nrm, l) + cnorm(p2.nrm, l) + cnorm(p3.nrm, l) + cnorm(p4.nrm, l)) + R)
                  * INFL + TINY;
        g[l] = std::sqrt(a0v[l]);
    }
    for (int l = 0; l < L; l++) {
        const double q = 1.0;
        qn[0][l] = q;
        o.C[0][l] = q * g[l];
        on[0][l] = std::fabs(o.C[0][l]);
    }
    const double(*Cs[4])[L] = {s.C, p2.C, p3.C, p4.C};
    const Meta mv[4] = {ms, m2, m3, m4};
    rows_eval<4, 2>(om, 1, odeg, Cs, mv, qn, on, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        const double *xs = x[0], *x2 = x[1], *x3 = x[2], *x4 = x[3];
        for (int l = 0; l < L; l++) {
            const double q = ((0.5 * xs[l] - 0.125 * x2[l]) + 0.0625 * x3[l]) - 0.0390625 * x4[l];
            nv[0][l] = std::fabs(q);
            const double v = q * g[l];
            o.C[r][l] = v;
            nv[1][l] = std::fabs(v);
        }
    });
    for (int l = 0; l < L; l++) {
        const double qc = cnorm(qn, l);
        double rem = (g[l] * qrem[l] + RND * g[l] * qc) * INFL + TINY;      // jscale(q, g)
        rem = (rem + 4 * RND * g[l] * (qc + qrem[l])) * INFL + TINY;        // sqrt(a0) is rounded
        o.rem[l] = bad[l] ? 0.0 : rem;
    }
    std::memcpy(o.nrm, on, sizeof on);
    set_meta(o, om, 0, odeg);
}

void atan(Ctx &ctx, TM &o, const TM &a)
{
    ensure();
    if (&o == &a) std::abort();
    TM *W = scratch();
    TM &p2 = W[1], &p3 = W[2], &p4 = W[3];
    // s = a - a0: a view of a with lowest degree >= 1 and |c0| = 0 (the norms of degree >= 1 are those of a)
    Ref s = ref(a);
    s.m.lo = std::max(1, s.m.lo);
    for (int l = 0; l < L; l++) s.n[0][l] = 0.0;
    powers(s, p2, p3, p4);
    double v[L], k1[L], k2[L], k3[L], k4[L], rem[L];
    for (int l = 0; l < L; l++) {
        const double B = (nsum(a.nrm, l) + a.rem[l]) * INFL;
        const double a0 = a.C[0][l];
    if (!(B<=0x1p180 && std::fabs(a0)<=0x1p80)) scale_warning |= 128u;
        double lo, hi;
        if (!atan_bounds(a0, lo, hi)) ctx.bad[l] = 1;   // NaN bounds follow and poison the result
        v[l] = 0.5 * (lo + hi);
        const double w = up(npmax(v[l] - lo, hi - v[l]));
        const double a2 = a0 * a0, d = 1.0 / (1.0 + a2), d2 = d * d;
        k1[l] = d;
        k2[l] = -a0 * d2;
        k3[l] = (3.0 * a2 - 1.0) * d2 * d / 3.0;
        k4[l] = a0 * (1.0 - a2) * d2 * d2;
        const double k1a = std::fabs(k1[l]), k2a = std::fabs(k2[l]);
        const double k3a = (3.0 * a2 + 1.0) * d2 * d / 3.0;
        const double k4a = std::fabs(a0) * (1.0 + a2) * d2 * d2;
        const double B2 = B * B;
        const double r = (k1a * s.rem[l] + k2a * p2.rem[l] + k3a * p3.rem[l] + k4a * p4.rem[l]
                          + 8 * RND * (k1a * (s.n[0][l] + nsum(s.n, l)) + k2a * cnorm(p2.nrm, l)
                                       + k3a * cnorm(p3.nrm, l) + k4a * cnorm(p4.nrm, l))
                          + 8 * RND * (k1a * B + k2a * B2 + k3a * B2 * B + k4a * B2 * B2)
                          + B2 * B2 * B / 5.0 * (1.0 + 1e-9) + w
                          + RND * (std::fabs(v[l]) + k2a * std::fabs(p2.C[0][l]) + k3a * std::fabs(p3.C[0][l])
                                   + k4a * std::fabs(p4.C[0][l])));
        rem[l] = r * INFL + TINY;
    }
    const Meta ms = s.m, m2 = meta(p2), m3 = meta(p3), m4 = meta(p4);
    const uint16_t om = a.mask;
    const int odeg = maxdeg({ms, m2, m3, m4});
    double on[K + 1][L] = {};
    for (int l = 0; l < L; l++) {
        // row 0: k1 * 0 + k2 * p2_0 + k3 * p3_0 + k4 * p4_0 + v (p2_0 = p3_0 = p4_0 = 0 since s_0 = 0)
        const double c = ((k1[l] * 0.0 + k2[l] * p2.C[0][l]) + k3[l] * p3.C[0][l]) + k4[l] * p4.C[0][l];
        o.C[0][l] = c + v[l];
        on[0][l] = std::fabs(o.C[0][l]);
    }
    const double(*Cs[4])[L] = {a.C, p2.C, p3.C, p4.C};
    const Meta mv[4] = {ms, m2, m3, m4};
    rows_eval<4, 1>(om, 1, odeg, Cs, mv, on, on, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        const double *xs = x[0], *x2 = x[1], *x3 = x[2], *x4 = x[3];
        for (int l = 0; l < L; l++) {
            const double c = ((k1[l] * xs[l] + k2[l] * x2[l]) + k3[l] * x3[l]) + k4[l] * x4[l];
            o.C[r][l] = c;
            nv[0][l] = std::fabs(c);
        }
    });
    std::memcpy(o.rem, rem, sizeof rem);
    std::memcpy(o.nrm, on, sizeof on);
    set_meta(o, om, 0, odeg);
}

// ---------------------------------------------------------------- bounds
// bound(): for t in [-1, 1]^10 a monomial with all exponents even (t_k^2, t_k^4, t_k^2 t_l^2) lies in [0, 1], so its
// term c t^m lies in [min(c, 0), max(c, 0)]; every other monomial of degree >= 1 lies in [-1, 1]. The sums below are
// sequential sums of at most 1001 nonnegative floats (relative error < 1001 u < 1.2e-13), so the slack of 1e-12 times
// the total covers all summation errors, and the final nextafter covers the last rounding (as in tmjet4.bound).
void bound(const TM &a, double lo[L], double hi[L])
{
    ensure();
    const Meta m = meta(a);
    // three sums per lane (positive and negative parts of the even terms, absolute values of the others), as
    // partial sums over rows taken four at a time (see the note on rows_norm)
    double nP[K + 1][L], nN[K + 1][L], nA[K + 1][L];
    const double(*Cs[1])[L] = {a.C};
    rows_eval<1, 2>(m.mask, m.lo, m.deg, Cs, &m, nP, nN, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        const double *c = x[0];
        const bool ev = g_even[r];
        for (int l = 0; l < L; l++) {
            nv[0][l] = ev ? npmax(c[l], 0.0) : 0.0;
            nv[1][l] = ev ? npmax(-c[l], 0.0) : 0.0;
        }
    });
    rows_eval<1, 1>(m.mask, m.lo, m.deg, Cs, &m, nA, nA, [&](const double *const *x, [[maybe_unused]] int r, double (*nv)[L]) __attribute__((always_inline)) {
        const double *c = x[0];
        const bool ev = g_even[r];
        for (int l = 0; l < L; l++) nv[0][l] = ev ? 0.0 : std::fabs(c[l]);
    });
    for (int l = 0; l < L; l++) {
        const double pos = ((nP[1][l] + nP[2][l]) + nP[3][l]) + nP[4][l];
        const double negs = ((nN[1][l] + nN[2][l]) + nN[3][l]) + nN[4][l];
        const double absr = ((nA[1][l] + nA[2][l]) + nA[3][l]) + nA[4][l];
        const double c0 = a.C[0][l];
        const double slack = 1e-12 * (std::fabs(c0) + absr + pos + negs + a.rem[l]);
        lo[l] = dn(c0 - (absr + negs + a.rem[l] + slack));
        hi[l] = up(c0 + (absr + pos + a.rem[l] + slack));
    }
}

void bound_ref(const TM &a, double lo[L], double hi[L])
{
    ensure();
    const Meta m = meta(a);
    double off[L] = {}, dpos[L] = {}, dneg[L] = {};
    if (m.lo <= 2 && m.deg >= 2) {
        const int16_t *rows = g_rows[m.mask];
        for (int i = g_roff[m.mask][2]; i < g_roff[m.mask][3]; i++) {
            const int r = rows[i];
            const double *c = a.C[r];
            if (g_tup[r][0] == g_tup[r][1]) {
                for (int l = 0; l < L; l++) {
                    dpos[l] = dpos[l] + npmax(c[l], 0.0);
                    dneg[l] = dneg[l] + npmax(-c[l], 0.0);
                }
            } else {
                for (int l = 0; l < L; l++) off[l] = off[l] + std::fabs(c[l]);
            }
        }
    }
    for (int l = 0; l < L; l++) {
        const double c0 = a.C[0][l], n1 = a.nrm[1][l], hi_ord = a.nrm[3][l] + a.nrm[4][l];
        const double slack = 1e-12 * (std::fabs(c0) + n1 + off[l] + dpos[l] + dneg[l] + hi_ord + a.rem[l]);
        lo[l] = dn(c0 - (n1 + off[l] + dneg[l] + hi_ord + a.rem[l] + slack));
        hi[l] = up(c0 + (n1 + off[l] + dpos[l] + hi_ord + a.rem[l] + slack));
    }
}

// ---------------------------------------------------------------- atan of a float (ivjet.atan_bounds)
static inline void i_mul(double alo, double ahi, double blo, double bhi, double &lo, double &hi)
{
    const double p1 = alo * blo, p2 = alo * bhi, p3 = ahi * blo, p4 = ahi * bhi;
    lo = dn(npmin(npmin(p1, p2), npmin(p3, p4)));
    hi = up(npmax(npmax(p1, p2), npmax(p3, p4)));
}

bool atan_bounds(double t, double &lo, double &hi)
{
    const double a = std::fabs(t);
    const bool big = a > 1.0;
    const double safe = big ? a : 1.0;
    double ulo = big ? dn(1.0 / safe) : a;
    double uhi = big ? up(1.0 / safe) : a;
    for (int it = 0; it < 3; it++) {   // u -> u / (1 + sqrt(1 + u^2)) halves the angle; increasing in u >= 0
        const double slo = dn(std::sqrt(dn(1.0 + dn(ulo * ulo))));
        const double shi = up(std::sqrt(up(1.0 + up(uhi * uhi))));
        const double dlo = dn(1.0 + slo), dhi = up(1.0 + shi);
        ulo = npmax(dn(ulo / dhi), 0.0);
        uhi = up(uhi / dlo);
    }
    if (!(uhi < 0.0986)) {
        lo = hi = NAN;
        return false;
    }
    const double u2lo = npmax(dn(ulo * ulo), 0.0), u2hi = up(uhi * uhi);
    // atan(u) = u (1 - u^2/3 + ... - u^18/19) + R, |R| <= u^21/21 < 1e-22
    double slo = dn(1.0 / 19.0), shi = up(1.0 / 19.0);
    for (int k = 17; k >= 1; k -= 2) {
        double plo, phi;
        i_mul(u2lo, u2hi, slo, shi, plo, phi);
        const double nlo = dn(dn(1.0 / k) - phi), nhi = up(up(1.0 / k) - plo);
        slo = nlo;
        shi = nhi;
    }
    double rlo, rhi;
    i_mul(ulo, uhi, slo, shi, rlo, rhi);
    rlo = dn(8.0 * dn(rlo - 1e-22));
    rhi = up(8.0 * up(rhi + 1e-22));
    rlo = npmax(rlo, 0.0);
    const double flo = big ? dn(PI_LO / 2 - rhi) : rlo;
    const double fhi = big ? up(PI_HI / 2 - rlo) : rhi;
    if (t < 0) {
        lo = -fhi;
        hi = -flo;
    } else {
        lo = flo;
        hi = fhi;
    }
    return true;
}

}  // namespace tm4
