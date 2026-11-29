// Rigorous outward-rounded binary64 interval C++ core for Condition (T)
// of the D5 and D6 Coupled Nested Bonferroni Truncated-Voronoi Verifiers.
//
// Compile:
//   clang++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math -shared -fPIC \
//       fast_verify_core.cpp -o libtruncvor_verify.dylib
//
// Mathematical soundness contract:
//   - Strict IEEE-754 binary64 round-to-nearest-even (checked at runtime).
//   - Every elementary interval operation steps 1 ULP outward via std::nextafter
//     and checks std::isfinite; any nonfinite/ambiguous result fails closed.
//   - Exact Bernstein de Casteljau midpoint split and left/right clip with the
//     same proved error propagation as verify_d5_bonferroni.py / verify_d6_bonferroni.py.
//   - Exact interval endpoint tracking (lo_iv, hi_iv per axis) guaranteeing the
//     geometric box [lo_iv.lo, hi_iv.hi] ALWAYS encloses the true affine Bernstein box.
//   - Active pocket Tests 1, 2, 3 (weighted Cauchy-Schwarz + 1-line algebraic simplex
//     upper bound) run in outward binary64 interval arithmetic; any box not closed
//     algebraically delegates to Python's 200-bit Arb callback (Test 4 / radial Arb).

#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <vector>

namespace {

constexpr double INF = std::numeric_limits<double>::infinity();
constexpr double MIN_SUBNORMAL = std::numeric_limits<double>::denorm_min();
constexpr double EPS52 = 2.220446049250313080847263336181640625e-16; // 2^-52

inline double up(double x) {
    if (!std::isfinite(x)) return INF;
    return std::nextafter(x, INF);
}

inline double dn(double x) {
    if (!std::isfinite(x)) return -INF;
    return std::nextafter(x, -INF);
}

struct Iv {
    double lo;
    double hi;
};

inline bool iv_finite(Iv a) {
    return std::isfinite(a.lo) && std::isfinite(a.hi) && a.lo <= a.hi;
}

inline Iv iv_add(Iv a, Iv b) {
    return {dn(a.lo + b.lo), up(a.hi + b.hi)};
}

inline Iv iv_sub(Iv a, Iv b) {
    return {dn(a.lo - b.hi), up(a.hi - b.lo)};
}

inline Iv iv_mul(Iv a, Iv b) {
    double p1 = a.lo * b.lo;
    double p2 = a.lo * b.hi;
    double p3 = a.hi * b.lo;
    double p4 = a.hi * b.hi;
    double lo = std::min(std::min(p1, p2), std::min(p3, p4));
    double hi = std::max(std::max(p1, p2), std::max(p3, p4));
    return {dn(lo), up(hi)};
}

inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0.0) {
        return {dn(a.lo * a.lo), up(a.hi * a.hi)};
    }
    if (a.hi <= 0.0) {
        return {dn(a.hi * a.hi), up(a.lo * a.lo)};
    }
    double m = std::max(a.lo * a.lo, a.hi * a.hi);
    return {0.0, up(m)};
}

// Requires b.lo > 0.0
inline Iv iv_div_pos(Iv a, Iv b) {
    double q1 = a.lo / b.lo;
    double q2 = a.lo / b.hi;
    double q3 = a.hi / b.lo;
    double q4 = a.hi / b.hi;
    double lo = std::min(std::min(q1, q2), std::min(q3, q4));
    double hi = std::max(std::max(q1, q2), std::max(q3, q4));
    return {dn(lo), up(hi)};
}

// Requires a.hi >= 0.0
inline Iv iv_sqrt(Iv a) {
    double lo = (a.lo <= 0.0) ? 0.0 : dn(std::sqrt(a.lo));
    double hi = up(std::sqrt(a.hi));
    return {lo, hi};
}

inline double outward_sum(double a, double b) {
    return up(a + b);
}

// Outward upper bound on max_i (B[i] + err)
inline double tensor_ub(const double* B, int n, double err) {
    double m = -INF;
    for (int i = 0; i < n; ++i) {
        if (!std::isfinite(B[i])) return INF;  // audit 2026-11-26: NaN/inf entries fail closed
        if (B[i] > m) m = B[i];
    }
    return outward_sum(m, err);
}

inline double tensor_max_abs(const double* B, int n, double err) {
    double m = 0.0;
    for (int i = 0; i < n; ++i) {
        if (!std::isfinite(B[i])) return INF;  // audit 2026-11-26: NaN/inf entries fail closed
        double v = std::fabs(B[i]);
        if (v > m) m = v;
    }
    return outward_sum(m, err);
}

// Exact midpoint split along axis (0, 1, or 2) for a (d+1)x(d+1)x(d+1) tensor.
// Error bound matches verify_d5_bonferroni.py / verify_d6_bonferroni.py:
//   step_err = outward_sum(4*d * 2^-52 * max_abs, 4*d * MIN_SUBNORMAL)
//   err_new  = outward_sum(err, step_err)
void split_bernstein_3d(
    const double* B, int deg, double err, int axis,
    double* BL, double* BR, double& err_new
) {
    const int n1 = deg + 1;
    const int ntot = n1 * n1 * n1;
    const double max_abs = tensor_max_abs(B, ntot, err);
    const double step_err = outward_sum(up(up(4.0 * deg * EPS52) * max_abs), up(4.0 * deg * MIN_SUBNORMAL));
    err_new = outward_sum(err, step_err);

    double w[32]; // deg <= 30
    if (axis == 0) {
        const int s0 = n1 * n1;
        for (int j = 0; j < n1; ++j) {
            for (int k = 0; k < n1; ++k) {
                const int base = j * n1 + k;
                for (int i = 0; i < n1; ++i) w[i] = B[i * s0 + base];
                BL[0 * s0 + base] = w[0];
                BR[deg * s0 + base] = w[deg];
                for (int step = 1; step <= deg; ++step) {
                    for (int i = 0; i <= deg - step; ++i) {
                        w[i] = 0.5 * (w[i] + w[i + 1]);
                    }
                    BL[step * s0 + base] = w[0];
                    BR[(deg - step) * s0 + base] = w[deg - step];
                }
            }
        }
    } else if (axis == 1) {
        const int s0 = n1 * n1;
        for (int i = 0; i < n1; ++i) {
            const int b0 = i * s0;
            for (int k = 0; k < n1; ++k) {
                for (int j = 0; j < n1; ++j) w[j] = B[b0 + j * n1 + k];
                BL[b0 + 0 * n1 + k] = w[0];
                BR[b0 + deg * n1 + k] = w[deg];
                for (int step = 1; step <= deg; ++step) {
                    for (int j = 0; j <= deg - step; ++j) {
                        w[j] = 0.5 * (w[j] + w[j + 1]);
                    }
                    BL[b0 + step * n1 + k] = w[0];
                    BR[b0 + (deg - step) * n1 + k] = w[deg - step];
                }
            }
        }
    } else {
        const int s0 = n1 * n1;
        for (int i = 0; i < n1; ++i) {
            for (int j = 0; j < n1; ++j) {
                const int base = i * s0 + j * n1;
                for (int k = 0; k < n1; ++k) w[k] = B[base + k];
                BL[base + 0] = w[0];
                BR[base + deg] = w[deg];
                for (int step = 1; step <= deg; ++step) {
                    for (int k = 0; k <= deg - step; ++k) {
                        w[k] = 0.5 * (w[k] + w[k + 1]);
                    }
                    BL[base + step] = w[0];
                    BR[base + deg - step] = w[deg - step];
                }
            }
        }
    }
}

// Right clip along axis 2: [0, 1] -> [0, t]
void clip_right_axis2(double* B, int deg, double& err, double t) {
    const int n1 = deg + 1;
    const int ntot = n1 * n1 * n1;
    const double max_abs = tensor_max_abs(B, ntot, err);
    const double step_err = outward_sum(up(up(8.0 * deg * EPS52) * max_abs), up(8.0 * deg * MIN_SUBNORMAL));
    err = outward_sum(err, step_err);

    const double omt = 1.0 - t;
    double w[32];
    const int s0 = n1 * n1;
    for (int i = 0; i < n1; ++i) {
        for (int j = 0; j < n1; ++j) {
            const int base = i * s0 + j * n1;
            for (int k = 0; k < n1; ++k) w[k] = B[base + k];
            B[base + 0] = w[0];
            for (int step = 1; step <= deg; ++step) {
                for (int k = 0; k <= deg - step; ++k) {
                    w[k] = omt * w[k] + t * w[k + 1];
                }
                B[base + step] = w[0];
            }
        }
    }
}

// Left clip along axis 2: [0, 1] -> [1 - len, 1] (exact flip + right clip + flip)
void clip_left_axis2(double* B, int deg, double& err, double len) {
    const int n1 = deg + 1;
    const int ntot = n1 * n1 * n1;
    const double max_abs = tensor_max_abs(B, ntot, err);
    const double step_err = outward_sum(up(up(8.0 * deg * EPS52) * max_abs), up(8.0 * deg * MIN_SUBNORMAL));
    err = outward_sum(err, step_err);

    const double omt = 1.0 - len;
    double w[32];
    const int s0 = n1 * n1;
    for (int i = 0; i < n1; ++i) {
        for (int j = 0; j < n1; ++j) {
            const int base = i * s0 + j * n1;
            // Reversed load
            for (int k = 0; k < n1; ++k) w[k] = B[base + deg - k];
            B[base + deg] = w[0];
            for (int step = 1; step <= deg; ++step) {
                for (int k = 0; k <= deg - step; ++k) {
                    w[k] = omt * w[k] + len * w[k + 1];
                }
                B[base + deg - step] = w[0];
            }
        }
    }
}

// Rigorous outward binary64 pairwise-disjoint check (pure algebra, 0 transcendentals!):
// For two caps e_i.x >= h_i, e_j.x >= h_j with e_i.e_j <= u_hi < 1,
// any w1, w2 >= 0 gives |x|^2 >= (w1 h_i + w2 h_j)^2 / (w1^2 + w2^2 + 2 w1 w2 u_hi).
inline bool pair_disjoint_algebraic(Iv H1, Iv H2, double u_hi, double R_sq_hi) {
    if (u_hi <= -1.0) return true;
    if (u_hi >= 1.0) return false;
    double h1f = H1.lo, h2f = H2.lo;
    double w1 = std::max(0.0, h1f - u_hi * h2f);
    double w2 = std::max(0.0, h2f - u_hi * h1f);
    if (!std::isfinite(w1) || !std::isfinite(w2) || (w1 + w2) <= 1e-12) {
        w1 = 1.0; w2 = 1.0;
    }
    Iv W1 = {w1, w1}, W2 = {w2, w2};
    Iv den = iv_add(iv_add(iv_sqr(W1), iv_sqr(W2)), iv_mul({2.0, 2.0}, iv_mul(iv_mul(W1, W2), {u_hi, u_hi})));
    if (!iv_finite(den) || den.lo <= 0.0) return false;
    Iv num = iv_add(iv_mul(W1, H1), iv_mul(W2, H2));
    Iv cs = iv_div_pos(iv_sqr(num), den);
    return iv_finite(cs) && cs.lo >= R_sq_hi;
}

// Rigorous outward binary64 1-line 2-facet algebraic upper bound on Pi_dim^(2)(d1, d2, u; R):
//   D5: Pi_5^(2) <= (4*pi/105) * (R^2 - |p0|^2)^(7/2) / (mu1 * mu2 * sqrt(1 - u^2))
//   D6: Pi_6^(2) <= (pi^2/96)  * (R^2 - |p0|^2)^4     / (mu1 * mu2 * sqrt(1 - u^2))
// Valid whenever u in (-1, 1), mu = G_2^{-1} h > 0, and |p0|^2 = h^T mu < R^2.
// Monotonicity: since Pi_dim^(2) is increasing in u, evaluating at the upper endpoint u_hi
// bounds ALL u <= u_hi! Returns true ONLY if Pi_dim^(2) <= -poly_ub is PROVED outward.
inline bool pair_simplex_closes(int dim, Iv H1, Iv H2, double u_hi, double R_sq_hi, double pi_hi, double poly_ub) {
    if (u_hi <= -1.0) return true;
    if (u_hi >= 1.0) return false;
    Iv U = {u_hi, u_hi};
    Iv det = iv_sub({1.0, 1.0}, iv_sqr(U));
    if (!iv_finite(det) || det.lo <= 0.0) return false;
    Iv mu1 = iv_div_pos(iv_sub(H1, iv_mul(U, H2)), det);
    Iv mu2 = iv_div_pos(iv_sub(H2, iv_mul(U, H1)), det);
    if (!iv_finite(mu1) || !iv_finite(mu2) || mu1.lo <= 0.0 || mu2.lo <= 0.0) return false;
    Iv p0_sq = iv_add(iv_mul(H1, mu1), iv_mul(H2, mu2));
    if (!iv_finite(p0_sq)) return false;
    if (p0_sq.lo >= R_sq_hi) return true;
    double rem_hi = up(R_sq_hi - p0_sq.lo);
    if (rem_hi <= 0.0) return true;
    Iv sq_det = iv_sqrt(det);
    if (!iv_finite(sq_det) || sq_det.lo <= 0.0) return false;
    double c_den = (dim == 5) ? 105.0 : 96.0;
    Iv denom = iv_mul(iv_mul({c_den, c_den}, iv_mul(mu1, mu2)), sq_det);
    if (!iv_finite(denom) || denom.lo <= 0.0) return false;
    Iv rem_iv = {0.0, rem_hi};
    Iv rem2 = iv_sqr(rem_iv);
    double num_hi;
    if (dim == 5) {
        Iv rem35 = iv_mul(iv_mul(rem2, rem_iv), iv_sqrt(rem_iv));
        num_hi = up(up(4.0 * pi_hi) * rem35.hi);
    } else {
        Iv rem4 = iv_sqr(rem2);
        num_hi = up(up(pi_hi * pi_hi) * rem4.hi);
    }
    double ub = up(num_hi / denom.lo);
    return std::isfinite(ub) && outward_sum(poly_ub, ub) <= 0.0;
}

// Rigorous outward binary64 algebraic Tests 0, 1, 2, 3, 4-alg for Pi_dim^(3) <= -poly_ub.
// Returns true ONLY if Pi_dim^(3)(d1, d2, d3, u) <= -poly_ub is PROVED outward on the full box.
// Returns false if undetermined (caller must fall back to radial B&B or 200-bit Arb).
bool pi3_algebraic_closes(
    int dim,
    double d1, double d2, double d3,
    double a_lo, double a_hi,
    double b_lo, double b_hi,
    double c_lo, double c_hi,
    double R_sq_lo, double R_sq_hi,
    double pi_hi,
    double poly_ub
) {
    Iv H1 = {dn(0.5 * d1), up(0.5 * d1)};
    Iv H2 = {dn(0.5 * d2), up(0.5 * d2)};
    Iv H3 = {dn(0.5 * d3), up(0.5 * d3)};

    // Test 0: Pairwise algebraic cap disjointness (Pi_2 == 0 => Pi_3 == 0!)
    if (pair_disjoint_algebraic(H1, H2, a_hi, R_sq_hi)) return true;
    if (pair_disjoint_algebraic(H1, H3, b_hi, R_sq_hi)) return true;
    if (pair_disjoint_algebraic(H2, H3, c_hi, R_sq_hi)) return true;

    // Test 0b: 1-line algebraic 2-facet upper bound on Pi_2 (eliminates ~99% of Arb fallbacks!)
    if (pair_simplex_closes(dim, H1, H2, a_hi, R_sq_hi, pi_hi, poly_ub)) return true;
    if (pair_simplex_closes(dim, H1, H3, b_hi, R_sq_hi, pi_hi, poly_ub)) return true;
    if (pair_simplex_closes(dim, H2, H3, c_hi, R_sq_hi, pi_hi, poly_ub)) return true;

    // Test 1: w = (1, 1, 1) Cauchy-Schwarz
    {
        Iv sum_u = iv_add(iv_add({a_hi, a_hi}, {b_hi, b_hi}), {c_hi, c_hi});
        Iv den1 = iv_add({3.0, 3.0}, iv_mul({2.0, 2.0}, sum_u));
        if (iv_finite(den1) && den1.lo > 0.0) {
            Iv sh = iv_add(iv_add(H1, H2), H3);
            Iv cs1 = iv_div_pos(iv_sqr(sh), den1);
            if (iv_finite(cs1) && cs1.lo >= R_sq_hi) return true;
        }
    }

    // Test 2: Midpoint dual weights w >= 0 (any w >= 0 is a valid dual proposal!)
    {
        double am = 0.5 * (a_lo + a_hi);
        double bm = 0.5 * (b_lo + b_hi);
        double cm = 0.5 * (c_lo + c_hi);
        double det_m = 1.0 - am * am - bm * bm - cm * cm + 2.0 * am * bm * cm;
        if (det_m > 1e-9) {
            double c11 = 1.0 - cm * cm;
            double c22 = 1.0 - bm * bm;
            double c33 = 1.0 - am * am;
            double c12 = bm * cm - am;
            double c13 = am * cm - bm;
            double c23 = am * bm - cm;
            double h1f = 0.5 * d1, h2f = 0.5 * d2, h3f = 0.5 * d3;
            double w1 = std::max(0.0, c11 * h1f + c12 * h2f + c13 * h3f);
            double w2 = std::max(0.0, c12 * h1f + c22 * h2f + c23 * h3f);
            double w3 = std::max(0.0, c13 * h1f + c23 * h2f + c33 * h3f);
            if (std::isfinite(w1) && std::isfinite(w2) && std::isfinite(w3) && (w1 + w2 + w3) > 1e-12) {
                Iv W1 = {w1, w1}, W2 = {w2, w2}, W3 = {w3, w3};
                Iv den_w = iv_add(iv_add(iv_sqr(W1), iv_sqr(W2)), iv_sqr(W3));
                Iv cross = iv_add(
                    iv_add(iv_mul(iv_mul(W1, W2), {a_hi, a_hi}), iv_mul(iv_mul(W1, W3), {b_hi, b_hi})),
                    iv_mul(iv_mul(W2, W3), {c_hi, c_hi})
                );
                den_w = iv_add(den_w, iv_mul({2.0, 2.0}, cross));
                if (iv_finite(den_w) && den_w.lo > 0.0) {
                    Iv num = iv_add(iv_add(iv_mul(W1, H1), iv_mul(W2, H2)), iv_mul(W3, H3));
                    Iv cs_w = iv_div_pos(iv_sqr(num), den_w);
                    if (iv_finite(cs_w) && cs_w.lo >= R_sq_hi) return true;
                }
            }
        }
    }

    // Test 3: 1-line exact simplex upper bound in outward Iv
    Iv U12 = {a_lo, a_hi}, U13 = {b_lo, b_hi}, U23 = {c_lo, c_hi};
    Iv U12s = iv_sqr(U12), U13s = iv_sqr(U13), U23s = iv_sqr(U23);
    Iv detG = iv_add(
        iv_sub(iv_sub(iv_sub({1.0, 1.0}, U12s), U13s), U23s),
        iv_mul({2.0, 2.0}, iv_mul(iv_mul(U12, U13), U23))
    );
    if (!iv_finite(detG) || detG.lo <= 0.0) return false;

    Iv C11 = iv_sub({1.0, 1.0}, U23s);
    Iv C22 = iv_sub({1.0, 1.0}, U13s);
    Iv C33 = iv_sub({1.0, 1.0}, U12s);
    Iv C12 = iv_sub(iv_mul(U13, U23), U12);
    Iv C13 = iv_sub(iv_mul(U12, U23), U13);
    Iv C23 = iv_sub(iv_mul(U12, U13), U23);

    Iv lam1 = iv_div_pos(iv_add(iv_add(iv_mul(C11, H1), iv_mul(C12, H2)), iv_mul(C13, H3)), detG);
    Iv lam2 = iv_div_pos(iv_add(iv_add(iv_mul(C12, H1), iv_mul(C22, H2)), iv_mul(C23, H3)), detG);
    Iv lam3 = iv_div_pos(iv_add(iv_add(iv_mul(C13, H1), iv_mul(C23, H2)), iv_mul(C33, H3)), detG);
    if (!iv_finite(lam1) || !iv_finite(lam2) || !iv_finite(lam3)) return false;
    if (lam1.lo <= 0.0 || lam2.lo <= 0.0 || lam3.lo <= 0.0) return false;

    Iv p0_sq = iv_add(iv_add(iv_mul(H1, lam1), iv_mul(H2, lam2)), iv_mul(H3, lam3));
    if (!iv_finite(p0_sq)) return false;
    if (p0_sq.lo >= R_sq_hi) return true;

    double rem_hi = up(R_sq_hi - p0_sq.lo);
    if (rem_hi <= 0.0) return true;

    Iv sq_det = iv_sqrt(detG);
    if (!iv_finite(sq_det) || sq_det.lo <= 0.0) return false;

    double c_dim = (dim == 5) ? 192.0 : 945.0;
    Iv denom = iv_mul(iv_mul(iv_mul({c_dim, c_dim}, lam1), iv_mul(lam2, lam3)), sq_det);
    if (!iv_finite(denom) || denom.lo <= 0.0) return false;

    Iv rem_iv = {0.0, rem_hi};
    Iv rem2 = iv_sqr(rem_iv);
    Iv rem4 = iv_sqr(rem2);
    double num_hi;
    if (dim == 5) {
        num_hi = up(pi_hi * rem4.hi);
    } else {
        Iv rem45 = iv_mul(rem4, iv_sqrt(rem_iv));
        num_hi = up(up(4.0 * pi_hi) * rem45.hi);
    }
    double ub_simp = up(num_hi / denom.lo);
    if (std::isfinite(ub_simp) && outward_sum(poly_ub, ub_simp) <= 0.0) {
        return true;
    }
    return false;
}

// Fast outward radial B&B using algebraic Tests 1-3 in C++ before falling back to Arb.
// Only used when d_lo <= 2.0 or d_lo > 2.0 fast check didn't close immediately.
bool check_pocket_fast_cpp(
    int dim,
    double poly_ub,
    double d_lo, double d_hi,
    double a_lo, double a_hi,
    double b_lo, double b_hi,
    double c_lo, double c_hi,
    double R_sq_lo, double R_sq_hi,
    double pi_hi,
    int max_rad_nodes
) {
    // Fast check 0: componentwise lower corners
    if (d_lo <= 2.0) {
        if (pi3_algebraic_closes(dim, 2.0, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_lo, R_sq_hi, pi_hi, poly_ub)) {
            return true;
        }
        if (c_hi <= 0.5) return false;
    } else {
        if (pi3_algebraic_closes(dim, d_lo, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_lo, R_sq_hi, pi_hi, poly_ub) &&
            pi3_algebraic_closes(dim, 2.0, d_lo, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_lo, R_sq_hi, pi_hi, poly_ub) &&
            pi3_algebraic_closes(dim, 2.0, 2.0, d_lo, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_lo, R_sq_hi, pi_hi, poly_ub)) {
            return true;
        }
    }

    // Bounded algebraic radial B&B
    struct RBox { double d1a, d1b, d2a, d2b, d3a, d3b; int depth; };
    std::vector<RBox> st;
    st.reserve(64);
    if (d_lo <= 2.0) {
        st.push_back({2.0, d_hi, 2.0, d_hi, 2.0, d_hi, 0});
    } else {
        st.push_back({d_lo, d_hi, 2.0, d_hi, 2.0, d_hi, 0});
        st.push_back({2.0, d_hi, d_lo, d_hi, 2.0, d_hi, 0});
        st.push_back({2.0, d_hi, 2.0, d_hi, d_lo, d_hi, 0});
    }

    int nodes = 0;
    while (!st.empty()) {
        RBox r = st.back();
        st.pop_back();
        if (++nodes > max_rad_nodes) return false;

        // amax(da, db) = (da^2 + db^2 - 4) / (2 da db), increasing in da, db on [2, 2sqrt(2))
        if (a_lo > 0.5) {
            Iv num = iv_sub(iv_add(iv_sqr({r.d1b, r.d1b}), iv_sqr({r.d2b, r.d2b})), {4.0, 4.0});
            Iv den = iv_mul({2.0, 2.0}, iv_mul({r.d1b, r.d1b}, {r.d2b, r.d2b}));
            if (iv_finite(num) && iv_finite(den) && den.lo > 0.0 && iv_div_pos(num, den).hi < a_lo) continue;
        }
        if (b_lo > 0.5) {
            Iv num = iv_sub(iv_add(iv_sqr({r.d1b, r.d1b}), iv_sqr({r.d3b, r.d3b})), {4.0, 4.0});
            Iv den = iv_mul({2.0, 2.0}, iv_mul({r.d1b, r.d1b}, {r.d3b, r.d3b}));
            if (iv_finite(num) && iv_finite(den) && den.lo > 0.0 && iv_div_pos(num, den).hi < b_lo) continue;
        }
        if (c_lo > 0.5) {
            Iv num = iv_sub(iv_add(iv_sqr({r.d2b, r.d2b}), iv_sqr({r.d3b, r.d3b})), {4.0, 4.0});
            Iv den = iv_mul({2.0, 2.0}, iv_mul({r.d2b, r.d2b}, {r.d3b, r.d3b}));
            if (iv_finite(num) && iv_finite(den) && den.lo > 0.0 && iv_div_pos(num, den).hi < c_lo) continue;
        }

        if (pi3_algebraic_closes(dim, r.d1a, r.d2a, r.d3a, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_lo, R_sq_hi, pi_hi, poly_ub)) {
            continue;
        }
        if (r.depth >= 18) return false;

        double w1 = r.d1b - r.d1a;
        double w2 = r.d2b - r.d2a;
        double w3 = r.d3b - r.d3a;
        if (w1 >= w2 && w1 >= w3) {
            double m = 0.5 * (r.d1a + r.d1b);
            if (!(r.d1a < m && m < r.d1b)) return false;
            st.push_back({r.d1a, m, r.d2a, r.d2b, r.d3a, r.d3b, r.depth + 1});
            st.push_back({m, r.d1b, r.d2a, r.d2b, r.d3a, r.d3b, r.depth + 1});
        } else if (w2 >= w3) {
            double m = 0.5 * (r.d2a + r.d2b);
            if (!(r.d2a < m && m < r.d2b)) return false;
            st.push_back({r.d1a, r.d1b, r.d2a, m, r.d3a, r.d3b, r.depth + 1});
            st.push_back({r.d1a, r.d1b, m, r.d2b, r.d3a, r.d3b, r.depth + 1});
        } else {
            double m = 0.5 * (r.d3a + r.d3b);
            if (!(r.d3a < m && m < r.d3b)) return false;
            st.push_back({r.d1a, r.d1b, r.d2a, r.d2b, r.d3a, m, r.depth + 1});
            st.push_back({r.d1a, r.d1b, r.d2a, r.d2b, m, r.d3b, r.depth + 1});
        }
    }
    return true;
}

// Fast float64 (non-certifying) Pi5_2 / Pi6_2 for pre-filtering whether arb_cb can possibly close.
// NEVER used to accept a box; ONLY used to skip futile arb_cb calls and subdivide immediately.
double g5_f64(double h, double x, double R) {
    double r2 = R * R, h2 = h * h;
    double c = std::cos(x), s = std::sin(x);
    double sec2 = 1.0 / (c * c);
    double w = r2 - h2 * sec2;
    if (w <= 0.0) {
        double sgn = (x >= 0.0) ? 1.0 : -1.0;
        return sgn * (M_PI * 0.5) * (std::pow(R, 5) - h * (15.0 * r2 * r2 - 10.0 * r2 * h2 + 3.0 * h2 * h2) * 0.125);
    }
    double sw = std::sqrt(w), t = s / c;
    return std::pow(R, 5) * std::atan2(R * s, c * sw)
         - (h * (15.0 * r2 * r2 - 10.0 * r2 * h2 + 3.0 * h2 * h2) * 0.125) * std::atan2(h * t, sw)
         - (h2 * t * sw * 0.125) * (9.0 * r2 - 3.0 * h2 - 2.0 * h2 * sec2);
}

double g6_f64(double h, double x, double R) {
    double r2 = R * R, h2 = h * h;
    double t = std::tan(x);
    double t2 = t * t;
    double r6 = r2 * r2 * r2, r4 = r2 * r2, h4 = h2 * h2, h6 = h4 * h2;
    return r6 * x - 3.0 * r4 * h2 * t + 3.0 * r2 * h4 * (t + t * t2 / 3.0)
         - h6 * (t + 2.0 * t * t2 / 3.0 + t * t2 * t2 / 5.0);
}

double pi2_f64_fast(int dim, double d1, double d2, double u, double R) {
    double h1 = 0.5 * d1, h2 = 0.5 * d2;
    if (h1 >= R || h2 >= R || u <= -1.0) return 0.0;
    if (u >= 1.0) return 1e9;
    double a1 = std::acos(h1 / R), a2 = std::acos(h2 / R), g = std::acos(u);
    if (g >= a1 + a2) return 0.0;
    double L = std::max(-a1, g - a2), U = std::min(a1, g + a2);
    if (L >= U) return 0.0;
    double sg = std::sin(g);
    double pc = std::atan2(h2 - h1 * u, h1 * sg);
    double pref = (dim == 5) ? (4.0 * M_PI / 15.0) : (M_PI * M_PI / 12.0);
    auto G = (dim == 5) ? g5_f64 : g6_f64;
    double val;
    if (pc <= L) {
        val = pref * (G(h1, U, R) - G(h1, L, R));
    } else if (pc >= U) {
        val = pref * (G(h2, U - g, R) - G(h2, L - g, R));
    } else {
        val = pref * (G(h2, pc - g, R) - G(h2, L - g, R) + G(h1, U, R) - G(h1, pc, R));
    }
    return std::max(0.0, val);
}

double pi3_f64_ub_fast(int dim, double d1, double d2, double d3,
                       double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                       double R, double R_sq, double target) {
    double h1 = 0.5 * d1, h2 = 0.5 * d2, h3 = 0.5 * d3;
    double den1 = 3.0 + 2.0 * (a_hi + b_hi + c_hi);
    if (den1 > 0.0 && (h1 + h2 + h3) * (h1 + h2 + h3) / den1 >= R_sq) return 0.0;
    double am = 0.5 * (a_lo + a_hi), bm = 0.5 * (b_lo + b_hi), cm = 0.5 * (c_lo + c_hi);
    double det_m = 1.0 - am*am - bm*bm - cm*cm + 2.0*am*bm*cm;
    if (det_m > 1e-9) {
        double c11 = 1.0 - cm*cm, c22 = 1.0 - bm*bm, c33 = 1.0 - am*am;
        double c12 = bm*cm - am, c13 = am*cm - bm, c23 = am*bm - cm;
        double w1 = std::max(0.0, c11*h1 + c12*h2 + c13*h3);
        double w2 = std::max(0.0, c12*h1 + c22*h2 + c23*h3);
        double w3 = std::max(0.0, c13*h1 + c23*h2 + c33*h3);
        if (w1 + w2 + w3 > 1e-12) {
            double dw = w1*w1 + w2*w2 + w3*w3 + 2.0*(w1*w2*a_hi + w1*w3*b_hi + w2*w3*c_hi);
            if (dw > 0.0 && (w1*h1 + w2*h2 + w3*h3)*(w1*h1 + w2*h2 + w3*h3)/dw >= R_sq) return 0.0;
        }
    }
    // Check pairwise Pi_2 fallback
    double p12 = pi2_f64_fast(dim, d1, d2, a_hi, R);
    if (p12 <= target) return p12;
    double p13 = pi2_f64_fast(dim, d1, d3, b_hi, R);
    if (p13 <= target) return p13;
    double p23 = pi2_f64_fast(dim, d2, d3, c_hi, R);
    if (p23 <= target) return p23;
    return std::min(p12, std::min(p13, p23));
}

// Fast float64 oracle predicting if arb_cb (with exact Pi_2) has ANY chance of closing.
// Uses 1.0001x slack on target so it skips futile frontier calls where Arb will also fail.
bool pocket_might_close_with_arb(
    int dim, double poly_ub, double d_lo, double d_hi,
    double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
    double R_sq, int max_rad_nodes
) {
    double R = std::sqrt(R_sq);
    double target = -poly_ub * 1.0001;
    if (d_lo <= 2.0) {
        if (pi3_f64_ub_fast(dim, 2.0, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target) <= target) return true;
        if (c_hi <= 0.5) return false;
    } else {
        if (pi3_f64_ub_fast(dim, d_lo, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target) <= target &&
            pi3_f64_ub_fast(dim, 2.0, d_lo, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target) <= target &&
            pi3_f64_ub_fast(dim, 2.0, 2.0, d_lo, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target) <= target) return true;
    }
    struct RBox { double d1a, d1b, d2a, d2b, d3a, d3b; int depth; };
    std::vector<RBox> st;
    st.reserve(64);
    if (d_lo <= 2.0) {
        st.push_back({2.0, d_hi, 2.0, d_hi, 2.0, d_hi, 0});
    } else {
        st.push_back({d_lo, d_hi, 2.0, d_hi, 2.0, d_hi, 0});
        st.push_back({2.0, d_hi, d_lo, d_hi, 2.0, d_hi, 0});
        st.push_back({2.0, d_hi, 2.0, d_hi, d_lo, d_hi, 0});
    }
    int nodes = 0;
    while (!st.empty()) {
        RBox r = st.back(); st.pop_back();
        if (++nodes > max_rad_nodes) return false;
        if (a_lo > 0.5 && (r.d1b*r.d1b + r.d2b*r.d2b - 4.0) / (2.0*r.d1b*r.d2b) < a_lo - 1e-12) continue;
        if (b_lo > 0.5 && (r.d1b*r.d1b + r.d3b*r.d3b - 4.0) / (2.0*r.d1b*r.d3b) < b_lo - 1e-12) continue;
        if (c_lo > 0.5 && (r.d2b*r.d2b + r.d3b*r.d3b - 4.0) / (2.0*r.d2b*r.d3b) < c_lo - 1e-12) continue;
        if (pi3_algebraic_closes(dim, r.d1a, r.d2a, r.d3a, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq, R_sq, M_PI, poly_ub * 1.0001)) continue;
        if (pi3_f64_ub_fast(dim, r.d1a, r.d2a, r.d3a, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target) <= target) continue;
        if (r.depth >= 18) return false;
        double w1 = r.d1b - r.d1a, w2 = r.d2b - r.d2a, w3 = r.d3b - r.d3a;
        if (w1 >= w2 && w1 >= w3) {
            double m = 0.5 * (r.d1a + r.d1b);
            st.push_back({r.d1a, m, r.d2a, r.d2b, r.d3a, r.d3b, r.depth + 1});
            st.push_back({m, r.d1b, r.d2a, r.d2b, r.d3a, r.d3b, r.depth + 1});
        } else if (w2 >= w3) {
            double m = 0.5 * (r.d2a + r.d2b);
            st.push_back({r.d1a, r.d1b, r.d2a, m, r.d3a, r.d3b, r.depth + 1});
            st.push_back({r.d1a, r.d1b, m, r.d2b, r.d3a, r.d3b, r.depth + 1});
        } else {
            double m = 0.5 * (r.d3a + r.d3b);
            st.push_back({r.d1a, r.d1b, r.d2a, r.d2b, r.d3a, m, r.depth + 1});
            st.push_back({r.d1a, r.d1b, r.d2a, r.d2b, m, r.d3b, r.depth + 1});
        }
    }
    return true;
}

struct Node {
    Iv a0, a1, b0, b1, c0, c1; // exact endpoint enclosures: true box [x_L, x_R] has x_L in a0, x_R in a1
    double err;
    double gerr;
    int depth;
    double G[27];
    std::vector<double> B;
};

} // namespace

extern "C" {

typedef int (*ArbPocketCallback)(
    double poly_ub,
    double a_lo, double a_hi,
    double b_lo, double b_hi,
    double c_lo, double c_hi,
    int max_rad_nodes
);

struct VerifyTResult {
    int passed;               // 1 = PASS, 0 = FAIL
    int fail_code;            // 0 = ok, 1 = env, 2 = psd_vertex, 3 = max_depth, 4 = bad_input
    int64_t boxes;
    int64_t active_checks;
    int64_t arb_fallbacks;
    int64_t clipped_count;
    double max_zero_region_ub;
    double fail_a0, fail_a1, fail_b0, fail_b1, fail_c0, fail_c1, fail_val;
};

int check_ieee_env() {
    if (!std::numeric_limits<double>::is_iec559) return 0;
    if (std::fegetround() != FE_TONEAREST) return 0;
    volatile double one = 1.0;
    volatile double half_eps = 1.1102230246251565404236316680908203125e-16; // 2^-53
    volatile double full_eps = EPS52;
    if ((one + half_eps) != 1.0) return 0;
    if (!((one + full_eps) > 1.0)) return 0;
    if (!(MIN_SUBNORMAL > 0.0 && std::nextafter(0.0, 1.0) == MIN_SUBNORMAL)) return 0;
    volatile double tiny = 2.2250738585072014e-308;  // audit 2026-11-26: runtime gradual underflow (no FTZ)
    if (!(tiny * 0.5 > 0.0)) return 0;
    return 1;
}

void verify_condition_T_shell_cpp(
    int dim,
    int deg,
    const double* B_root,
    double err_root,
    const double* G_root,
    double gerr_root,
    double umax_box_f,
    double d_lo_f,
    double d_hi_f,
    double R_sq_lo,
    double R_sq_hi,
    double pi_hi,
    double pair_u_thresh,
    double cs_sum_thresh,
    int max_depth,
    ArbPocketCallback arb_cb,
    VerifyTResult* out
) {
    std::memset(out, 0, sizeof(VerifyTResult));
    out->max_zero_region_ub = -INF;

    if (!check_ieee_env()) {
        out->fail_code = 1;
        return;
    }
    if ((dim != 5 && dim != 6) || deg < 0 || deg > 28 || !std::isfinite(err_root) || err_root < 0.0 ||
        !std::isfinite(gerr_root) || gerr_root < 0.0 || !std::isfinite(umax_box_f) || umax_box_f <= -1.0) {
        out->fail_code = 4;
        return;
    }

    const int n1 = deg + 1;
    const int ntot = n1 * n1 * n1;
    for (int i = 0; i < ntot; ++i) {
        if (!std::isfinite(B_root[i])) { out->fail_code = 4; return; }
    }
    for (int i = 0; i < 27; ++i) {
        if (!std::isfinite(G_root[i])) { out->fail_code = 4; return; }
    }

    std::vector<Node> stack;
    stack.reserve(128);
    {
        Node root;
        root.a0 = {-1.0, -1.0}; root.a1 = {umax_box_f, umax_box_f};
        root.b0 = {-1.0, -1.0}; root.b1 = {umax_box_f, umax_box_f};
        root.c0 = {-1.0, -1.0}; root.c1 = {umax_box_f, umax_box_f};
        root.err = err_root;
        root.gerr = gerr_root;
        root.depth = 0;
        std::memcpy(root.G, G_root, 27 * sizeof(double));
        root.B.assign(B_root, B_root + ntot);
        stack.push_back(std::move(root));
    }

    std::vector<double> BL(ntot), BR(ntot);
    double GL[27], GR[27];

    while (!stack.empty()) {
        Node nd = std::move(stack.back());
        stack.pop_back();
        out->boxes++;

        // Exact outward box enclosures: true [x_L, x_R] subset [x0.lo, x1.hi]
        double a_lo = nd.a0.lo, a_hi = nd.a1.hi;
        double b_lo = nd.b0.lo, b_hi = nd.b1.hi;
        double c_lo = nd.c0.lo, c_hi = nd.c1.hi;

        // Symmetry prune: only need a <= b <= c
        if (a_lo > b_hi || b_lo > c_hi) continue;

        // Gram PSD prune: max det(G) < 0 => empty!
        if (tensor_ub(nd.G, 27, nd.gerr) < 0.0) continue;

        double poly_ub = tensor_ub(nd.B.data(), ntot, nd.err);

        // Ultra-fast exit BEFORE PSD clip: if poly_ub <= 0 AND Pi_3 == 0 on this box!
        double sum_hi = outward_sum(outward_sum(a_hi, b_hi), c_hi);
        bool zero_pi3 = (a_hi <= pair_u_thresh) || (sum_hi <= cs_sum_thresh);
        if (poly_ub <= 0.0 && zero_pi3) {
            if (poly_ub > out->max_zero_region_ub) out->max_zero_region_ub = poly_ub;
            continue;
        }

        // Exact outward 2-sided PSD c-clipping (pure outward binary64 Iv, zero Arb!)
        Iv A_iv = {std::max(-1.0, a_lo), std::min(1.0, a_hi)};
        Iv B_iv = {std::max(-1.0, b_lo), std::min(1.0, b_hi)};
        Iv ab_iv = iv_mul(A_iv, B_iv);
        Iv one_m_a2 = iv_sub({1.0, 1.0}, iv_sqr(A_iv));
        Iv one_m_b2 = iv_sub({1.0, 1.0}, iv_sqr(B_iv));
        double prod_hi = up(std::max(0.0, one_m_a2.hi) * std::max(0.0, one_m_b2.hi));
        double rad_hi = (prod_hi <= 0.0) ? 0.0 : up(std::sqrt(prod_hi));
        double c_psd_lo = dn(ab_iv.lo - rad_hi);
        double c_psd_hi = up(ab_iv.hi + rad_hi);

        double c_req_lo = std::max(c_lo, std::max(b_lo, c_psd_lo));
        double c_req_hi = std::min(c_hi, c_psd_hi);
        if (c_req_lo > c_req_hi) continue;

        // Only clip when we actually trim > 5% of c-width and width is safely positive
        bool clipped = false;
        double cw_lo = dn(nd.c1.lo - nd.c0.hi);
        double cw_hi = up(nd.c1.hi - nd.c0.lo);
        if (cw_lo > 1e-12 && c_req_hi < nd.c1.lo - 0.05 * cw_hi) {
            // Need (1-t)*c_L + t*c_R >= c_req_hi for all c_L in c0, c_R in c1
            // => t >= (c_req_hi - c_L) / (c_R - c_L); upper bound when num max, den min:
            double t_r = up(up(c_req_hi - nd.c0.lo) / cw_lo);
            if (std::isfinite(t_r) && t_r > 0.0 && t_r < 0.999999) {
                Iv omt = {dn(1.0 - t_r), up(1.0 - t_r)};
                Iv c1_new = iv_add(iv_mul(omt, nd.c0), iv_mul({t_r, t_r}, nd.c1));
                if (iv_finite(c1_new) && c1_new.lo >= c_req_hi && c1_new.hi <= nd.c1.hi) {
                    clip_right_axis2(nd.B.data(), deg, nd.err, t_r);
                    clip_right_axis2(nd.G, 2, nd.gerr, t_r);
                    nd.c1 = c1_new;
                    c_hi = nd.c1.hi;
                    cw_lo = dn(nd.c1.lo - nd.c0.hi);
                    cw_hi = up(nd.c1.hi - nd.c0.lo);
                    clipped = true;
                    out->clipped_count++;
                }
            }
        }
        if (cw_lo > 1e-12 && c_req_lo > nd.c0.hi + 0.05 * cw_hi) {
            // Left clip by len: c_L_new = len*c_L + (1-len)*c_R <= c_req_lo
            // => len >= (c_R - c_req_lo) / (c_R - c_L); upper bound:
            double len_l = up(up(nd.c1.hi - c_req_lo) / cw_lo);
            if (std::isfinite(len_l) && len_l > 0.0 && len_l < 0.999999) {
                Iv oml = {dn(1.0 - len_l), up(1.0 - len_l)};
                Iv c0_new = iv_add(iv_mul({len_l, len_l}, nd.c0), iv_mul(oml, nd.c1));
                if (iv_finite(c0_new) && c0_new.hi <= c_req_lo && c0_new.lo >= nd.c0.lo) {
                    clip_left_axis2(nd.B.data(), deg, nd.err, len_l);
                    clip_left_axis2(nd.G, 2, nd.gerr, len_l);
                    nd.c0 = c0_new;
                    c_lo = nd.c0.lo;
                    clipped = true;
                    out->clipped_count++;
                }
            }
        }

        if (clipped) {
            if (b_lo > c_hi) continue;
            if (tensor_ub(nd.G, 27, nd.gerr) < 0.0) continue;
            poly_ub = tensor_ub(nd.B.data(), ntot, nd.err);
            sum_hi = outward_sum(outward_sum(a_hi, b_hi), c_hi);
            zero_pi3 = (a_hi <= pair_u_thresh) || (sum_hi <= cs_sum_thresh);
            if (poly_ub <= 0.0 && zero_pi3) {
                if (poly_ub > out->max_zero_region_ub) out->max_zero_region_ub = poly_ub;
                continue;
            }
        }

        // Active pocket! Check poly_ub + Pi^(3) <= 0
        if (poly_ub < 0.0 && !zero_pi3) {
            out->active_checks++;
            double max_w = std::max(a_hi - a_lo, std::max(b_hi - b_lo, c_hi - c_lo));
            int max_rad = (max_w <= 0.06) ? 250 : 25;
            if (check_pocket_fast_cpp(dim, poly_ub, d_lo_f, d_hi_f, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_lo, R_sq_hi, pi_hi, max_rad)) {
                continue;
            }
            if (arb_cb != nullptr && pocket_might_close_with_arb(
                    dim, poly_ub, d_lo_f, d_hi_f, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R_sq_hi, max_rad)) {
                out->arb_fallbacks++;
                if (arb_cb(poly_ub, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, max_rad) != 0) {
                    continue;
                }
            }
        }

        // Fast-fail if any of the 8 box vertices is strictly PSD and B(v) - err > 1e-12
        if (poly_ub > 0.0) {
            const int s0 = n1 * n1;
            const int idx_a[2] = {0, deg};
            const double val_a_lo[2] = {nd.a0.lo, nd.a1.lo};
            const double val_a_hi[2] = {nd.a0.hi, nd.a1.hi};
            const double val_b_lo[2] = {nd.b0.lo, nd.b1.lo};
            const double val_b_hi[2] = {nd.b0.hi, nd.b1.hi};
            const double val_c_lo[2] = {nd.c0.lo, nd.c1.lo};
            const double val_c_hi[2] = {nd.c0.hi, nd.c1.hi};
            for (int ia = 0; ia < 2; ++ia) {
                for (int ib = 0; ib < 2; ++ib) {
                    for (int ic = 0; ic < 2; ++ic) {
                        double bval = nd.B[idx_a[ia] * s0 + idx_a[ib] * n1 + idx_a[ic]];
                        if (dn(bval - nd.err) > 1e-12) {
                            double av = 0.5 * (val_a_lo[ia] + val_a_hi[ia]);
                            double bv = 0.5 * (val_b_lo[ib] + val_b_hi[ib]);
                            double cv = 0.5 * (val_c_lo[ic] + val_c_hi[ic]);
                            if (av <= bv && bv <= cv) {
                                double det_v = 1.0 - av*av - bv*bv - cv*cv + 2.0*av*bv*cv;
                                if (det_v > 1e-10) {
                                    out->fail_code = 2;
                                    out->fail_a0 = av; out->fail_b0 = bv; out->fail_c0 = cv;
                                    out->fail_val = bval;
                                    return;
                                }
                            }
                        }
                    }
                }
            }
        }

        if (nd.depth >= max_depth) {
            out->fail_code = 3;
            out->fail_a0 = a_lo; out->fail_a1 = a_hi;
            out->fail_b0 = b_lo; out->fail_b1 = b_hi;
            out->fail_c0 = c_lo; out->fail_c1 = c_hi;
            out->fail_val = poly_ub;
            return;
        }

        // Subdivide along widest axis
        double wa = a_hi - a_lo;
        double wb = b_hi - b_lo;
        double wc = c_hi - c_lo;
        int axis = (wa >= wb && wa >= wc) ? 0 : ((wb >= wc) ? 1 : 2);

        double en, gn;
        split_bernstein_3d(nd.B.data(), deg, nd.err, axis, BL.data(), BR.data(), en);
        split_bernstein_3d(nd.G, 2, nd.gerr, axis, GL, GR, gn);

        Node left, right;
        left.a0 = right.a0 = nd.a0; left.a1 = right.a1 = nd.a1;
        left.b0 = right.b0 = nd.b0; left.b1 = right.b1 = nd.b1;
        left.c0 = right.c0 = nd.c0; left.c1 = right.c1 = nd.c1;

        if (axis == 0) {
            Iv mid = {dn(0.5 * (nd.a0.lo + nd.a1.lo)), up(0.5 * (nd.a0.hi + nd.a1.hi))};
            left.a1 = mid; right.a0 = mid;
        } else if (axis == 1) {
            Iv mid = {dn(0.5 * (nd.b0.lo + nd.b1.lo)), up(0.5 * (nd.b0.hi + nd.b1.hi))};
            left.b1 = mid; right.b0 = mid;
        } else {
            Iv mid = {dn(0.5 * (nd.c0.lo + nd.c1.lo)), up(0.5 * (nd.c0.hi + nd.c1.hi))};
            left.c1 = mid; right.c0 = mid;
        }

        left.err = right.err = en;
        left.gerr = right.gerr = gn;
        left.depth = right.depth = nd.depth + 1;
        std::memcpy(left.G, GL, 27 * sizeof(double));
        std::memcpy(right.G, GR, 27 * sizeof(double));
        left.B = BL;
        right.B = BR;

        // Push smaller poly_ub first so larger poly_ub is popped first (fail-fast DFS!)
        double uL = tensor_ub(left.B.data(), ntot, en);
        double uR = tensor_ub(right.B.data(), ntot, en);
        if (uL >= uR) {
            stack.push_back(std::move(right));
            stack.push_back(std::move(left));
        } else {
            stack.push_back(std::move(left));
            stack.push_back(std::move(right));
        }
    }

    out->passed = 1;
    out->fail_code = 0;
}

} // extern "C"
