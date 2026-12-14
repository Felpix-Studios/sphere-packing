// Level 4 engines: thin-layer bound (c4_thin.lower) and edge derivatives (c4_cell.grad), one box per call.
#pragma once
#include "tm.hpp"

namespace l4 {

// Edge order of T (TEDGES): 01, 02, 03, 12, 13, 23. Boxes are Dlo[6], Dhi[6] of squared edge lengths in [4, 8].

struct ThinOut {
    double Glo;      // where ok: G >= Glo at every point of the box in D4
    bool ok;
    double Plo, Phi; // enclosure of P = det Gram(H) on the box (valid for every box)
    double PTlo, PThi;
};
// faithful = true: every intermediate of c4_thin.lower, including the discarded exact-branch work on faces
// that use the thin bound (same ok flags as Python). faithful = false skips that work (see thin.cpp).
ThinOut thin_lower(const double* Dlo, const double* Dhi, int p, bool faithful = false);

struct GradEdge {
    double Fu_lo, Fu_hi;    // dg/dD_e on the box (valid where !bad_reg)
    double Phi_lo, Phi_hi;  // sqrt(P) dg/dD_e at points of the box with P > 0 (valid where !bad_flat)
    bool bad_reg, bad_flat;
};

// One pass over a box: the eps^0 parts (Gram G, minors, adjugate Q, P, Qt, m, den, h, psi) are computed once in
// the constructor; edge(e) adds the eps^1 parts for the derivative in D_e (forward mode through the same
// formulas as c4_cell._one) and returns the enclosures. The frame is a relabelling of the vertices of T:
// frame vertex a is original vertex perm[a]; edge(e) takes e in frame edge numbering.
class Grad {
public:
    Grad(const double* Dlo, const double* Dhi, int p, const int perm[4] = nullptr);
    GradEdge edge(int e);        // reference formula order (c4_cell._one) in this frame
    GradEdge edge_fast(int e);   // identity frame only: exact shortcuts for dG and dP (see grad.cpp)
    double P_lo, P_hi;
private:
    struct Impl;
    Impl* im;
public:
    ~Grad();
    Grad(const Grad&) = delete;
    Grad& operator=(const Grad&) = delete;
};

// c4_cell.grad semantics, all six edges, single pass (frame = identity), with the exact shortcuts of edge_fast (the cover's default).
void grad_all(const double* Dlo, const double* Dhi, int p, GradEdge out[6]);
// Single pass with the reference formula order in the identity frame (edge()); for comparisons.
void grad_all_frame0(const double* Dlo, const double* Dhi, int p, GradEdge out[6]);
// c4_cell.grad semantics computed exactly as the Python does: edge e evaluated in the frame of PERMS[e]
// (base vertex perm[0]). For testing against the reference bit for bit.
void grad_all_faithful(const double* Dlo, const double* Dhi, int p, GradEdge out[6]);

// psi = 2 atan sqrt(D/(8 - D)) bounds (c4_cell.psi_bounds)
void psi_bounds(double lo, double hi, double& plo, double& phi);

// Float estimate of g = gamma_4/2 at a point (not rigorous; only decides whether an Arb call is worth making).
// Returns false where the Python float_g returns None (P <= 0 or r^2 >= 2).
bool float_g(const double* D, int p, double& g, bool coarse = false);
// The skip decision of bb4_cover (float_g(c) is not None and float_g(c) - slack <= 0), made with the coarse rule
// when it is further than FLOATG_COARSE_TOL from the threshold and with the fine rule otherwise. Heuristic only.
inline constexpr double FLOATG_COARSE_TOL = 1e-6;
bool float_g_skip(const double* c, int p, double slack);

}  // namespace l4
