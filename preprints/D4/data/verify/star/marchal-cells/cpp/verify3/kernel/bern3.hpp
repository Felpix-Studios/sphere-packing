// bern3.hpp: 3D Bernstein branch and bound kernel for the count3 verifier (port of the box loops of
// count3/verify_count3.py and the machinery of count3/bernstein_arb.py).
//
// Owner: porter A. Signatures are fixed; additions are announced in ../NOTES-A.md.
//
// What run() proves. For a problem (T, G, root box), every box the run closes satisfies one of
//   pruned   : the box is outside the domain (triple order u >= v >= w, pair symmetry d1 <= d2, pair cap), or every
//              Bernstein coefficient of G is < 0 on the box (so G < 0 on the box),
//   certified: every Bernstein coefficient of T is <= 0, or for some lambda >= 0 every coefficient of T + lambda G
//              (G elevated to the degree of T) is <= 0 (S-procedure; then T <= 0 wherever G >= 0 on the box).
// A strict run is ok only if every box is closed within max_depth. Collect mode never certifies anything.
#pragma once

#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpq.h>
#include <flint/arf.h>
#include <flint/arb.h>

#include <string>
#include <vector>

namespace bern3 {

constexpr slong PREC = 224;   // the precision of every arb operation (Python: ctx.prec = 224)

// Flat contiguous arb tensor, index (i * n[1] + j) * n[2] + k. Owns its memory.
struct ArbTensor {
    int n[3] = {0, 0, 0};
    arb_ptr a = nullptr;
    ArbTensor() = default;
    ArbTensor(int n0, int n1, int n2);   // all entries exact 0
    ArbTensor(const ArbTensor& o);
    ArbTensor& operator=(const ArbTensor& o);
    ArbTensor(ArbTensor&& o) noexcept;
    ArbTensor& operator=(ArbTensor&& o) noexcept;
    ~ArbTensor();
    size_t size() const { return (size_t)n[0] * n[1] * n[2]; }
    bool empty() const { return a == nullptr; }
    arb_ptr at(int i, int j, int k) { return a + ((size_t)i * n[1] + j) * n[2] + k; }
    arb_srcptr at(int i, int j, int k) const { return a + ((size_t)i * n[1] + j) * n[2] + k; }
};

// A real number: an exact rational (Python fmpq), or a 224-bit ball (Python arb). x() is always valid.
class Real {
public:
    Real();                                   // exact 0
    static Real rational(const fmpq_t q);
    static Real rational(slong p, ulong q);
    static Real ball(const arb_t x);
    Real(const Real& o);
    Real& operator=(const Real& o);
    ~Real();
    bool exact() const { return exact_; }
    const fmpq* q() const { return q_; }      // valid iff exact()
    arb_srcptr x() const { return x_; }       // arb_set_fmpq(q, PREC) if exact
    std::string str() const;                  // "p/q" if exact, else arb_get_str
    static Real midpoint(const Real& a, const Real& b);   // (a + b) / 2 as Python computes it
private:
    bool exact_;
    fmpq_t q_;
    arb_t x_;
};

enum class Kind { Triple, Pair };
enum class Mode { Strict, Collect };

struct Problem {
    Kind kind = Kind::Triple;
    bool pair_sym = false;      // Pair only: sector i == j; prune boxes with d1_lo > d2_hi
    ArbTensor Tmono;            // monomial coefficients of T, powers of (x0, x1, x2); shape = degrees + 1
    ArbTensor Gmono;            // monomial coefficients of G at its TRUE degree; each n <= Tmono n
    ArbTensor Tbern;            // optional: Bernstein of T on the root box (checked against Tmono; empty: computed)
    ArbTensor Gbern;            // optional: Bernstein of G at true degree on the root box
    Real lo[3], hi[3];          // root box. Triple: all exact. Pair: axis 2 (u) exact; d axes rational or ball
    int max_depth = 33;
    Mode mode = Mode::Strict;
    // Testing switches (defaults are the production setting).
    bool use_double = true;     // false: every box goes to the 224-bit tier (Python's algorithm verbatim)
    bool use_filter = true;     // false: run the 224-bit tier on every box the double tier does not close
    // Strict switch (verify3-proof, 2026-12-03). false: a double-tier accept never closes a box; the box goes to the
    // 224-bit tier and only Python's 224-bit tests may close it. The environment variable BERN3_DOUBLE_DECIDES=0 has
    // the same effect for every run() call. See ../PROOF-double-tier.md.
    bool double_decides = true;
};

struct OpenBox {
    double mid[3];              // Python's float box midpoints
    double max_upper;           // rigorous upper bound of the max Bernstein coefficient of T on the box
    int depth;
    std::string box;            // printable endpoints
};

struct Result {
    bool ok = false;            // strict: every box closed. collect: the run finished (open boxes allowed)
    std::string error;          // non-empty iff !ok: strict failure text or internal error
    long certified = 0, pruned = 0;
    int deepest = 0;
    std::vector<OpenBox> open;  // collect mode, in Python's DFS order
    // diagnostics
    long nodes = 0, closed_double = 0, arb_calls = 0, closed_arb = 0;
    long overruled = 0;         // double_decides == false: boxes the double tier accepted and the 224-bit tier did not
};

// Run the whole branch and bound. Reentrant; threads > 1 splits the tree into subtrees (frontier) whose results
// are merged in DFS order, so the output does not depend on the thread count.
Result run(const Problem& P, int threads = 1);

// Legality polynomials at their true degree.
ArbTensor triple_gram_G();   // 3x3x3: 1 + 2uvw - u^2 - v^2 - w^2
ArbTensor pair_legal_G();    // 3x3x2: -4 + d1^2 + d2^2 - 2 d1 d2 u

// Building blocks, exposed for tests (all 224-bit, rigorous enclosures).
ArbTensor mono_to_bern_arb(const ArbTensor& C, const Real lo[3], const Real hi[3]);
ArbTensor mono_to_bern_arb_x(const ArbTensor& C, arb_srcptr lo[3], arb_srcptr hi[3]);
void bisect_arb(const ArbTensor& T, int axis, ArbTensor& L, ArbTensor& R);
ArbTensor clip_right_arb(const ArbTensor& T, int axis, const fmpq_t t);
ArbTensor elevate_arb(const ArbTensor& T, const int to[3]);
bool s_procedure_arb(const ArbTensor& T, const ArbTensor& Gel);   // Python s_procedure, G already elevated

// Double tier, exposed for tests. c holds doubles; every true coefficient lies in [c - E, c + E].
struct DTensor {
    int n[3] = {0, 0, 0};
    std::vector<double> c;
    double E = 0.0;
    size_t size() const { return c.size(); }
};
bool to_double(const ArbTensor& T, DTensor& D);      // false if not finite
void bisect_d(const DTensor& T, int axis, DTensor& L, DTensor& R);
DTensor clip_right_d(const DTensor& T, int axis, const fmpq_t t);
DTensor elevate_d(const DTensor& T, const int to[3]);
bool all_le0_d(const DTensor& T);                    // rigorous: every true coefficient <= 0
bool all_lt0_d(const DTensor& T);                    // rigorous: every true coefficient < 0
bool s_procedure_d(const DTensor& T, const DTensor& Gel);   // rigorous; lambda chosen by Python's rule

#ifdef BERN3_TRACE
// Audit builds only (never defined in production). A hook called with the double-tier data at every node (Node, after
// G is elevated) and at every double-tier accept (the other kinds; r is the lambda numerator of an SProc accept,
// lambda = r / 2^30). audit/trace_run.cpp uses it to recheck every claim against 224-bit enclosures.
enum class TraceKind { Node, GPruneTrue, GPruneElev, TLe0, SProc };
using TraceFn = void (*)(TraceKind, const Problem&, const Real lo[3], const Real hi[3], const DTensor& T,
                         const DTensor& G, const DTensor& Gel, double r);
extern TraceFn g_trace;
#endif

}  // namespace bern3
