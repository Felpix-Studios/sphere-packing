// Exact construction of the polynomials P_{k1,k2}(S) of the paper (eq. PSpoly), n = 4 only.
// Output: polynomial in the top 2x2 block of S, variables ordered (S11, S21, S12, S22) as in Julia.
#pragma once
#include "common.hpp"
#include <flint/fmpq_mpoly.h>
#include <map>
#include <string>

namespace b24 {

// 4-variable context shared by all P(S) polynomials.
struct PSContext {
    fmpq_mpoly_ctx_t ctx;
    PSContext() { fmpq_mpoly_ctx_init(ctx, 4, ORD_LEX); }
    ~PSContext() { fmpq_mpoly_ctx_clear(ctx); }
    PSContext(const PSContext&) = delete;
    PSContext& operator=(const PSContext&) = delete;
};

struct PSPoly {  // owning fmpq_mpoly in PSContext
    fmpq_mpoly_t p;
    const PSContext* C;
    explicit PSPoly(const PSContext& c) : C(&c) { fmpq_mpoly_init(p, c.ctx); }
    ~PSPoly() { fmpq_mpoly_clear(p, C->ctx); }
    PSPoly(const PSPoly&) = delete;
    PSPoly& operator=(const PSPoly&) = delete;
};

struct PSStats {
    long max_terms_9var = 0;  // largest intermediate polynomial (terms, real+imag)
    long max_terms_7var = 0;
    double seconds = 0;
};

// Compute P_{k1,k2}(S) for all k1, k2 in weven(lambda) (both orders). Self-checks, each a thrown Error:
//  - the imaginary part of the averaged integrand is identically zero;
//  - the O(2) reduction leaves no term in the lower entries of S (Julia throws those terms away; we
//    require that they cancel exactly, which holds iff the integrand is O(2)-invariant);
//  - P_{k1,k2}(S) == P_{k2,k1}(S^T) exactly (symmetry of the zonal matrices), when check_symmetry.
// out[{k1,k2}] receives the polynomial. n must be 4.
void compute_PS(const Lambda& L, const PSContext& C, std::map<std::pair<int, int>, PSPoly*>& out,
                bool check_symmetry, PSStats* stats = nullptr);

// Julia cache format: one line per term "e11 e21 e12 e22 coeff" with coeff "p//q" or "p".
void write_PS(const std::string& path, const PSPoly& P);
void read_PS(const std::string& path, PSPoly& P);
std::string ps_filename(const Lambda& L, int k1, int k2);  // "P_<l1>_<l2>_<k1>_<k2>.txt"

}  // namespace b24
