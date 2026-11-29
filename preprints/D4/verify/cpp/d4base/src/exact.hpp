// Mirrors verify/truncated_cell/exact.py: exact rational certificate polynomials and rigorous
// Arb constants for S and Pi. All polynomial work is exact; Arb balls use the process-wide
// precision (the Python module sets ctx.prec = 200 on import; so does every main here).
#pragma once
#include <array>
#include <map>
#include <vector>

#include "arbx.hpp"
#include "rational.hpp"

namespace d4::exact {

using py::Arb;
using py::Q;
using Poly = std::vector<Q>;
using Mono3 = std::array<int, 3>;
using Dict3 = std::map<Mono3, Q>;
using Matrix = std::vector<std::vector<Q>>;

std::vector<std::vector<long>> cheb_mono(int n);
Poly legendre_mono(int k);
Poly gegen_mono(int k);
Dict3 pmul3(const Dict3& A, const Dict3& B);
const Dict3& Q_dict(int k);
Matrix gram(const Matrix& L);

// dense (deg+1)^3 coefficient array of R_{s1 s2 s3}, index [i][j][k]
struct Tensor3 {
    int n = 0;
    std::vector<Q> a;
    Tensor3() = default;
    explicit Tensor3(int n_) : n(n_), a((size_t)n_ * n_ * n_) {}
    Q& at(int i, int j, int k) { return a[((size_t)i * n + j) * n + k]; }
    const Q& at(int i, int j, int k) const { return a[((size_t)i * n + j) * n + k]; }
};

class ExactCert {
public:
    std::vector<Q> lo, hi;
    std::vector<int> cls;
    int deg = 0;
    int T = 0, C = 0;
    std::vector<std::vector<Matrix>> F;                       // F[c][k]
    std::vector<std::array<int, 2>> pairs;
    std::vector<std::array<int, 3>> triples;

    // L[c][k]: rational factor matrices (rows of Q)
    ExactCert(std::vector<Q> lo_, std::vector<Q> hi_, std::vector<int> cls_, int deg_,
              const std::vector<std::vector<Matrix>>& L);

    Q amax(int s, int t) const;
    const Dict3& r_poly(int c, int a, int b);
    Tensor3 R_tensor(const std::array<int, 3>& key);
    Poly g_poly(int e, int x) const;
    Poly H_poly(const std::array<int, 2>& key) const;
    Q cc(int c) const;

private:
    std::map<std::array<int, 3>, Dict3> r_cache_;
};

// ---- rigorous geometry (Arb)
Arb arb_fr(const Q& q);                 // arb(fmpq(numerator, denominator))
Arb S_arb(const Q& d);
Arb Pi_arb(const Q& h1, const Q& h2, const Q& u);   // throws py::ValueError when a case cannot be decided
Q lower(const Arb& x);                  // rational lower bound, 80-bit dyadic
Q upper(const Arb& x);

// ---- univariate Bernstein (exact)
std::vector<Q> bern_coeffs_1d(const Poly& p, const Q& a, const Q& b);

// Arb helpers shared with the order-statistic module.
Arb arb_tan(const Arb& x);
Arb arb_max(const Arb& a, const Arb& b);
Arb arb_min(const Arb& a, const Arb& b);
Q exact_value(const Arb& x);            // _exact: exact value of an exact finite ball, else ValueError

}  // namespace d4::exact
