// C++ port of verify/D7/check_d7_global_passage.py: exact check of the boundary term in the
// global passage for R^7. Usage: check_d7_global_passage [R_SQ]   (R_SQ a Fraction literal, default 167/100)
// Prints the PASS or FAIL line and exits 0 only if every check passes. The Python file has no
// assert and no -O guard, so there is no NDEBUG variant.
#include <iostream>
#include <string>
#include <vector>

#include "../common/cli.hpp"
#include "../common/rational.hpp"

using py::Q;

static long long comb(int n, int k) {
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() {
        Q R_sq = argc > 1 ? Q::parse(argv[1]) : Q(167L, 100L);
        bool ok = true;
        // identity: L * ((L+2)^7 - L^7) = sum_{k=1}^{7} C(7,k) 2^k L^(8-k), as coefficient lists in powers of L
        std::vector<Q> lhs(9, Q(0L)), rhs(9, Q(0L));
        for (int k = 0; k < 8; k++) lhs[1 + 7 - k] += Q((long)(comb(7, k) * (1LL << k)));
        lhs[8] -= Q(1L);
        for (int k = 1; k < 8; k++) rhs[8 - k] += Q((long)(comb(7, k) * (1LL << k)));
        bool same = true;
        for (int i = 0; i < 9; i++) same = same && lhs[i] == rhs[i];
        ok = ok && same;
        bool positive = true;
        long long total = 0;
        for (int k = 1; k < 8; k++) {
            positive = positive && comb(7, k) * (1LL << k) > 0;
            total += comb(7, k) * (1LL << k);
        }
        ok = ok && positive;
        ok = ok && total == 2186 && 2186 == 2187 - 1;  // sum == 2186 == 3**7 - 1
        std::vector<Q> Ls{Q(1L), Q(3L, 2L), Q(2L), Q(10L), Q(1000L), Q(1000000000L)};
        for (const Q& L : Ls) {
            Q val = ((L + Q(2L)) / L).pow(7) - Q(1L);
            ok = ok && val <= Q(2186L) / L;
        }
        ok = ok && (((Q(1L) + Q(2L)) / Q(1L)).pow(7) - Q(1L)) == Q(2186L);
        ok = ok && Q(1L) < R_sq && R_sq < Q(4L);
        std::cout << "global passage R^7: ((L+2)/L)^7 - 1 <= 2186/L for L >= 1; R^2 = " << R_sq.str() << ": " << (ok ? "PASS" : "FAIL") << std::endl;
        return ok ? 0 : 1;
    });
}
