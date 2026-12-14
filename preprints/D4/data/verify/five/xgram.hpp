// Exact emptiness test for a box of the ten squared edges (leaf kind 6). No floating point.
//
// E(D) is the symmetric 5x5 matrix with 4 on the diagonal and 4 - D_ij off it (edge order of c5.cpp: (0,1) (0,2)
// (0,3) (0,4) (1,2) (1,3) (1,4) (2,3) (2,4) (3,4)). PROOF-pslab.md, Lemma G: if D is in D5 then E(D) is positive
// definite, and for 4 <= lo <= D positive definiteness of E(D) implies that of E(lo). So if E(lo) is not positive
// definite, no point D >= lo of [4, 8]^10 is in D5.
//
// gram_empty returns true exactly when some leading principal minor of E(lo) is <= 0 (Sylvester: E(lo) is then not
// positive definite). Arithmetic: entries scaled by 2^SH are integers of absolute value <= 2^22; a minor of order m is
// below m! 2^(22m), so every intermediate value is below 5 * 2^22 * 24 * 2^88 < 2^118 and fits __int128.
#pragma once
#include <cstdint>

namespace xgram {
typedef __int128 i128;

// Determinant of rows row..n-1 and the columns of 0..n-1 not in `used`, by expansion along the first row.
inline i128 minor_det(const int64_t a[5][5], int row, int n, unsigned used) {
    if (row == n) return 1;
    i128 s = 0;
    int sign = 1;
    for (int c = 0; c < n; c++) {
        if (used >> c & 1) continue;
        if (a[row][c] != 0) s += sign * ((i128)a[row][c] * minor_det(a, row + 1, n, used | 1u << c));
        sign = -sign;
    }
    return s;
}

// lo: lower corner in units of 2^-sh, sh <= 20. False if lo is outside [4, 8]^10.
inline bool gram_empty(const int32_t lo[10], int sh) {
    static const int EDGE[5][5] = {{-1, 0, 1, 2, 3}, {0, -1, 4, 5, 6}, {1, 4, -1, 7, 8}, {2, 5, 7, -1, 9}, {3, 6, 8, 9, -1}};
    if (sh < 0 || sh > 20) return false;
    const int64_t four = (int64_t)4 << sh;
    for (int k = 0; k < 10; k++)
        if (lo[k] < four || lo[k] > 2 * four) return false;
    int64_t a[5][5];
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) a[i][j] = i == j ? four : four - (int64_t)lo[EDGE[i][j]];
    for (int n = 1; n <= 5; n++)
        if (minor_det(a, 0, n, 0) <= 0) return true;
    return false;
}
}  // namespace xgram
