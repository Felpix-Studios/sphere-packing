// Shared helpers for the b24 zonal tools: fail-closed errors, rational parsing,
// and the index sets of the published Julia code (lambdas, weven, admissible tuples).
#pragma once
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpq.h>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace b24 {

// Every problem is an exception; tools catch it at top level, print it and exit nonzero.
struct Error : std::runtime_error {
    using std::runtime_error::runtime_error;
};
[[noreturn]] inline void fail(const std::string& msg) { throw Error(msg); }

// Parse a rational token: optional '-', digits, optionally followed by "//" or "/" and digits.
// No spaces, no '+', no exponent. Zero denominator is an error. Result is canonical.
inline bool parse_fmpq(const std::string& tok, fmpq_t out) {
    size_t n = tok.size();
    if (n == 0) return false;
    size_t i = 0;
    bool neg = false;
    if (tok[0] == '-') { neg = true; i = 1; }
    size_t a0 = i;
    while (i < n && tok[i] >= '0' && tok[i] <= '9') i++;
    if (i == a0) return false;
    std::string num = tok.substr(a0, i - a0);
    std::string den = "1";
    if (i < n) {
        if (tok[i] != '/') return false;
        i++;
        if (i < n && tok[i] == '/') i++;
        size_t b0 = i;
        while (i < n && tok[i] >= '0' && tok[i] <= '9') i++;
        if (i == b0 || i != n) return false;
        den = tok.substr(b0, i - b0);
    }
    fmpz_t p, q;
    fmpz_init(p); fmpz_init(q);
    bool ok = fmpz_set_str(p, num.c_str(), 10) == 0 && fmpz_set_str(q, den.c_str(), 10) == 0 && !fmpz_is_zero(q);
    if (ok) {
        if (neg) fmpz_neg(p, p);
        fmpq_set_fmpz_frac(out, p, q);  // canonicalises
    }
    fmpz_clear(p); fmpz_clear(q);
    return ok;
}

inline bool parse_long(const std::string& tok, long& v) {
    if (tok.empty() || tok.size() > 18) return false;
    size_t i = 0;
    bool neg = false;
    if (tok[0] == '-') { neg = true; i = 1; if (tok.size() == 1) return false; }
    long r = 0;
    for (; i < tok.size(); i++) {
        if (tok[i] < '0' || tok[i] > '9') return false;
        r = r * 10 + (tok[i] - '0');
    }
    v = neg ? -r : r;
    return true;
}

// Split on spaces and tabs.
inline std::vector<std::string> split_ws(const std::string& s) {
    std::vector<std::string> out;
    size_t i = 0, n = s.size();
    while (i < n) {
        while (i < n && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r')) i++;
        size_t j = i;
        while (j < n && s[j] != ' ' && s[j] != '\t' && s[j] != '\r') j++;
        if (j > i) out.push_back(s.substr(i, j - i));
        i = j;
    }
    return out;
}

inline std::string fmpq_str(const fmpq_t x) {
    char* c = fmpq_get_str(nullptr, 10, x);
    std::string s(c);
    flint_free(c);
    return s;
}

struct Lambda {
    int l1, l2;
    int m() const { return l1 - l2; }
    int size() const { return l1 + l2; }
    bool operator==(const Lambda& o) const { return l1 == o.l1 && l2 == o.l2; }
};

// lambdas(2, d) of util.jl filtered as in verification.jl:
// lambda1 >= lambda2 >= 0, lambda1 + lambda2 <= d, and not (lambda1 == lambda2 odd).
// Order: Julia's lambdas(2,d) enumerates lambda1 = 0..d, then lambda2 = 0..min(lambda1, d - lambda1).
inline std::vector<Lambda> irreps(int d1) {
    std::vector<Lambda> out;
    for (int a = 0; a <= d1; a++)
        for (int b = 0; b <= a && a + b <= d1; b++)
            if (a != b || a % 2 == 0) out.push_back({a, b});
    return out;
}

// countels(lambda, j, k): c_1(k) = lambda1 - k, c_2(k) = lambda2 + k.
inline int countels(const Lambda& L, int j, int k) { return j == 1 ? L.l1 - k : L.l2 + k; }

// weven: k in 0..m with lambda2 + k even.
inline std::vector<int> weven(const Lambda& L) {
    std::vector<int> w;
    for (int k = 0; k <= L.m(); k++)
        if ((L.l2 + k) % 2 == 0) w.push_back(k);
    return w;
}

inline bool isadmissible(const Lambda& L, int i, int j, int k) {
    if (i == 0) return L.size() == 0 && j == 0 && k == 0;
    if (i == 1) return L.l2 == 0 && j == 0 && k == 0;
    if (i == 2) return (L.l2 + k) % 2 == 0;
    return false;
}

// admissible_tuples(lambda, i, ws, d): (j, k) for j = 0..d, k in ws (j outer, k inner as in Julia).
inline std::vector<std::pair<int, int>> admissible_tuples(const Lambda& L, int i, const std::vector<int>& ws, int d) {
    std::vector<std::pair<int, int>> out;
    for (int j = 0; j <= d; j++)
        for (int k : ws)
            if (isadmissible(L, i, j, k)) out.push_back({j, k});
    return out;
}

// d_tensor = div(d2 - |lambda|, 2) (Julia div truncates toward zero; d2 >= d1 >= |lambda| so it is >= 0).
inline int d_tensor(const Lambda& L, int d2) { return (d2 - L.size()) / 2; }

// Linear index of the matrix Khat_lambda: tuples (i, j, k) for i = 0, 1, 2 in that order.
struct BlockLayout {
    Lambda L;
    std::vector<int> ws;
    int dt;
    std::vector<std::vector<std::pair<int, int>>> tuples;  // tuples[i] for i = 0,1,2
    std::vector<int> offset;                               // linear offset of orbit i
    int size = 0;
    BlockLayout(const Lambda& L_, int d2) : L(L_), ws(weven(L_)), dt(d_tensor(L_, d2)) {
        offset.resize(3);
        for (int i = 0; i <= 2; i++) {
            tuples.push_back(admissible_tuples(L, i, ws, dt));
            offset[i] = size;
            size += (int)tuples[i].size();
        }
    }
};

}  // namespace b24
