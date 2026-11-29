// The CNF classes of t9_W289_cnf.py (IDPool, CNF, clause, cardinality) and combinations(range(lo, hi), k), shared by the
// graph CNF builders of steps 22 and 25. Text output is the producer's: `p cnf V C`, one line per clause, ' 0' terminated.
#pragma once
#include <algorithm>
#include <cstdlib>
#include <functional>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

#include "pyint.hpp"

namespace d4g {
namespace cnfb {

struct Lit {
    int kind;   // 0 False, 1 True, 2 variable literal
    int v;
};
inline const Lit LF = {0, 0}, LT = {1, 0};
inline Lit LV(int v) { return {2, v}; }
inline Lit neg(Lit x) { return x.kind == 2 ? Lit{2, -x.v} : Lit{x.kind ? 0 : 1, 0}; }

struct Cnf {
    std::vector<std::vector<int>> clauses;
    int nv = 0;
    void append(const std::vector<int>& row) {
        clauses.push_back(row);
        for (int x : row) nv = std::max(nv, std::abs(x));
    }
    std::string text() const {
        std::string t = "p cnf " + std::to_string(nv) + " " + std::to_string(clauses.size()) + "\n";
        for (const auto& row : clauses) {
            for (int x : row) t += std::to_string(x) + " ";
            t += "0\n";
        }
        return t;
    }
};

struct Pool {
    std::unordered_map<std::string, int> ids;
    int id(const std::string& key) {
        auto it = ids.find(key);
        if (it != ids.end()) return it->second;
        int v = (int)ids.size() + 1;
        ids[key] = v;
        return v;
    }
};

inline void clause(Cnf& cnf, const std::vector<Lit>& row) {
    std::set<int> out;
    for (const Lit& x : row) {
        if (x.kind == 1) return;
        if (x.kind == 2) out.insert(x.v);
    }
    for (int x : out)
        if (out.count(-x)) return;
    std::vector<int> sorted(out.begin(), out.end());
    std::sort(sorted.begin(), sorted.end(), [](int a, int b) { return std::make_pair(std::abs(a), a) < std::make_pair(std::abs(b), b); });
    cnf.append(sorted);
}

inline void cardinality(Cnf& cnf, Pool& pool, const std::vector<int>& lits, i64 low, i64 high, const std::string& tag) {
    i64 n = (i64)lits.size();
    if (high < 0 || low > n || low > high) {
        cnf.append({});
        return;
    }
    low = std::max<i64>(0, low);
    high = std::min(n, high);
    auto state = [&](i64 i, i64 j) -> Lit {
        if (j == 0) return LT;
        if (i == 0 || j > i) return LF;
        return LV(pool.id("counter|" + tag + "|" + std::to_string(i) + "|" + std::to_string(j)));
    };
    for (i64 i = 1; i <= n; ++i)
        for (i64 j = 1; j <= std::min(i, high + 1); ++j) {
            Lit y = state(i, j), a = state(i - 1, j), b = state(i - 1, j - 1), x = LV(lits[i - 1]);
            clause(cnf, {neg(y), a, x});
            clause(cnf, {neg(y), a, b});
            clause(cnf, {neg(a), y});
            clause(cnf, {neg(x), neg(b), y});
        }
    clause(cnf, {state(n, low)});
    clause(cnf, {neg(state(n, high + 1))});
}

inline void combos(int lo, int hi, int k, const std::function<void(const std::vector<int>&)>& visit) {   // combinations(range(lo, hi), k)
    int n = hi - lo;
    if (k > n) return;
    std::vector<int> idx(k);
    for (int i = 0; i < k; ++i) idx[i] = i;
    std::vector<int> cur(k);
    while (true) {
        for (int i = 0; i < k; ++i) cur[i] = lo + idx[i];
        visit(cur);
        int i = k - 1;
        while (i >= 0 && idx[i] == n - k + i) --i;
        if (i < 0) return;
        ++idx[i];
        for (int j = i + 1; j < k; ++j) idx[j] = idx[j - 1] + 1;
    }
}

}  // namespace cnfb
}  // namespace d4g
