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
#include "sat.hpp"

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
    void append(std::vector<int> row) {
        for (int x : row) nv = std::max(nv, std::abs(x));
        clauses.push_back(std::move(row));
    }
    std::string text() const {
        return dimacs_text(nv, clauses);
    }
};

struct Pool {
    std::unordered_map<std::string, int> ids;
    int id(const std::string& key) {
        return ids.try_emplace(key, static_cast<int>(ids.size()) + 1).first->second;
    }
};

inline void clause(Cnf& cnf, const std::vector<Lit>& row) {
    std::vector<int> sorted;
    sorted.reserve(row.size());
    for (const Lit& x : row) {
        if (x.kind == 1) return;
        if (x.kind == 2) {
            if (!x.v) return;
            sorted.push_back(x.v);
        }
    }
    std::sort(sorted.begin(), sorted.end(), [](int a, int b) { return std::make_pair(std::abs(a), a) < std::make_pair(std::abs(b), b); });
    if (std::adjacent_find(sorted.begin(), sorted.end(), [](int a, int b) { return a == -b; }) != sorted.end()) return;
    sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
    cnf.append(std::move(sorted));
}

inline void cardinality(Cnf& cnf, Pool& pool, const std::vector<int>& lits, i64 low, i64 high, const std::string& tag) {
    i64 n = (i64)lits.size();
    if (high < 0 || low > n || low > high) {
        cnf.append({});
        return;
    }
    low = std::max<i64>(0, low);
    high = std::min(n, high);
    std::vector<Lit> prev(high + 2, LF), curr(high + 2, LF);
    prev[0] = curr[0] = LT;
    const std::string prefix = "counter|" + tag + "|";
    for (i64 i = 1; i <= n; ++i) {
        const std::string row = prefix + std::to_string(i) + "|";
        for (i64 j = 1; j <= std::min(i, high + 1); ++j) {
            Lit y = curr[j] = LV(pool.id(row + std::to_string(j)));
            Lit a = prev[j], b = prev[j - 1], x = LV(lits[i - 1]);
            clause(cnf, {neg(y), a, x});
            clause(cnf, {neg(y), a, b});
            clause(cnf, {neg(a), y});
            clause(cnf, {neg(x), neg(b), y});
        }
        prev.swap(curr);
    }
    clause(cnf, {prev[low]});
    clause(cnf, {neg(prev[high + 1])});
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
