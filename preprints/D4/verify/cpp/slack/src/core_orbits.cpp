// Port of monitor/core_orbits.py (see core_orbits.hpp for the canonical form).
#include "core_orbits.hpp"

#include <algorithm>
#include <map>
#include <set>

#include "census.hpp"
#include "pyerr.hpp"

namespace d4s::price {

Rows relabel(const Rows& rows, const std::vector<int>& order) {
    const size_t size = rows.size();
    std::vector<int> sorted_order = order;
    std::sort(sorted_order.begin(), sorted_order.end());
    bool ok = order.size() == size;
    for (size_t i = 0; ok && i < size; i++) ok = sorted_order[i] == (int)i;
    if (!ok) throw py::ValueError("not a vertex permutation");
    Rows out;
    for (int vertex : order) {
        unsigned long row = 0;
        for (size_t position = 0; position < size; position++)
            if (rows[(size_t)vertex] & (1UL << order[position])) row += 1UL << position;
        out.push_back(row);
    }
    return out;
}

namespace {
// color refinement: returns the color of each vertex (ranks of iso-invariant signatures, so the numbering is canonical)
std::vector<int> refine(const Rows& rows) {
    const size_t n = rows.size();
    std::vector<int> color(n);
    for (size_t v = 0; v < n; v++) color[v] = popcount(rows[v]);
    // ranks of the degrees
    auto rerank = [&](const std::vector<std::vector<long>>& sig) {
        std::vector<std::vector<long>> distinct = sig;
        std::sort(distinct.begin(), distinct.end());
        distinct.erase(std::unique(distinct.begin(), distinct.end()), distinct.end());
        std::vector<int> out(n);
        for (size_t v = 0; v < n; v++) out[v] = (int)(std::lower_bound(distinct.begin(), distinct.end(), sig[v]) - distinct.begin());
        return std::make_pair(out, distinct.size());
    };
    std::vector<std::vector<long>> sig(n);
    for (size_t v = 0; v < n; v++) sig[v] = {color[v]};
    auto first = rerank(sig);
    color = first.first;
    size_t classes = first.second;
    while (true) {
        for (size_t v = 0; v < n; v++) {
            std::vector<long> s = {color[v]};
            std::vector<long> around;
            for (size_t w = 0; w < n; w++)
                if (rows[v] & (1UL << w)) around.push_back(color[w]);
            std::sort(around.begin(), around.end());
            s.insert(s.end(), around.begin(), around.end());
            sig[v] = s;
        }
        auto next = rerank(sig);
        const bool stable = next.second == classes;
        color = next.first;
        classes = next.second;
        if (stable) break;
    }
    return color;
}

struct Search {
    const Rows& rows;
    std::vector<int> color;
    std::vector<int> cell_of_position;   // the color of the vertices allowed at each position
    std::vector<int> order, best_order;
    std::vector<unsigned long> words, best_words;
    std::vector<bool> used;
    bool have_best = false;
    size_t n;

    explicit Search(const Rows& r) : rows(r), n(r.size()) {}

    int compare_prefix(size_t length) const {
        if (!have_best) return -1;
        for (size_t i = 0; i < length; i++) {
            if (words[i] < best_words[i]) return -1;
            if (words[i] > best_words[i]) return 1;
        }
        return 0;
    }
    void walk(size_t position) {
        if (position == n) {
            if (!have_best || compare_prefix(n) < 0) {
                best_order = order;
                best_words = words;
                have_best = true;
            }
            return;
        }
        for (size_t v = 0; v < n; v++) {
            if (used[v] || color[v] != cell_of_position[position]) continue;
            unsigned long word = 0;
            for (size_t k = 0; k < position; k++)
                if (rows[v] & (1UL << order[k])) word |= 1UL << k;
            order[position] = (int)v;
            words[position] = word;
            if (compare_prefix(position + 1) > 0) continue;
            used[v] = true;
            walk(position + 1);
            used[v] = false;
        }
    }
};
}  // namespace

Rows graph_key(const Rows& rows) {
    const size_t n = rows.size();
    if (n > 9) throw py::ValueError("graph_key supports at most nine vertices");
    for (size_t v = 0; v < n; v++) {
        if (rows[v] >> n) throw py::ValueError("row outside the vertex range");
        if (rows[v] & (1UL << v)) throw py::ValueError("loop in a graph row");
        for (size_t w = 0; w < n; w++)
            if (((rows[v] >> w) & 1UL) != ((rows[w] >> v) & 1UL)) throw py::ValueError("asymmetric graph rows");
    }
    if (n == 0) return {};
    Search search(rows);
    search.color = refine(rows);
    std::vector<int> sorted_colors = search.color;
    std::sort(sorted_colors.begin(), sorted_colors.end());
    search.cell_of_position = sorted_colors;   // cell c occupies the positions where sorted_colors == c
    search.order.assign(n, 0);
    search.words.assign(n, 0);
    search.used.assign(n, false);
    search.walk(0);
    return relabel(rows, search.best_order);
}

const std::vector<Rows>& core_graphs(long size, long degree) {
    static std::map<std::pair<long, long>, std::vector<Rows>> cache;
    const std::pair<long, long> key = {size, degree};
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    if (!(0 <= size && size <= 8) || !(0 <= degree && degree <= 3)) throw py::ValueError("unsupported core size or degree");
    if (size == 0) return cache[key] = std::vector<Rows>{Rows{}};
    const unsigned long newest = 1UL << (size - 1);
    std::set<Rows> distinct;
    // copy: the recursive call may insert into the cache map (std::map references stay valid, a copy keeps this simple)
    const std::vector<Rows> parents = core_graphs(size - 1, degree);
    for (const Rows& parent : parents) {
        std::vector<int> available;
        for (size_t vertex = 0; vertex < parent.size(); vertex++)
            if (popcount(parent[vertex]) < degree) available.push_back((int)vertex);
        for (long count = 0; count <= std::min<long>(degree, (long)available.size()); count++) {
            std::vector<std::vector<int>> subsets;
            std::vector<int> current;
            combinations(available, (size_t)count, 0, current, subsets);
            for (const std::vector<int>& subset : subsets) {
                Rows rows = parent;
                unsigned long added = 0;
                for (int vertex : subset) {
                    rows[(size_t)vertex] |= newest;
                    added += 1UL << vertex;
                }
                rows.push_back(added);
                distinct.insert(graph_key(rows));
            }
        }
    }
    return cache[key] = std::vector<Rows>(distinct.begin(), distinct.end());
}

}  // namespace d4s::price
