// Port of schur/residual-5555/sign-5746/sign_graph.py and near_turan.py: the exact lower bounds of the
// nonnegative-edge graph tally. Pure integer and rational arithmetic; nothing here reads a file.
#include <algorithm>
#include <array>
#include <map>
#include <optional>
#include <set>
#include <tuple>

#include <flint/fmpz.h>

#include "pyerr.hpp"
#include "sign_graph.hpp"

namespace d4s::sign {

namespace {
void require(bool condition, const std::string& message) {
    if (!condition) throw py::ValueError(message);
}

long comb(long n, long k) {
    if (k < 0 || k > n) return 0;
    long r = 1;
    for (long i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

long fdiv(long a, long b) {   // Python a // b for b > 0
    long q = a / b;
    if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
    return q;
}

js::Value I(long long x) { return js::Value::integer(x); }
js::Value ints(const std::vector<long>& v) {
    js::Value a = js::Value::array();
    for (long x : v) a.push(I(x));
    return a;
}
js::Value row_json(const Row& r) { return ints({r[0], r[1], r[2], r[3]}); }

Q big(const fmpz_t z) { return Q::from_fmpz(z); }
}  // namespace

long balanced(long size, long parts, long degree) {
    long small = fdiv(size, parts), extra = size - small * parts;   // divmod(size, parts)
    return (parts - extra) * comb(small, degree) + extra * comb(small + 1, degree);
}

long ceildiv(long numerator, long denominator) { return -fdiv(-numerator, denominator); }

std::vector<long> triangle_free_caps(long max_alpha) {
    std::vector<long> caps = {0};
    for (long alpha = 1; alpha <= max_alpha; alpha++) {
        long bound = caps.back() + alpha + 1;
        caps.push_back(bound - (bound * alpha) % 2);
    }
    return caps;
}

std::optional<long> two_point_min(const std::vector<std::pair<long, long>>& values, long width, long total) {
    std::vector<std::pair<long, long>> low_options, high_options;
    for (const auto& dv : values) {
        if (dv.first * width <= total) low_options.push_back(dv);
        if (dv.first * width >= total) high_options.push_back(dv);
    }
    if (low_options.empty() || high_options.empty()) return std::nullopt;
    std::optional<long> best;
    for (const auto& lo : low_options)
        for (const auto& hi : high_options) {
            long cost = lo.first == hi.first
                            ? width * lo.second
                            : ceildiv((width * hi.first - total) * lo.second + (total - width * lo.first) * hi.second, hi.first - lo.first);
            best = best ? std::min(*best, cost) : cost;
        }
    return best;
}

js::Value target_obstruction(const Row& row) {
    require(row == TARGET, "not the named target row");
    long edges = row[0], wedges = row[1], triangles = row[2], marked = row[3];
    require(marked == 20 * edges - wedges + triangles, "wrong one-mark incidence");
    long excess = wedges - (3 * 2 * edges - 6 * POPULATION);
    bool identity = excess == 1;
    for (long degree = 0; degree < 22; degree++) identity = identity && (degree - 3) * (degree - 4) >= 0;
    require(identity, "invalid degree identity");
    js::Value witnesses = js::Value::array();
    for (long degree = 0; degree < 22; degree++) {
        if ((degree - 3) * (degree - 4) != 2) continue;
        long fours = 2 * edges - degree - 3 * 21;
        long threes = 21 - fours;
        require(std::min(threes, fours) >= 0, "missing degree list");
        std::vector<long> degrees = {degree};
        for (long i = 0; i < threes; i++) degrees.push_back(3);
        for (long i = 0; i < fours; i++) degrees.push_back(4);
        long sum = 0, moments = 0;
        for (long v : degrees) {
            sum += v;
            moments += comb(v, 2);
        }
        require(sum == 2 * edges && moments == wedges, "degree list does not match its moments");
        long co_floor = 0;
        for (long v : degrees) co_floor += balanced(21 - v, 4, 2);
        long slack = 3 * triangles + 20 * edges - 2 * wedges - co_floor;
        long forced = balanced(21 - degrees[0], 4, 3);
        for (long v : degrees) forced = std::min(forced, balanced(21 - v, 4, 3));
        require(slack == 0 && forced > triangles, "not an exact extremal contradiction");
        js::Value w = js::Value::object();
        w.set("exceptional_degree", I(degree));
        w.set("degree_3", I(threes));
        w.set("degree_4", I(fours));
        w.set("nonneighbor_edge_slack", I(slack));
        w.set("minimum_nonneighbor_triangles", I(forced));
        witnesses.push(w);
    }
    require(witnesses.size() == 2, "wrong number of degree cases");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("EXCLUDED"));
    out.set("row", row_json(row));
    out.set("scope", js::Value::str("graphs with independence at most five"));
    out.set("degree_cases", witnesses);
    return out;
}

// ---------------------------------------------------------------- TriangleTable
TriangleTable::TriangleTable(long size_, long max_alpha) : size(size_), caps(triangle_free_caps(max_alpha)) {
    for (long count = 0; count <= size; count++)
        for (long alpha = 1; alpha <= max_alpha; alpha++) {
            long maximum = comb(count, 3);
            long least = balanced(count, alpha, 2);
            long greatest = comb(count, 2);
            std::vector<std::optional<long>> fewest((size_t)maximum + 1);
            for (long edges = least; edges <= greatest; edges++) {
                long lower;
                if (edges == least) lower = balanced(count, alpha, 3);
                else if (edges == greatest) lower = maximum;
                else {
                    long left = std::max(0L, count - caps[(size_t)alpha]), right = maximum;
                    while (left < right) {
                        long middle = (left + right) / 2;
                        if (accept_triangles(count, alpha, edges, middle)) right = middle;
                        else left = middle + 1;
                    }
                    lower = left;
                }
                lower_[{count, alpha, edges}] = lower;
                if (!fewest[(size_t)lower]) fewest[(size_t)lower] = edges;
            }
            long best = greatest + 1;
            for (size_t index = 0; index < fewest.size(); index++) {
                if (fewest[index]) best = std::min(best, *fewest[index]);
                fewest[index] = best > greatest ? std::optional<long>() : std::optional<long>(best);
            }
            edge_min_[{count, alpha}] = fewest;
        }
}

js::Value TriangleTable::dump() const {
    js::Value out = js::Value::object();
    js::Value lows = js::Value::object();
    for (const auto& kv : lower_) lows.set(std::to_string(std::get<0>(kv.first)) + "," + std::to_string(std::get<1>(kv.first)) + "," + std::to_string(std::get<2>(kv.first)), I(kv.second));
    js::Value mins = js::Value::object();
    for (const auto& kv : edge_min_) {
        js::Value row = js::Value::array();
        for (const auto& v : kv.second) row.push(v ? I(*v) : js::Value::null());
        mins.set(std::to_string(kv.first.first) + "," + std::to_string(kv.first.second), row);
    }
    out.set("lower", lows);
    out.set("edge_min", mins);
    return out;
}

long TriangleTable::lower(long count, long alpha, long edges) const {
    auto it = lower_.find({count, alpha, edges});
    if (it == lower_.end()) throw py::KeyError("lower");
    return it->second;
}

std::optional<long> TriangleTable::lower_get(long count, long alpha, long edges) const {
    auto it = lower_.find({count, alpha, edges});
    if (it == lower_.end()) return std::nullopt;
    return it->second;
}

std::optional<long> TriangleTable::needed_edges(long count, long alpha, long triangles) const {
    if (triangles < 0) return std::nullopt;
    auto it = edge_min_.find({count, alpha});
    if (it == edge_min_.end()) throw py::KeyError("edge_min");
    const auto& row = it->second;
    return row[(size_t)std::min<long>(triangles, (long)row.size() - 1)];
}

std::vector<std::array<long, 3>> TriangleTable::options(long count, long alpha, long edges, long triangles) const {
    std::vector<std::array<long, 3>> choices;
    for (long degree = 0; degree < count; degree++) {
        auto it = lower_.find({count - 1, alpha, edges - degree});
        long through_vertex = balanced(degree, alpha, 2);
        if (it == lower_.end() || it->second + through_vertex > triangles) continue;
        std::optional<long> nonneighbor = needed_edges(count - 1 - degree, alpha - 1, triangles - through_vertex);
        if (nonneighbor) choices.push_back({degree, it->second, *nonneighbor});
    }
    return choices;
}

bool TriangleTable::accept_triangles(long count, long alpha, long edges, long triangles) const {
    auto opts = options(count, alpha, edges, triangles);
    std::vector<std::pair<long, long>> a, b;
    for (const auto& o : opts) {
        a.push_back({o[0], o[1]});
        b.push_back({o[0], o[2] + o[0] * o[0]});
    }
    // value + degree**2 for the third entry: (degree, nonneighbor_edges + degree**2)
    auto deleted = two_point_min(a, count, 2 * edges);
    if (!deleted || *deleted > (count - 3) * triangles) return false;
    auto total = two_point_min(b, count, 2 * edges);
    if (!total) throw py::TypeError("'<=' not supported between instances of 'NoneType' and 'int'");
    return *total <= 3 * triangles + count * edges;
}

long TriangleTable::max_wedges(long edges, long triangles, std::optional<long> max_degree) const {
    auto key = std::make_tuple(edges, triangles, max_degree ? *max_degree : -1L, (bool)max_degree);
    auto it = memo_.find(key);
    if (it != memo_.end()) return it->second;
    auto opts = options(size, 5, edges, triangles);
    std::vector<std::pair<long, long>> values;
    for (const auto& o : opts)
        if (!max_degree || o[0] <= *max_degree) values.push_back({o[0], o[2]});   // (degree, nonneighbor edges)
    auto total = two_point_min(values, size, 2 * edges);
    long result = !total ? -1 : fdiv(3 * triangles + (size - 2) * edges - *total, 2);
    memo_[key] = result;
    return result;
}

std::optional<long> TriangleTable::triangle_floor(long edges, long wedges, long prior, std::optional<long> max_degree) const {
    long left = std::max(prior, lower(size, 5, edges));
    long right = fdiv(wedges, 3);
    if (left > right || wedges > max_wedges(edges, right, max_degree)) return std::nullopt;
    while (left < right) {
        long middle = (left + right) / 2;
        if (wedges <= max_wedges(edges, middle, max_degree)) right = middle;
        else left = middle + 1;
    }
    return left;
}

// ---------------------------------------------------------------- graphs
Row graph_counts(const std::vector<std::pair<long, long>>& edges_in, long size) {
    std::set<std::pair<long, long>> edges;
    for (const auto& e : edges_in) {
        require(0 <= e.first && e.first < e.second && e.second < size, "invalid graph edges");
        edges.insert(e);
    }
    require(edges.size() == edges_in.size(), "duplicate graph edges");
    long wedges = 0, triangles = 0, covered = 0;
    for (long a = 0; a < size; a++)
        for (long b = a + 1; b < size; b++)
            for (long c = b + 1; c < size; c++) {
                long mark = (long)edges.count({a, b}) + (long)edges.count({a, c}) + (long)edges.count({b, c});
                wedges += comb(mark, 2);
                if (mark == 3) triangles++;
                if (mark > 0) covered++;
            }
    return {(long)edges.size(), wedges, triangles, covered};
}

std::pair<std::vector<long>, Row> clique_witness() {
    std::vector<long> parts = {4, 4, 4, 5, 5};
    std::vector<std::pair<long, long>> edges;
    long offset = 0;
    for (long part : parts) {
        for (long a = offset; a < offset + part; a++)
            for (long b = a + 1; b < offset + part; b++) edges.push_back({a, b});
        offset += part;
    }
    return {parts, graph_counts(edges)};
}

// ---------------------------------------------------------------- exact_tally
namespace {
struct Cand {
    Q score;
    Row row;
};
bool less(const Cand& a, const Cand& b) {   // Python tuple comparison (score, *row)
    int c = cmp(a.score, b.score);
    if (c != 0) return c < 0;
    return a.row < b.row;
}
}  // namespace

Tally exact_tally(const Q& mark_one, const Q& mark_mixed, const Q& extra_two, const Q& extra_three, const TriangleTable& table, const js::Value* cover,
                  long edge_floor, const std::map<long, std::pair<long, long>>* profile) {
    const long P = POPULATION;
    require(edge_floor >= 38 && edge_floor <= comb(P, 2), "invalid edge floor");
    if (profile) {
        bool ok = edge_floor > 38 && (long)profile->size() == comb(P, 2) - edge_floor + 1;
        for (long e = edge_floor; ok && e <= comb(P, 2); e++) ok = profile->count(e) > 0;
        if (ok)
            for (const auto& kv : *profile) ok = ok && 0 <= kv.second.first && kv.second.first < P && 0 <= kv.second.second && kv.second.second <= 20 * kv.first;
        require(ok, "invalid signed degree profile");
    }
    std::array<Q, 4> raw = {mark_one, Q(3) * mark_mixed, extra_two, extra_three - Q(3) * extra_two};
    bool positive = true;
    for (const Q& v : raw) positive = positive && v > Q(0);
    require(positive, "signed tally requires positive rational weights");
    fmpz_t denominator;
    fmpz_init(denominator);
    fmpz_one(denominator);
    for (const Q& v : raw) fmpz_lcm(denominator, denominator, fmpq_denref(v.v));
    Q den = big(denominator);
    std::array<Q, 4> scaled;
    for (size_t i = 0; i < 4; i++) {
        scaled[i] = raw[i] * den;
        require(scaled[i].is_integer(), "nonintegral scale");
    }
    fmpz_clear(denominator);
    const Q &mark = scaled[0], &mixed = scaled[1], &wedge = scaled[2], &triangle = scaled[3];
    auto score = [&](const Row& r) -> Q {
        return Q(r[3] - 696) * mark + Q(r[0] - 38) * mixed + Q(r[1]) * wedge + Q(r[2]) * triangle;
    };
    auto witness = clique_witness();
    const std::vector<long>& witness_parts = witness.first;
    const Row& witness_row = witness.second;
    std::optional<Cand> best;
    if (edge_floor == 38) best = Cand{score(witness_row), witness_row};
    std::optional<Cand> incumbent;
    long c_prior = 0, c_dominated = 0, c_excluded = 0, c_raised = 0, c_visited = 0;
    std::vector<Cand> ranked;
    long sparse_rows = 0, rank_excluded = 0, profile_excluded = 0;
    for (long edges = 38; edges <= comb(P, 2); edges++) {
        long base_wedges = balanced(2 * edges, P, 2);
        long regular = fdiv(2 * edges, P), extra = 2 * edges - regular * P;
        long base_co = (P - extra) * balanced(21 - regular, 4, 2);
        if (extra) base_co += extra * balanced(20 - regular, 4, 2);
        for (long wedges = base_wedges; wedges <= 20 * edges; wedges++) {
            c_visited++;
            long previous = std::max({4L, ceildiv(176 - 2 * edges, 19), ceildiv(base_co - 20 * edges + 2 * wedges, 3)});
            long ones = std::max(696L, 20 * edges - wedges + previous);
            if (previous > fdiv(wedges, 3) || ones > 1540) continue;
            c_prior++;
            Row old_row = {edges, wedges, previous, ones};
            Q old_score = score(old_row);
            Cand candidate{old_score, old_row};
            if (!incumbent || less(candidate, *incumbent)) incumbent = candidate;
            if (edges < edge_floor) {
                rank_excluded++;
                continue;
            }
            if (best && !less(candidate, *best)) {   // candidate >= best
                c_dominated++;
                continue;
            }
            if (profile && wedges > profile->at(edges).second) {
                profile_excluded++;
                continue;
            }
            if (cover && edges <= cover->at("largest_22_edge_count").as_i64()) {
                long floor_value = cover->at("triangle_floor").as_i64();
                Row sparse = {edges, wedges, floor_value, std::max(696L, 20 * edges - wedges + floor_value)};
                require(edge_floor == 38 && score(sparse) >= score(witness_row), "sparse cover does not pay the unrestricted witness price");
                sparse_rows++;
                continue;
            }
            std::optional<long> minimum = table.triangle_floor(edges, wedges, previous, profile ? std::optional<long>(profile->at(edges).first) : std::nullopt);
            if (!minimum || 20 * edges - wedges + *minimum > 1540) {
                c_excluded++;
                continue;
            }
            if (*minimum > previous) c_raised++;
            Row new_row = {edges, wedges, *minimum, std::max(696L, 20 * edges - wedges + *minimum)};
            Cand nc{score(new_row), new_row};
            if (!best || less(nc, *best)) best = nc;
            ranked.push_back(nc);
        }
    }
    require(best && incumbent && incumbent->row == TARGET && incumbent->score < best->score, "old gate or strict price changed");
    require(c_visited == 173436 && c_prior == 135676, "wrong row census");
    std::stable_sort(ranked.begin(), ranked.end(), less);
    Tally out;
    out.credit = best->score / den;
    out.incumbent_credit = incumbent->score / den;
    out.row = best->row;
    out.incumbent_row = incumbent->row;
    js::Value result = js::Value::object();
    result.set("status", js::Value::str("PASS"));
    result.set("scope", js::Value::str("same signed tally with smaller-induced-graph bounds"));
    result.set("obstruction", target_obstruction());
    js::Value cases = js::Value::object();
    cases.set("prior_relaxed", I(c_prior));
    cases.set("dominated", I(c_dominated));
    cases.set("excluded", I(c_excluded));
    cases.set("raised", I(c_raised));
    cases.set("visited", I(c_visited));
    result.set("cases", cases);
    result.set("incumbent_row", row_json(incumbent->row));
    result.set("incumbent_credit", js::Value::str(out.incumbent_credit.str()));
    result.set("row", row_json(best->row));
    result.set("credit", js::Value::str(out.credit.str()));
    js::Value honest = js::Value::object();
    honest.set("parts", ints(witness_parts));
    honest.set("row", row_json(witness_row));
    honest.set("credit", js::Value::str((score(witness_row) / den).str()));
    result.set("honest_graph", honest);
    js::Value marginal = js::Value::object();
    for (long edges = 38; edges < 56; edges++) marginal.set(std::to_string(edges), I(table.lower(P, 5, edges)));
    result.set("marginal_triangle_lower", marginal);
    js::Value competitors = js::Value::array();
    for (size_t i = 0; i < ranked.size() && i < 10; i++) {
        js::Value pair = js::Value::array();
        pair.push(js::Value::str((ranked[i].score / den).str()));
        pair.push(row_json(ranked[i].row));
        competitors.push(pair);
    }
    result.set("checked_competitors", competitors);
    if (cover) {
        result.set("clique_cover", *cover);
        result.set("sparse_rows", I(sparse_rows));
        result.set("graph_optimal", js::Value::boolean(best->row == witness_row));
    }
    if (edge_floor != 38) {
        result.set("edge_floor", I(edge_floor));
        result.set("geometric_rows_excluded", I(rank_excluded));
    }
    if (profile) result.set("degree_profile_excluded", I(profile_excluded));
    out.json = result;
    return out;
}

// ---------------------------------------------------------------- near_turan.py
namespace {
void partitions_rec(long total, long parts, long least, std::vector<long>& prefix, std::vector<std::vector<long>>& out) {
    if (parts == 1) {
        if (total >= least) {
            prefix.push_back(total);
            out.push_back(prefix);
            prefix.pop_back();
        }
        return;
    }
    for (long size = least; size <= total / parts; size++) {
        prefix.push_back(size);
        partitions_rec(total - size, parts - 1, size, prefix, out);
        prefix.pop_back();
    }
}
}  // namespace

std::vector<std::vector<long>> partitions(long total, long parts, long least) {
    std::vector<std::vector<long>> out;
    std::vector<long> prefix;
    partitions_rec(total, parts, least, prefix, out);
    return out;
}

js::Value cover_certificate() {
    js::Value cases = js::Value::array();
    long profiles = 0, pairs = 0;
    std::set<std::pair<long, long>> resolved;
    for (long size = 0; size < 23; size++) resolved.insert({size, 0});
    for (long size = 15; size < 23; size++) {
        for (long excess = 1; excess < fdiv(size, 5) - 1; excess++) {
            long edges = balanced(size, 5, 2) + excess;
            long base = balanced(size - 1, 5, 2);
            long low = ceildiv(2 * edges, size), high = std::min(size - 1, edges - base);
            for (long degree = low; degree <= high; degree++) {
                long removed = edges - degree;
                long remainder = removed - base;
                require(resolved.count({size - 1, remainder}) > 0, "missing smaller clique cover");
                long local_profiles = 0, local_pairs = 0;
                for (const std::vector<long>& sizes : partitions(size - 1, 5)) {
                    long within = 0;
                    for (long part : sizes) within += comb(part, 2);
                    long crosses = removed - within;
                    if (crosses < 0) continue;
                    local_profiles++;
                    for (size_t a = 0; a < sizes.size(); a++)
                        for (size_t b = a + 1; b < sizes.size(); b++) {
                            long first = sizes[a], second = sizes[b];
                            for (long use_first = 0; use_first <= std::min(first - 1, degree); use_first++) {
                                long use_second = std::min(second - 1, degree - use_first);
                                local_pairs++;
                                require((first - use_first) * (second - use_second) > crosses, "cross edges may block an independent transversal");
                            }
                        }
                }
                require(local_profiles > 0 && local_pairs > 0, "empty degree case");
                profiles += local_profiles;
                pairs += local_pairs;
                cases.push(ints({size, excess, degree, remainder, local_profiles, local_pairs}));
            }
            resolved.insert({size, excess});
        }
    }
    require(resolved.count({22, 1}) > 0 && resolved.count({22, 2}) > 0, "sparse 22-vertex covers missing");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("PASS"));
    out.set("largest_22_edge_count", I(balanced(22, 5, 2) + 2));
    out.set("triangle_floor", I(balanced(22, 5, 3)));
    out.set("cases", cases);
    out.set("profiles", I(profiles));
    out.set("transversal_checks", I(pairs));
    return out;
}

}  // namespace d4s::sign
