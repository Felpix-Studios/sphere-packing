// The lowest layer of the graph-anchor stage. See price_base.hpp.
#include "price_base.hpp"

#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <set>

#include "pyerr.hpp"

namespace d4s::price {

namespace {
long floordiv(long a, long b) {
    long q = a / b;
    if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
    return q;
}
long ceil_q(const Q& x) {
    fmpz_t n;
    fmpz_init(n);
    fmpz_cdiv_q(n, fmpq_numref(x.v), fmpq_denref(x.v));
    long r = fmpz_get_si(n);
    fmpz_clear(n);
    return r;
}
long comb(long n, long k) { return comb_long(n, k); }
}  // namespace

// ---------------------------------------------------------------- low_paths.py
Costs path_costs(const std::vector<long>& stubs, bool cycle) {
    using State = std::tuple<bool, bool, long>;
    std::map<State, long> states = {{State{false, false, 0}, 0}};
    for (size_t index = 0; index < stubs.size(); index++) {
        std::map<State, long> updated;
        for (const auto& kv : states) {
            const bool first = std::get<0>(kv.first), previous = std::get<1>(kv.first);
            const long count = std::get<2>(kv.first), cost = kv.second;
            for (bool select : {false, true}) {
                if (select && (previous || (cycle && first && index == stubs.size() - 1))) continue;
                State key{index == 0 ? select : first, select, count + (select ? 1 : 0)};
                long cost_then = cost + (select ? stubs[index] : 0);
                auto it = updated.find(key);
                if (it == updated.end() || cost_then < it->second) updated[key] = cost_then;
            }
        }
        states = updated;
    }
    long top = 0;
    for (const auto& kv : states) top = std::max(top, std::get<2>(kv.first));
    Costs out;
    for (long size = 0; size <= top; size++) {
        bool any = false;
        long best = 0;
        for (const auto& kv : states)
            if (std::get<2>(kv.first) == size && (!any || kv.second < best)) {
                best = kv.second;
                any = true;
            }
        if (!any) throw py::ValueError("min() arg is an empty sequence");
        out.push_back(best);
    }
    return out;
}

Costs combined(const Costs& left, const Costs& right) {
    Costs out;
    const long ll = (long)left.size(), lr = (long)right.size();
    for (long size = 0; size < ll + lr - 1; size++) {
        bool any = false;
        long best = 0;
        for (long count = std::max(0L, size + 1 - lr); count < std::min(ll, size + 1); count++) {
            long v = left[(size_t)count] + right[(size_t)(size - count)];
            if (!any || v < best) {
                best = v;
                any = true;
            }
        }
        if (!any) throw py::ValueError("min() arg is an empty sequence");
        out.push_back(best);
    }
    return out;
}

namespace {
struct PathType {
    long use_one, use_two, edges, triangles;
    Costs costs;
};
}  // namespace

const std::vector<Signature>& signatures(long zero, long one, long two, long alpha) {
    static std::map<std::array<long, 4>, std::vector<Signature>> cache;
    const std::array<long, 4> ckey = {zero, one, two, alpha};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    std::vector<Signature> result_list;
    if (zero > alpha) return cache[ckey] = result_list;
    std::vector<PathType> types;
    if (one) types.push_back({1, 0, 0, 0, Costs{0, 1}});
    if (two) types.push_back({0, 1, 0, 0, Costs{0, 2}});
    for (long size = 2; size <= one + two; size++) {
        for (long ones = 0; ones <= std::min(2L, one); ones++)
            if (size - ones <= two) {
                std::vector<long> stubs;
                stubs.push_back(ones == 0 ? 1 : 0);
                for (long i = 0; i < size - 2; i++) stubs.push_back(0);
                stubs.push_back(ones <= 1 ? 1 : 0);
                types.push_back({ones, size - ones, size - 1, 0, path_costs(stubs, false)});
            }
        if (3 <= size && size <= two) types.push_back({0, size, size, size == 3 ? 1 : 0, path_costs(std::vector<long>((size_t)size, 0), true)});
    }
    using Result = std::set<Signature>;
    std::map<std::array<long, 3>, std::vector<Signature>> memo;
    std::function<const std::vector<Signature>&(long, long, long)> add = [&](long parts_one, long parts_two, long index) -> const std::vector<Signature>& {
        const std::array<long, 3> k = {parts_one, parts_two, index};
        auto it = memo.find(k);
        if (it != memo.end()) return it->second;
        std::vector<Signature> out;
        if (parts_one == 0 && parts_two == 0) {
            out.push_back({0, 0, Costs{0}});
            return memo[k] = out;
        }
        Result result;
        for (size_t cursor = (size_t)index; cursor < types.size(); cursor++) {
            const PathType& t = types[cursor];
            if (t.use_one > parts_one || t.use_two > parts_two || (long)t.costs.size() - 1 > alpha - zero) continue;
            const std::vector<Signature> sub = add(parts_one - t.use_one, parts_two - t.use_two, (long)cursor);
            for (const Signature& s : sub) {
                const long extra_edges = std::get<0>(s), extra_triangles = std::get<1>(s);
                const Costs& extra_costs = std::get<2>(s);
                if ((long)t.costs.size() + (long)extra_costs.size() - 2 <= alpha - zero)
                    result.insert({t.edges + extra_edges, t.triangles + extra_triangles, combined(t.costs, extra_costs)});
            }
        }
        out.assign(result.begin(), result.end());
        return memo[k] = out;
    };
    const std::vector<Signature> base = add(one, two, 0);
    for (const Signature& s : base) result_list.push_back({std::get<0>(s), std::get<1>(s), combined(Costs((size_t)zero + 1, 0), std::get<2>(s))});
    return cache[ckey] = result_list;
}

bool feasible(const sign::TriangleTable& table, const std::map<long, long>& floors, long size, long alpha, long edges, long triangles, long zeros, long ones,
              long twos) {
    const long core = size - zeros - ones - twos;
    const long low_degree = ones + 2 * twos;
    for (const Signature& sig : signatures(zeros, ones, twos, alpha)) {
        const long internal = std::get<0>(sig), low_triangles = std::get<1>(sig);
        const Costs& costs = std::get<2>(sig);
        const long core_edges = edges - low_degree + internal;
        const long slack = triangles - low_triangles;
        auto fl = floors.find(core);
        if (fl == floors.end()) throw py::KeyError(std::to_string(core));
        if (core_edges < fl->second || slack < 0) continue;
        bool broke = false;
        for (size_t count = 0; count < costs.size(); count++) {
            const long left = std::max(0L, core - costs[count]);
            const long independent = alpha - (long)count;
            if (left) {
                std::optional<long> lower = independent ? table.needed_edges(left, independent, slack) : std::nullopt;
                if (!lower || *lower > core_edges) {
                    broke = true;
                    break;
                }
            }
        }
        if (!broke) return true;
    }
    return false;
}

// ---------------------------------------------------------------- rank_incidence.py
EdgeBound edge_bound(long population, long dimension, const Q& upper, const Q* negative_cut, bool envelope) {
    require_v(population > 2 * dimension && 2 * dimension > 0 && upper > Q(0) && upper <= Q(1), "invalid signed Gram domain");
    require_v(!negative_cut || (*negative_cut > Q(0) && *negative_cut < Q(1)), "invalid negative cut");
    js::Value data = js::Value::object();
    if (envelope) {
        bool ok = negative_cut != nullptr;
        for (long size = 1; ok && size < population; size++) {
            Q rhs = Q(1) + Q(size - 1) * *negative_cut;
            ok = Q(size) + Q(size) * Q(size - 1) * upper <= rhs * rhs;
        }
        require_v(ok, "invalid negative projection envelope");
        data.set("negative_projection_cut", jq(*negative_cut));
        data.set("projection_orders_checked", jint(population - 1));
    } else if (negative_cut) {
        require_v(Q(2) * *negative_cut * *negative_cut - Q(1) >= upper, "negative side need not be a matching");
        data.set("negative_matching_cut", jq(*negative_cut));
        data.set("antipodal_pair_lower", jq(Q(2) * *negative_cut * *negative_cut - Q(1)));
        data.set("matching_edges_at_most", jint(population / 2));
    }
    Q threshold = negative_cut ? *negative_cut : Q(1);
    Q sum_squares_floor = (Q(population * population, dimension) - Q(population)) / Q(2);
    Q negative_constant = envelope ? Q(population, 2) : threshold * Q(population, 2) + (Q(1) - threshold) * Q(population / 2);
    Q edges = (sum_squares_floor - negative_constant) / (upper * (threshold + upper));
    require_v(edges <= Q(comb(population, 2)), "inconsistent signed Gram count");
    EdgeBound b;
    b.dimension = dimension;
    b.population = population;
    b.edge_floor = ceil_q(edges);
    b.cosine_upper = upper;
    if (negative_cut) b.negative_projection_cut = *negative_cut;
    js::Value j = js::Value::object();
    j.set("dimension", jint(dimension));
    j.set("population", jint(population));
    j.set("cosine_upper", jq(upper));
    j.set("sum_squares_floor", jq(sum_squares_floor));
    j.set("edge_lower_fraction", jq(edges));
    j.set("edge_floor", jint(b.edge_floor));
    for (size_t i = 0; i < data.keys.size(); i++) j.set(data.keys[i], data.vals[i]);
    b.json = j;
    return b;
}

EdgeBound checked_bound(Prepared& prepared, bool matching, bool envelope) {
    js::Value info = incidence();
    const long count = info.at("near_count").as_i64(), dimension = info.at("ambient_dimension").as_i64();
    Model& model = *prepared.model;
    require_v(count == 22 && dimension == 4 && model.M() == 25 && prepared.counts.at(NEAR_KEY) == 696 && js::equal(prepared.census, info) &&
                  Q(4) + model.lo(0) * model.lo(0) > model.hi(0) * model.hi(0),
              "wrong fixed near-direction contact domain");
    Q upper = d4::typed::tau(model.hi(0), model.hi(0));
    Q cut;
    const Q* cutp = nullptr;
    if (envelope) {
        cut = Q(737, 1000);
        cutp = &cut;
    } else if (matching) {
        cut = Q(869, 1000);
        cutp = &cut;
    }
    EdgeBound bound = edge_bound(count, dimension, upper, cutp, envelope);
    require_v(bound.edge_floor == (envelope ? 61 : (matching ? 56 : 51)), "unexpected fixed near-direction rank edge floor");
    return bound;
}

// ---------------------------------------------------------------- rank_joint.py
long independence_wedges(long size, long edges, long max_degree) {
    require_v(max_degree >= 1 && max_degree < size, "invalid independence degree cap");
    bool have = false;
    long best = 0;
    for (long split = 0; split < max_degree; split++) {
        const long linear = max_degree + 2 * split + 1;
        const long constant = -max_degree * (2 * split + 1) - split * (split + 1) - linear - 1;
        const long inverse = max_degree * split * (split + 1) - constant;
        bool ok = inverse >= 0;
        for (long degree = 0; ok && degree <= max_degree; degree++) ok = (degree + 1) * (constant + linear * degree - 2 * comb(degree, 2)) + inverse >= 0;
        require_v(ok, "invalid independence wedge majorant");
        long cand = floordiv(size * constant + 2 * edges * linear + 5 * inverse, 2);
        if (!have || cand < best) {
            best = cand;
            have = true;
        }
    }
    return best;
}

DegreeProfile degree_profile(const EdgeBound& bound, bool independence) {
    const long size = bound.population, dimension = bound.dimension;
    DegreeProfile out;
    for (long kept = 0; kept < size; kept++) {
        Q cut = bound.negative_projection_cut;
        out.floors[kept] = kept > 2 * dimension ? edge_bound(kept, dimension, bound.cosine_upper, &cut, true).edge_floor : 0;
    }
    for (long edges = bound.edge_floor; edges <= comb(size, 2); edges++) {
        long remaining = 2 * edges, wedge_upper = 0, cap = size - 1, max_degree = -1;
        bool have_max = false;
        for (long removed = 1; removed <= size; removed++) {
            const long floor_edges = out.floors.at(size - removed);
            require_v(edges >= floor_edges, "a subset edge lower exceeds the whole graph count");
            cap = std::min(cap, floordiv(edges - floor_edges + comb(removed, 2), removed));
            if (!have_max) {
                max_degree = cap;
                have_max = true;
            }
            const long vertex = std::min(remaining, cap);
            wedge_upper += comb(vertex, 2);
            remaining -= vertex;
        }
        require_v(remaining == 0, "deletion caps contradict the prescribed degree total");
        if (independence) wedge_upper = std::min(wedge_upper, independence_wedges(size, edges, max_degree));
        out.by_edges[edges] = {max_degree, wedge_upper};
    }
    return out;
}

// ---------------------------------------------------------------- price_profiles.py
namespace {
long lcm_range(long n) {   // lcm(1, ..., n)
    long l = 1;
    for (long k = 2; k <= n; k++) {
        long a = l, b = k;
        while (b) {
            long t = a % b;
            a = b;
            b = t;
        }
        l = l / a * k;
    }
    return l;
}
}  // namespace

std::optional<std::vector<long>> degree_witness(const std::vector<long>& prefix, long maximum, long edges, long wedges, long independence,
                                                const std::function<void()>& visit, const Limits* vertex_limits, const LowDegrees* low_degrees) {
    const long size = (long)prefix.size() - 1;
    require_v(maximum >= 0 && maximum < size && edges >= 0 && edges <= comb(size, 2) && wedges >= 0 && wedges <= std::max(0L, size - 2) * edges && independence >= 1 &&
                  independence <= size,
              "invalid degree moments");
    const long denom = lcm_range(maximum + 1);
    std::vector<long> inverse;
    for (long degree = 0; degree <= maximum; degree++) inverse.push_back(denom / (degree + 1));
    const long degree_total = 2 * edges;
    const std::map<long, std::vector<long>>* allowed = vertex_limits ? &vertex_limits->first : nullptr;
    const std::vector<long> budgets0 = vertex_limits ? vertex_limits->second : std::vector<long>();
    using Search = std::function<std::optional<std::vector<long>>(long, long, long, long, long, const std::vector<long>&, long, long)>;
    Search search = [&](long top, long remaining, long total, long squares, long reciprocal, const std::vector<long>& budget, long ones,
                        long twos) -> std::optional<std::vector<long>> {
        visit();
        bool negative_budget = false;
        for (long v : budget) negative_budget = negative_budget || v < 0;
        if (reciprocal < 0 || negative_budget) return std::nullopt;
        if (!remaining) {
            if (total == 0 && squares == 0 && (!low_degrees || (*low_degrees)(0, ones, twos))) return std::vector<long>();
            return std::nullopt;
        }
        if (!(0 <= total && total <= top * remaining) || !(0 <= squares && squares <= top * total)) return std::nullopt;
        const long mean = total / remaining, extra = total % remaining;
        const long low_square = remaining * mean * mean + extra * (2 * mean + 1);
        const long low_reciprocal = (remaining - extra) * inverse[(size_t)mean] + (extra ? extra * inverse[(size_t)mean + 1] : 0);
        if (squares < low_square || reciprocal < low_reciprocal) return std::nullopt;
        if (top) {
            const long full = total / top, part = total % top;
            if (squares > full * top * top + part * part) return std::nullopt;
        }
        long count = top ? std::min({remaining, total / top, squares / (top * top)}) : remaining;
        if (allowed && !allowed->count(top)) count = 0;
        const long used = size - remaining, degree_used = degree_total - total;
        for (long increment = 1; increment <= count; increment++)
            if (degree_used + increment * top > prefix[(size_t)(used + increment)]) {
                count = increment - 1;
                break;
            }
        if (!top) {
            bool zero_budget = !allowed;
            if (!zero_budget && allowed->count(0)) {
                const std::vector<long>& costs = allowed->at(0);
                if (costs.size() != budget.size()) throw py::ValueError("zip() argument 2 is shorter than argument 1");
                zero_budget = true;
                for (size_t i = 0; i < costs.size(); i++) zero_budget = zero_budget && remaining * costs[i] <= budget[i];
            }
            if (count == remaining && total == 0 && squares == 0 && zero_budget && (!low_degrees || (*low_degrees)(remaining, ones, twos)))
                return std::vector<long>((size_t)remaining, 0);
            return std::nullopt;
        }
        for (long taken = count; taken >= 0; taken--) {
            std::vector<long> rest_budget = budget;
            if (taken && allowed) {
                const std::vector<long>& costs = allowed->at(top);
                if (costs.size() != budget.size()) throw py::ValueError("zip() argument 2 is shorter than argument 1");
                for (size_t i = 0; i < budget.size(); i++) rest_budget[i] = budget[i] - taken * costs[i];
            }
            auto witness = search(top - 1, remaining - taken, total - taken * top, squares - taken * top * top, reciprocal - taken * inverse[(size_t)top], rest_budget,
                                  top == 1 ? taken : ones, top == 2 ? taken : twos);
            if (witness) {
                std::vector<long> out((size_t)taken, top);
                out.insert(out.end(), witness->begin(), witness->end());
                return out;
            }
        }
        return std::nullopt;
    };
    return search(maximum, size, degree_total, 2 * (wedges + edges), independence * denom, budgets0, 0, 0);
}

void check_witness(const std::vector<long>& degrees, const std::vector<long>& prefix, long edges, long wedges, long maximum, const Limits* limits) {
    const long NEAR = 23, INDEPENDENCE = 5;
    long sum = 0, wedge_sum = 0;
    Q reciprocal(0);
    bool ok = (long)degrees.size() == NEAR;
    for (long d : degrees) {
        ok = ok && d >= 0 && d <= maximum;
        sum += d;
        wedge_sum += comb(d, 2);
        reciprocal += Q(1, d + 1);
    }
    for (size_t i = 0; ok && i + 1 < degrees.size(); i++) ok = degrees[i] >= degrees[i + 1];
    ok = ok && sum == 2 * edges && wedge_sum == wedges && reciprocal <= Q(INDEPENDENCE);
    require_v(ok, "invalid integer degree witness");
    long running = 0;
    for (size_t i = 0; i < degrees.size(); i++) {
        running += degrees[i];
        require_v(running <= prefix.at(i + 1), "degree witness exceeds a deletion prefix");
    }
    if (limits) {
        bool within = true;
        for (long d : degrees) within = within && limits->first.count(d);
        for (size_t index = 0; within && index < limits->second.size(); index++) {
            long total = 0;
            for (long d : degrees) total += limits->first.at(d).at(index);
            within = within && total <= limits->second[index];
        }
        require_v(within, "degree witness exceeds a triangle budget");
    }
}

std::vector<long> leaf_choices(const sign::TriangleTable& table, long size, long independence, long edges, long triangles, long zeros, long leaves,
                               const std::pair<long, long>* profile) {
    std::vector<long> choices;
    const long core = size - zeros - leaves;
    for (long pairs = 0; pairs <= leaves / 2; pairs++) {
        const long core_edges = edges - leaves + pairs;
        const long core_alpha = independence - zeros - pairs;
        if (!(0 <= core_edges && core_edges <= comb(core, 2)) || core_alpha < 0) continue;
        if (core) {
            std::optional<long> lower = table.lower_get(core, core_alpha, core_edges);
            if (!lower || *lower > triangles) continue;
        }
        const long rest = std::max(0L, core - (leaves - 2 * pairs));
        const long rest_alpha = independence - zeros - leaves + pairs;
        if (rest_alpha < 0 || (rest && !rest_alpha)) continue;
        if (rest) {
            std::optional<long> lower = table.needed_edges(rest, rest_alpha, triangles);
            if (!lower || *lower > core_edges) continue;
        }
        if (profile && (zeros || pairs) && core >= 3 && core_alpha >= 2) {
            const long maximum = profile->first, wedges = profile->second;
            const long core_wedges = std::max(0L, wedges - (leaves - 2 * pairs) * (maximum - 1));
            std::vector<std::pair<long, long>> choices_deg;
            for (const auto& o : table.options(core, core_alpha, core_edges, triangles))
                if (o[0] <= maximum) choices_deg.push_back({o[0], o[2]});
            std::optional<long> nonneighbor = sign::two_point_min(choices_deg, core, 2 * core_edges);
            if (!nonneighbor || *nonneighbor > (core - 2) * core_edges - 2 * core_wedges + 3 * triangles) continue;
        }
        choices.push_back(pairs);
    }
    return choices;
}

}  // namespace d4s::price
