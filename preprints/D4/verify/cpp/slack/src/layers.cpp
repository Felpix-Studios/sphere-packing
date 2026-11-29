// Ports of restricted_000.py, restricted_slabs.py, marked_layers.py, changed_witness.py (exact_row, evaluate), allocation.py,
// price_allocation.components, fund_joint.py, followup.py (paired_marks), contact_run.py and assemble_sign.py.
#include "layers.hpp"

#include <algorithm>
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <numeric>
#include <set>

#include "assemble.hpp"
#include "d4common.hpp"
#include "exact.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "sign_graph.hpp"
#include "util.hpp"

namespace d4s {

namespace typed = d4::typed;
namespace os = d4::os;

const Key3 NEAR_KEY = {0, 0, 0};
const Key3 MIXED_KEY = {0, 0, 1};

namespace {
bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }

Key3 key3_of(const js::Value& v, const char* error = "invalid key") {
    if (!v.is_array() || v.size() != 3) throw py::ValueError(error);
    Key3 k{};
    for (size_t i = 0; i < 3; i++) {
        if (!v.arr[i].is_int()) throw py::ValueError(error);
        k[i] = (int)v.arr[i].as_i64();
    }
    return k;
}

[[maybe_unused]] Pt3 pt_of(const js::Value& v) {
    if (!v.is_array() || v.size() != 3) throw py::ValueError("expected three coordinates");
    return {fr_of(v.arr[0]), fr_of(v.arr[1]), fr_of(v.arr[2])};
}

js::Value jqs(const std::vector<Q>& v) {
    js::Value a = js::Value::array();
    for (const Q& q : v) a.push(jq(q));
    return a;
}
}  // namespace

long comb_long(long n, long k) {
    if (k < 0 || k > n) return 0;
    long r = 1;
    for (long i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

js::Value dbracket_json(const std::vector<std::string>& v) {
    js::Value a = js::Value::array();
    for (const std::string& s : v) a.push(js::Value::str(s));
    return a;
}

// ---------------------------------------------------------------- allocation.allocate
std::map<Key3, std::array<Q, 3>> allocate(const std::vector<Q>& shares) {
    bool ok = shares.size() == 3;
    for (const Q& v : shares) ok = ok && Q(0) <= v && v <= Q(1);
    require_v(ok, "invalid pair shares");
    const Q &near = shares[0], &mixed = shares[1], &wide = shares[2];
    std::map<Key3, std::array<Q, 3>> factors;
    factors[KEYS[0]] = {near / Q(20), near / Q(20), near / Q(20)};
    factors[KEYS[1]] = {(Q(1) - near) / Q(3), mixed / Q(21), mixed / Q(21)};
    factors[KEYS[2]] = {(Q(1) - mixed) / Q(2), (Q(1) - mixed) / Q(2), wide / Q(22)};
    factors[KEYS[3]] = {Q(1) - wide, Q(1) - wide, Q(1) - wide};
    for (const Key2& pair : PAIRS) {
        Q credits(0);
        for (const Key3& key : KEYS)
            for (size_t e = 0; e < 3; e++)
                if (Key2{key[(size_t)EDGES[e][0]], key[(size_t)EDGES[e][1]]} == pair)
                    credits += Q(typed::triple_count({22, 3}, key[0], key[1], key[2])) * factors[key][e];
        require_v(credits == Q(typed::pair_count({22, 3}, pair[0], pair[1])), "inexact type incidence allocation");
    }
    return factors;
}

// ---------------------------------------------------------------- restricted_000.incidence
js::Value incidence() {
    // parts: nondecreasing 5-tuples over range(23) with sum 22 (combinations_with_replacement)
    long parts = 0, edges = -1, triangles = -1;
    std::array<long, 5> s{};
    for (s[0] = 0; s[0] < 23; s[0]++)
        for (s[1] = s[0]; s[1] < 23; s[1]++)
            for (s[2] = s[1]; s[2] < 23; s[2]++)
                for (s[3] = s[2]; s[3] < 23; s[3]++)
                    for (s[4] = s[3]; s[4] < 23; s[4]++) {
                        if (s[0] + s[1] + s[2] + s[3] + s[4] != 22) continue;
                        parts++;
                        long e = 0, t = 0;
                        for (int i = 0; i < 5; i++)
                            for (int j = i + 1; j < 5; j++) {
                                e += s[(size_t)i] * s[(size_t)j];
                                for (int k = j + 1; k < 5; k++) t += s[(size_t)i] * s[(size_t)j] * s[(size_t)k];
                            }
                        edges = std::max(edges, e);
                        triangles = std::max(triangles, t);
                    }
    long forced = comb_long(22, 3) - triangles;
    require_v(edges == 193 && triangles == 844 && forced == 696, "negative graph census did not reproduce");
    js::Value r = js::Value::object();
    r.set("near_count", jint(22));
    r.set("ambient_dimension", jint(4));
    r.set("negative_clique_max", jint(5));
    r.set("partitions", jint(parts));
    r.set("negative_edges_at_most", jint(edges));
    r.set("all_negative_triples_at_most", jint(triangles));
    r.set("qualified_000_at_least", jint(forced));
    return r;
}

// ---------------------------------------------------------------- cases of restricted_000.marked_cases, restricted_slabs.mixed_cases, marked_layers.cases_for
static std::vector<Case> masked_cases(Model& model, const Floors& floors, const Key3& key, const Domain& root, const std::array<Q, 3>& factors, size_t expect_corners) {
    std::vector<Case> cases;
    size_t corners = 0;
    for (unsigned mask = 0; mask < 8; mask++) {
        // product((False, True), repeat=3): axis 0 is the most significant digit
        bool zero[3] = {(mask & 4u) != 0, (mask & 2u) != 0, (mask & 1u) != 0};
        Case c;
        std::vector<int> low;
        for (size_t axis = 0; axis < 3; axis++) {
            c.domain.push_back(zero[axis] ? std::make_pair(root[axis].first, ZERO_TOP) : std::make_pair(ZERO_TOP, root[axis].second));
            (zero[axis] ? low : c.kept).push_back((int)axis);
        }
        c.corners = specialized(model, floors, key, low, c.domain, &factors);
        corners += c.corners.corners.size();
        cases.push_back(std::move(c));
    }
    require_v(cases.size() == 8 && corners == expect_corners, "incomplete marked masks or corners");
    return cases;
}

static Domain marked_root(Model& model, const Key3& key, bool strict_negative, const char* error, int zeroed) {
    Domain root = triple_domain(model, key);
    bool ok = root.size() == 3;
    for (const auto& band : root) ok = ok && band.first < Q(0) && Q(0) < ZERO_TOP && ZERO_TOP < band.second;
    (void)strict_negative;
    require_v(ok, error);
    for (int axis = 0; axis < zeroed; axis++) root[(size_t)axis].first = Q(0);
    return root;
}

std::unique_ptr<Prepared> prepare(const js::Value& old) {
    auto prep = std::make_unique<Prepared>();
    prep->model = load_model(22);
    prep->floors = read_floors();
    prep->weights = allocate(SHARES);
    for (const js::Value& row : old.at("proved").arr) prep->base[key3_of(row.at("key"))] = fr_of(row.at("joint_gain"));
    bool ok = prep->base.size() == 4;
    for (const auto& kv : prep->base) ok = ok && kv.second > Q(0);
    require_v(ok, "incomplete baseline floors");
    prep->tables = panels(*prep->model, prep->floors, false);
    Model& model = *prep->model;
    {   // restricted_000.marked_cases
        const std::array<Q, 3>& factors = prep->weights.at(NEAR_KEY);
        check_symmetry(model, NEAR_KEY);
        require_v(factors == std::array<Q, 3>{Q(1, 20), Q(1, 20), Q(1, 20)}, "marked permutation does not preserve exact shares");
        Domain root = marked_root(model, NEAR_KEY, true, "invalid marked edge domain", 1);
        prep->near_cases = masked_cases(model, prep->floors, NEAR_KEY, root, factors, 45);
    }
    {   // restricted_slabs.mixed_cases
        const std::array<Q, 3>& weights = prep->weights.at(MIXED_KEY);
        require_v(weights == std::array<Q, 3>{Q(0), Q(1, 23), Q(1, 23)}, "wrong 001 allocation on its unique marked 00 edge");
        Domain root = marked_root(model, MIXED_KEY, true, "wrong 001 closed angular roots", 1);
        prep->mixed_cases = masked_cases(model, prep->floors, MIXED_KEY, root, weights, 34);
    }
    prep->census = incidence();
    prep->counts[NEAR_KEY] = prep->census.at("qualified_000_at_least").as_i64();
    prep->counts[MIXED_KEY] = 3 * (comb_long(22, 2) - prep->census.at("negative_edges_at_most").as_i64());
    require_v(prep->counts.at(NEAR_KEY) == 696 && prep->counts.at(MIXED_KEY) == 114, "wrong marked multiplicities");
    return prep;
}

// ---------------------------------------------------------------- changed_witness: contact, verify_point, exact_row, evaluate
static std::array<Q, 3> contact_slacks(const Pt3& angles, const Pt3& radii) {
    std::array<Q, 3> s;
    for (size_t e = 0; e < 3; e++) {
        const Q &a = radii[(size_t)EDGES[e][0]], &b = radii[(size_t)EDGES[e][1]];
        s[e] = a * a + b * b - Q(2) * a * b * angles[e] - Q(4);
    }
    return s;
}

js::Value components(Model& model, const Floors& floors, const Key3& key, const Pt3& angles, const Pt3& radii) {
    py::Arb tri = triple_value(model, key, angles) - os::arb_from_fr(floors.triple.at(key));
    std::vector<Q> pairs;
    for (size_t e = 0; e < 3; e++) {
        const size_t first = (size_t)EDGES[e][0], second = (size_t)EDGES[e][1];
        Key2 pair = {key[first], key[second]};
        py::Arb value = pair_value(model, pair, {angles[e], radii[first], radii[second]}) - os::arb_from_fr(floors.pair.at(pair));
        pairs.push_back(d4s::endpoint(value, true));
    }
    Q constant = d4s::endpoint(tri, true);
    Q least = constant;
    for (const Q& p : pairs) {
        // min(pairs + [constant]): first minimum wins; only the value matters
        if (p < least) least = p;
    }
    require_v(least >= Q(0), "feasible tuple contradicts reproduced uniform floors");
    std::array<Q, 3> bases = allocate({Q(0), Q(0), Q(0)}).at(key);
    Q intercept = constant;
    {
        Q s(0);
        for (size_t i = 0; i < 3; i++) s += pairs[i] * bases[i];
        intercept = constant + s;
    }
    std::vector<Q> slopes;
    for (int index = 0; index < 3; index++) {
        std::vector<Q> shares;
        for (int axis = 0; axis < 3; axis++) shares.push_back(Q(axis == index ? 1 : 0));
        std::array<Q, 3> step = allocate(shares).at(key);
        Q s(0);
        for (size_t i = 0; i < 3; i++) s += pairs[i] * (step[i] - bases[i]);
        slopes.push_back(s);
    }
    js::Value r = js::Value::object();
    r.set("key", jkey(key));
    r.set("angles", jqs({angles[0], angles[1], angles[2]}));
    r.set("radii", jqs({radii[0], radii[1], radii[2]}));
    r.set("intercept", jq(intercept));
    r.set("slopes", jqs(slopes));
    r.set("pair_uppers", jqs(pairs));
    r.set("triple_upper", jq(constant));
    return r;
}

js::Value exact_row(Model& model, const Floors& floors, const Key3& key, const Pt3& angles, const Pt3& radii, const std::string& source) {
    // verify_point
    require_v(std::find(KEYS.begin(), KEYS.end(), key) != KEYS.end(), "wrong witness type or width");
    bool ok = true;
    for (size_t i = 0; i < 3; i++) ok = ok && model.lo(key[i]) <= radii[i] && radii[i] <= model.hi(key[i]);
    require_v(ok, "witness radius outside its typed domain");
    Q gram = determinant(angles);
    bool in_range = true;
    for (const Q& a : angles) in_range = in_range && Q(-1) <= a && a <= Q(1);
    require_v(in_range && gram >= Q(0), "witness Gram matrix not PSD");
    std::array<Q, 3> slack = contact_slacks(angles, radii);
    Q least = slack[0];
    for (const Q& s : slack)
        if (s < least) least = s;
    require_v(least >= Q(0), "witness violates shared-radii separation");
    js::Value r = components(model, floors, key, angles, radii);
    r.set("gram_determinant", jq(gram));
    r.set("contact_slacks", jqs({slack[0], slack[1], slack[2]}));
    r.set("source", js::Value::str(source));
    return r;
}

Q row_evaluate(const js::Value& row, const std::vector<Q>& shares) {
    const js::Value& slopes = row.at("slopes");
    if (slopes.size() != shares.size()) throw py::ValueError("zip() argument 2 is shorter than argument 1");
    Q s = fr_of(row.at("intercept"));
    Q sum(0);
    for (size_t i = 0; i < shares.size(); i++) sum += shares[i] * fr_of(slopes.arr[i]);
    return s + sum;
}

// ---------------------------------------------------------------- marked_layers
js::Value layer_counts() {
    js::Value info = incidence();
    const long population = info.at("near_count").as_i64();
    const long alpha = info.at("negative_clique_max").as_i64();
    const long edge_lower = comb_long(population, 2) - info.at("negative_edges_at_most").as_i64();
    long regular = (2 * edge_lower) / population, extra = (2 * edge_lower) % population;
    long wedges = (population - extra) * comb_long(regular, 2) + extra * comb_long(regular + 1, 2);
    std::vector<long> caps = {0};
    for (long independence = 1; independence <= alpha; independence++) {
        long cap = caps.back() + independence + 1;
        caps.push_back(cap - (cap * independence) % 2);
    }
    long triangles = population - caps.back();
    require_v(population == 22 && alpha == 5 && edge_lower == 38 && wedges == 96 && triangles == 4, "bad nested-mark incidence");
    js::Value r = js::Value::object();
    r.set("near", jint(population));
    r.set("independence_at_most", jint(alpha));
    r.set("nonnegative_edges_at_least", jint(edge_lower));
    r.set("nonnegative_wedges_at_least", jint(wedges));
    r.set("nonnegative_triangles_at_least", jint(triangles));
    js::Value c = js::Value::array();
    for (long x : caps) c.push(jint(x));
    r.set("triangle_free_caps_by_independence", c);
    r.set("triples_with_two_marks_at_least", jint((wedges + 2) / 3));
    return r;
}

js::Value layer_price(Prepared& prepared, const Q& paid) {
    Model& model = *prepared.model;
    const Q radius = model.lo(0);
    js::Value prices = js::Value::object();
    const std::vector<Q> shares = SHARES;
    for (int marked : {2, 3}) {
        Pt3 angles = {Q(1, 2), Q(1, 2), Q(marked == 3 ? 1 : -1, 2)};
        js::Value row = exact_row(model, prepared.floors, NEAR_KEY, angles, {radius, radius, radius}, "exact nested nonnegative mark contact");
        int nonneg = 0;
        for (const Q& a : angles) nonneg += a >= Q(0) ? 1 : 0;
        require_v(nonneg == marked, "wrong nonnegative witness domain");
        Q upper = row_evaluate(row, shares) - paid;
        require_v(upper > Q(0), "legal tuple contradicts the paid marked floor");
        row.set("upper_above_paid", jq(upper));
        prices.set(std::to_string(marked), row);
    }
    return prices;
}

std::vector<Case> cases_for(Prepared& prepared, int marked) {
    Model& model = *prepared.model;
    check_symmetry(model, NEAR_KEY);
    const std::array<Q, 3>& w = prepared.weights.at(NEAR_KEY);
    require_v((marked == 2 || marked == 3) && w == std::array<Q, 3>{Q(1, 20), Q(1, 20), Q(1, 20)}, "wrong nested marked domain or shares");
    Domain root = triple_domain(model, NEAR_KEY);
    bool ok = true;
    for (const auto& band : root) ok = ok && band.first < Q(0) && Q(0) < ZERO_TOP && ZERO_TOP < band.second;
    require_v(ok, "invalid old closed 000 box");
    for (int axis = 0; axis < marked; axis++) root[(size_t)axis].first = Q(0);
    return masked_cases(model, prepared.floors, NEAR_KEY, root, w, 45);
}

Q layer_credit(const js::Value& rows, const Q& paid) {
    std::map<int, Q> totals;
    for (const js::Value& row : rows.arr) {
        const js::Value& mk = row.at("marked");
        Q amount = fr_of(row.at("extra"));
        bool ok = mk.is_int() && (mk.as_i64() == 2 || mk.as_i64() == 3) && !totals.count((int)mk.as_i64());
        if (ok) {
            const js::Value& key = row.at("key");
            ok = key.is_array() && key.size() == 3 && key3_of(key) == NEAR_KEY && eq_str(row.at("status"), "PASS") && fr_of(row.at("paid")) == paid &&
                 fr_of(row.at("proof").at("joint_gain")) == paid + amount && amount > Q(0);
        }
        require_v(ok, "invalid or duplicate 000 layer debit");
        totals[(int)mk.as_i64()] = amount;
    }
    Q two = totals.count(2) ? totals[2] : Q(0), three = totals.count(3) ? totals[3] : Q(0);
    js::Value info = layer_counts();
    long triangles = info.at("nonnegative_triangles_at_least").as_i64(), wedges = info.at("nonnegative_wedges_at_least").as_i64();
    Q separate = Q((long)info.at("triples_with_two_marks_at_least").as_i64()) * two + Q((long)triangles) * (three - two > Q(0) ? three - two : Q(0));
    Q joined = three >= Q(3) * two ? Q((long)wedges) * two + Q((long)triangles) * (three - Q(3) * two) : Q(0);
    return joined > separate ? joined : separate;
}

// ---------------------------------------------------------------- fund_joint
std::map<Key3, Q> previous_bonuses(const Joint& joint) {
    std::map<Key3, Q> bonuses;
    for (const js::Value& row : joint.before.at("selected").arr) bonuses[key3_of(row.at("key"))] = fr_of(row.at("bonus"));
    bool ok = bonuses.size() == 2 && bonuses.count(NEAR_KEY) && bonuses.count(MIXED_KEY);
    for (const auto& kv : bonuses) ok = ok && kv.second > Q(0);
    require_v(ok, "missing a22 proof floors");
    return bonuses;
}

Q credit_22(const Joint& joint, const Prepared& prepared, const std::vector<js::Value>& rows) {
    std::map<Key3, Q> baseline = previous_bonuses(joint);
    Q credit(0);
    std::set<Key3> used;
    for (const js::Value& row : rows) {
        Key3 key = key3_of(row.at("key"), "double-counted or out-of-scope 22-near credit");
        require_v(prepared.counts.count(key) && !used.count(key) && eq_str(row.at("status"), "PASS"), "double-counted or out-of-scope 22-near credit");
        used.insert(key);
        Q bonus = fr_of(row.at("bonus"));
        require_v(bonus > baseline.at(key) && fr_of(row.at("base_floor")) == prepared.base.at(key) &&
                      fr_of(row.at("proof").at("joint_gain")) == prepared.base.at(key) + bonus,
                  "unverified relative bonus");
        credit += Q(prepared.counts.at(key)) * (bonus - baseline.at(key));
    }
    return credit;
}

Tables tables22(const Joint& joint, Prepared& prepared, const js::Value& near_rows, const js::Value& mixed_rows, bool replay) {
    Model& model = *prepared.model;
    const js::Value& original = joint.before.at("slabs");
    Tables tables = prepared.tables;
    tables = overlay(tables, load_extras(model, prepared.floors, original, false, old_config((long)original.size())));
    tables = overlay(tables, load_extras(model, prepared.floors, near_rows, replay, near_config((long)near_rows.size())));
    if (mixed_rows.size()) tables = overlay(tables, load_extras(model, prepared.floors, mixed_rows, replay, mixed_config(model)));
    return tables;
}

// ---------------------------------------------------------------- followup.paired_marks
js::Value paired_marks(const Q& near, const Q& mixed, const js::Value& rows, const Q& paid) {
    require_v(near > Q(0) && mixed > Q(0), "wrong previously paid marks");
    Q separate = layer_credit(rows, paid);
    std::map<int, Q> amounts;
    for (const js::Value& row : rows.arr) amounts[(int)row.at("marked").as_i64()] = fr_of(row.at("extra"));
    require_v(amounts.size() == 2 && amounts.count(2) && amounts.count(3) && amounts[3] >= Q(3) * amounts[2], "wrong nested floors for joint sum");
    js::Value info = layer_counts();
    const long size = info.at("near").as_i64(), alpha = info.at("independence_at_most").as_i64();
    require_v(size == 22 && alpha == 5, "wrong signed-graph population");
    // denominators: lcm of the four weights' denominators
    fmpz_t den;
    fmpz_init_set_ui(den, 1);
    for (const Q* q : std::initializer_list<const Q*>{&near, &mixed, &amounts[2], &amounts[3]}) fmpz_lcm(den, den, fmpq_denref(q->v));
    Q denom = Q::from_fmpz(den);
    fmpz_clear(den);
    Q scaled[4] = {near * denom, Q(3) * mixed * denom, amounts[2] * denom, (amounts[3] - Q(3) * amounts[2]) * denom};
    bool ok = true;
    for (const Q& v : scaled) ok = ok && v.is_integer() && v >= Q(0);
    require_v(ok, "nonintegral signed-count weight");
    const Q &one = scaled[0], &mixed_edge = scaled[1], &wedge = scaled[2], &triangle = scaled[3];
    auto balanced_sum = [](const std::vector<long>& values, long degree_sum, long width) {
        long regular = degree_sum / width, extra = degree_sum % width;
        return (width - extra) * values[(size_t)regular] + (extra ? extra * values[(size_t)regular + 1] : 0);
    };
    std::vector<long> comb2(size + 1);
    for (long part = 0; part <= size; part++) comb2[(size_t)part] = comb_long(part, 2);
    std::vector<long> co_edges, wedges;
    for (long degree = 0; degree < size; degree++) {
        co_edges.push_back(balanced_sum(comb2, size - 1 - degree, alpha - 1));
        wedges.push_back(comb_long(degree, 2));
    }
    bool convex = true;
    for (size_t i = 0; i + 2 < co_edges.size(); i++) convex = convex && co_edges[i] + co_edges[i + 2] >= 2 * co_edges[i + 1];
    require_v(convex, "nonneighbor degree function not convex");
    const long total_triples = comb_long(size, 3);
    bool have = false;
    Q best_level;
    long best_e = 0, best_w = 0, best_t = 0, best_o = 0;
    long visited = 0, feasible = 0;
    for (long edges = 38; edges <= comb_long(size, 2); edges++) {
        long min_wedges = balanced_sum(wedges, 2 * edges, size);
        long min_co_edges = balanced_sum(co_edges, 2 * edges, size);
        long tri_from_delete = std::max(4L, (8 * size - 2 * edges + 18) >= 0 ? (8 * size - 2 * edges + 18) / 19 : -((-(8 * size - 2 * edges + 18) + 18) / 19));
        for (long wedge_count = min_wedges; wedge_count <= (size - 2) * edges; wedge_count++) {
            visited++;
            long num = min_co_edges - (size - 2) * edges + 2 * wedge_count + 2;
            long fl = num >= 0 ? num / 3 : -((-num + 2) / 3);   // floor division
            long triangle_lower = std::max(tri_from_delete, fl);
            long one_lower = std::max(696L, (size - 2) * edges - wedge_count + triangle_lower);
            if (triangle_lower > wedge_count / 3 || one_lower > total_triples) continue;
            feasible++;
            Q level = Q(one_lower - 696) * one + Q(edges - 38) * mixed_edge + Q(wedge_count) * wedge + Q(triangle_lower) * triangle;
            // min of (level, edges, wedge_count, triangle_lower, one_lower) tuples
            bool better = !have;
            if (have) {
                if (level != best_level) better = level < best_level;
                else if (edges != best_e) better = edges < best_e;
                else if (wedge_count != best_w) better = wedge_count < best_w;
                else if (triangle_lower != best_t) better = triangle_lower < best_t;
                else better = one_lower < best_o;
            }
            if (better) {
                have = true;
                best_level = level;
                best_e = edges;
                best_w = wedge_count;
                best_t = triangle_lower;
                best_o = one_lower;
            }
        }
    }
    require_v(have && feasible > 0 && feasible <= visited, "empty joint sign count");
    Q bound = best_level / denom;
    require_v(bound >= separate, "joint count regresses below independent incidence");
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("above_existing_credit", jq(bound));
    r.set("separate_count_credit", jq(separate));
    r.set("states", jint(visited));
    r.set("relaxed_states", jint(feasible));
    r.set("minimizing_relaxed_row", jlist({(int)best_e, (int)best_w, (int)best_t, (int)best_o}));
    js::Value ce = js::Value::array();
    for (long x : co_edges) ce.push(jint(x));
    r.set("co_edge_min_by_degree", ce);
    r.set("paid_marked_000", jq(near));
    r.set("paid_marked_001", jq(mixed));
    return r;
}

// ---------------------------------------------------------------- contact_run.existing and assemble_update
js::Value checked(const std::string& name, const std::string& filename);   // changed_witness.checked (passage.cpp)

Existing existing() {
    Existing e;
    e.stage = checked("joint-5669/contact-next-1", "result.json");
    e.author = checked("joint-5669/replay-1", "result.json");
    js::Value coordinator = checked("joint-5669/coord-full", "result.json");
    require_v(eq_str(e.stage.at("status"), "LOCAL PASS") && eq_str(e.author.at("status"), "PASS") && js::equal(coordinator, e.author) &&
                  js::equal(e.stage.at("global"), e.author.at("global")),
              "5669 evidence not matched");
    e.proofs = e.author.at("a22");
    bool ok = js::equal(e.proofs, e.stage.at("a22_proofs")) && e.proofs.size() == 2;
    if (ok) ok = key3_of(e.proofs.arr[0].at("key")) == MIXED_KEY && key3_of(e.proofs.arr[1].at("key")) == NEAR_KEY;
    require_v(ok, "wrong 5669 selected proof set");
    return e;
}

js::Value assemble_update(const Joint& joint, const Prepared& prepared, const js::Value& author, const js::Value& proofs, const js::Value& improved,
                          const Q& layers_credit) {
    require_v(key3_of(improved.at("key")) == MIXED_KEY && eq_str(improved.at("status"), "PASS"), "missing verified replacement debit");
    require_v(Q(0) <= layers_credit && layers_credit <= Q(1, 10000), "bad 000 layer credit");
    const js::Value& previous = author.at("global");
    Q new22 = credit_22(joint, prepared, {improved, proofs.arr.at(1)}) + layers_credit;
    Q added = (fr_of(improved.at("bonus")) - fr_of(proofs.arr.at(0).at("bonus"))) * Q(prepared.counts.at(MIXED_KEY)) + layers_credit;
    require_v(added > Q(0) && new22 == fr_of(previous.at("credit22")) + added, "001 bonus not strictly and singly credited");
    Evaluation nw = joint.evaluate(new22, fr_of(previous.at("credit23")));
    Q old_level = fr_of(previous.at("assembly").at("L")), new_level = nw.assembly.L;
    require_v(new_level < old_level && nw.M27_a23 == fr_of(previous.at("M27_a23")), "no strict joint improvement");
    py::Arb old_density = density(old_level), new_density = density(new_level);
    require_v(old_density > new_density, "no outward strict density improvement");
    js::Value r = js::Value::object();
    r.set("global", evaluation_json(nw));
    r.set("old_density_interval", dbracket_json(decimal_bracket(old_density, 30)));
    r.set("new_density_interval", dbracket_json(decimal_bracket(new_density, 30)));
    r.set("step_gain_interval", dbracket_json(decimal_bracket(old_density - new_density, 30)));
    r.set("added22", jq(added));
    return r;
}

// ---------------------------------------------------------------- assemble_sign
SignContext parent_context() {
    SignContext c;
    Existing ex = existing();
    c.author = ex.author;
    c.proofs = ex.proofs;
    c.parent = checked("contact-5691/after-replay-3", "result.json");
    js::Value selection = checked("contact-5691/after-3", "result.json");
    js::Value base = checked("contact-5691/full-1", "result.json");
    bool ok = js::equal(c.parent.at("status"), base.at("status")) && eq_str(base.at("status"), "PASS") && eq_str(selection.at("status"), "LOCAL PASS");
    for (const char* key : {"anchor_001", "layers", "slabs", "tally", "global", "new_density_interval"}) ok = ok && js::equal(c.parent.at(key), selection.at(key));
    require_v(ok, "parent selection/replay mismatch");
    c.joint = std::make_unique<Joint>();
    c.prepared = prepare(c.joint->old);
    Q paid_one = fr_of(c.proofs.arr.at(1).at("bonus"));
    c.paid_total = fr_of(c.proofs.arr.at(1).at("base_floor")) + paid_one;
    Q paid_mixed = fr_of(c.parent.at("anchor_001").at("bonus"));
    js::Value previous = paired_marks(paid_one, paid_mixed, c.parent.at("layers"), c.paid_total);
    require_v(js::equal(previous, c.parent.at("tally")), "parent tally did not reproduce");
    const js::Value& anchored = c.parent.at("anchor_001").at("marked");
    js::Value intermediate = assemble_update(*c.joint, *c.prepared, c.author, c.proofs, anchored, fr_of(previous.at("above_existing_credit")));
    require_v(js::equal(intermediate.at("global"), c.parent.at("global")), "parent exact global calculation changed");
    return c;
}

js::Value sign_passage(SignContext& context, const js::Value& layers, bool enhanced, long edge_floor, const std::map<long, std::pair<long, long>>* profile) {
    Q paid_one = fr_of(context.proofs.arr.at(1).at("bonus"));
    Q paid_mixed = fr_of(context.parent.at("anchor_001").at("bonus"));
    std::map<int, Q> amounts;
    for (const js::Value& row : layers.arr) {
        const js::Value& rank = row.at("marked");
        const js::Value& proof = row.at("proof");
        bool exact_types = true;
        for (const js::Value* v : {&row.at("extra"), &row.at("paid"), &proof.at("joint_gain")}) exact_types = exact_types && v->is_str();
        require_v(key3_of(row.at("key")) == NEAR_KEY && exact_types && eq_str(proof.at("status"), "PASS") && proof.at("multiplicity").is_int() &&
                      proof.at("multiplicity").as_i64() == 1540,
                  "inexact or incomplete 000 proof");
        Q amount = fr_of(row.at("extra"));
        bool ok = rank.is_int() && (rank.as_i64() == 2 || rank.as_i64() == 3) && !amounts.count((int)rank.as_i64()) && eq_str(row.at("status"), "PASS") &&
                  fr_of(row.at("paid")) == context.paid_total && fr_of(proof.at("joint_gain")) == context.paid_total + amount;
        require_v(ok, "invalid or duplicated nested floor");
        amounts[(int)rank.as_i64()] = amount;
    }
    require_v(amounts.size() == 2 && amounts.count(2) && amounts.count(3), "missing one nested floor");
    sign::TriangleTable table;
    js::Value cover;
    if (enhanced) cover = sign::cover_certificate();
    sign::Tally tally = sign::exact_tally(paid_one, paid_mixed, amounts[2], amounts[3], table, enhanced ? &cover : nullptr, edge_floor, profile);
    if (js::equal(layers, context.parent.at("layers")))
        require_v(tally.incumbent_credit == fr_of(context.parent.at("tally").at("above_existing_credit")), "old graph price changed");
    js::Value updated = assemble_update(*context.joint, *context.prepared, context.author, context.proofs, context.parent.at("anchor_001").at("marked"), tally.credit);
    const js::Value &old = context.parent.at("global"), &nw = updated.at("global");
    Q new_level = fr_of(nw.at("assembly").at("L"));
    require_v(fr_of(nw.at("M27_a23")) == fr_of(old.at("M27_a23")) && fr_of(nw.at("credit23")) == fr_of(old.at("credit23")) &&
                  new_level < fr_of(old.at("assembly").at("L")),
              "not an exact improvement against all branches");
    py::Arb old_density = density(fr_of(old.at("assembly").at("L"))), new_density = density(new_level);
    require_v(old_density > new_density, "outward old/new separation did not close");
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("tally", tally.json);
    for (size_t i = 0; i < updated.keys.size(); i++) r.set(updated.keys[i], updated.vals[i]);
    r.set("parent_density_interval", dbracket_json(decimal_bracket(old_density, 30)));
    r.set("gain_vs_5691", dbracket_json(decimal_bracket(old_density - new_density, 30)));
    return r;
}

}  // namespace d4s
