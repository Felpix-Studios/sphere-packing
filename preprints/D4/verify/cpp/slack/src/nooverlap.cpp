// Port of schur/residual-5555/no_overlap.py (specialized, check_symmetry, prove), the matched-polynomial corners of the
// typed triple checks.
#include <algorithm>
#include <cmath>
#include <limits>

#include "assemble.hpp"
#include "d4common.hpp"
#include "exact.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "stage_model.hpp"

namespace d4s {

namespace typed = d4::typed;
namespace os = d4::os;

js::Value jq(const Q& q) { return js::Value::str(q.str()); }
js::Value jint(long long x) { return js::Value::integer(x); }
js::Value jlist(const std::vector<int>& v) {
    js::Value a = js::Value::array();
    for (int x : v) a.push(js::Value::integer(x));
    return a;
}
js::Value jkey(const Key3& k) { return jlist({k[0], k[1], k[2]}); }
js::Value jkey(const Key2& k) { return jlist({k[0], k[1]}); }
js::Value jpair(const Q& a, const Q& b) {
    js::Value v = js::Value::array();
    v.push(jq(a));
    v.push(jq(b));
    return v;
}
js::Value jdomain(const Domain& d) {
    js::Value v = js::Value::array();
    for (const auto& p : d) v.push(jpair(p.first, p.second));
    return v;
}

CornerSet specialized(Model& model, const Floors& floors, const Key3& key, const std::vector<int>& no_overlap_in, const Domain& domain,
                      const std::array<Q, 3>* factors_in, const Domain* radii_in) {
    exact::Tensor3 vals = model.ec().R_tensor(key);
    bool lam_ok = true;
    for (const Q& w : model.L.lam) lam_ok = lam_ok && w >= Q(0);
    require_v(Q(0) <= ZERO_TOP && ZERO_TOP <= Q(1, 3) && lam_ok, "no-overlap or convexity condition is missing");
    std::array<Q, 3> factors = factors_in ? *factors_in : std::array<Q, 3>{Q(1, PAIR_SHARE), Q(1, PAIR_SHARE), Q(1, PAIR_SHARE)};
    require_v(std::all_of(factors.begin(), factors.end(), [](const Q& v) { return Q(0) <= v && v <= Q(1); }), "invalid corner weights");
    std::vector<int> no_overlap;
    for (int axis : no_overlap_in)
        if (factors[(size_t)axis] > Q(0)) no_overlap.push_back(axis);
    std::vector<int> included;   // sorted set of vertices
    for (int axis : no_overlap)
        for (int vertex : EDGES[(size_t)axis])
            if (std::find(included.begin(), included.end(), vertex) == included.end()) included.push_back(vertex);
    std::sort(included.begin(), included.end());
    CornerSet out;
    if (included.empty()) {
        out.side = (size_t)vals.n;
        out.corners.push_back({js::Value::array(), root_tensor_up(vals, domain)});
        return out;
    }
    std::vector<typed::PairTensor> polys;   // in the order of no_overlap
    for (int axis : no_overlap) {
        const Key2& e = EDGES[(size_t)axis];
        polys.push_back(model.pair_tensor({key[(size_t)e[0]], key[(size_t)e[1]]}));
    }
    require_v(model.q() == 2 && model.M() == 25, "only the original bilinear typed pairs are covered");
    int degree = vals.n - 1;
    for (const auto& t : polys) degree = std::max(degree, t.na - 1);
    exact::Tensor3 padded(degree + 1);
    for (auto& x : padded.a) x = Q(0);
    for (int i = 0; i < vals.n; i++)
        for (int j = 0; j < vals.n; j++)
            for (int k = 0; k < vals.n; k++) padded.at(i, j, k) = vals.at(i, j, k);
    std::vector<double> root = root_tensor_up(padded, domain);
    const size_t side = (size_t)degree + 1;
    const bool explicit_radii = radii_in != nullptr;
    Domain radii;
    if (radii_in) radii = *radii_in;
    else
        for (int index : key) radii.push_back({model.lo(index), model.hi(index)});
    bool ok = radii.size() == 3;
    for (size_t v = 0; ok && v < 3; v++) ok = model.lo(key[v]) <= radii[v].first && radii[v].first < radii[v].second && radii[v].second <= model.hi(key[v]);
    require_v(ok, "invalid shared radial panels");
    Q caps[3][2], features[3][2];
    for (size_t vertex = 0; vertex < 3; vertex++) {
        const int index = key[vertex];
        for (size_t ep = 0; ep < 2; ep++) {
            const Q& radius = ep ? radii[vertex].second : radii[vertex].first;
            if (radius == model.hi(index)) caps[vertex][ep] = Q(0);
            else
                caps[vertex][ep] = d4s::endpoint(os::arb_from_fr(model.lam(index) / Q(24)) * (os::S_arb(radius) - os::S_arb(model.hi(index))), true);
            features[vertex][ep] = typed::tvar(model.lo(index), model.hi(index), radius);
        }
    }
    std::map<std::array<int, 3>, std::vector<double>> terms;   // (axis, lower, upper) -> vector along the axis
    for (size_t ai = 0; ai < no_overlap.size(); ai++) {
        const int axis = no_overlap[ai];
        const typed::PairTensor& tensor = polys[ai];
        const size_t first = (size_t)EDGES[(size_t)axis][0], second = (size_t)EDGES[(size_t)axis][1];
        Key2 pair = {key[first], key[second]};
        require_v(domain[(size_t)axis].second <= ZERO_TOP, "zero-overlap polynomial on an overlap panel");
        for (int lower = 0; lower < 2; lower++)
            for (int upper = 0; upper < 2; upper++) {
                const Q& ff = features[first][lower];
                const Q& fs = features[second][upper];
                std::vector<Q> coeff;
                for (int a = 0; a < tensor.na; a++) {
                    Q sum(0);
                    for (int rd = 0; rd < 2; rd++)
                        for (int re = 0; re < 2; re++) sum += tensor.at(a, rd, re) * ff.pow(rd) * fs.pow(re);
                    coeff.push_back(sum);
                }
                while ((int)coeff.size() < degree + 1) coeff.push_back(Q(0));
                coeff[0] += model.pair_old(pair) + floors.pair.at(pair) + caps[first][lower] + caps[second][upper];
                std::vector<Q> bern = os::poly_reparam_bernstein(coeff, domain[(size_t)axis].first, domain[(size_t)axis].second);
                std::vector<double> vec;
                for (const Q& v : bern) vec.push_back(typed::float_up(v * factors[(size_t)axis]));
                terms[{axis, lower, upper}] = vec;
            }
    }
    // product((0, 1), repeat=len(corners)) over the sorted included vertices
    const size_t nc = included.size();
    for (unsigned mask = 0; mask < (1u << nc); mask++) {
        int flag_of[3] = {0, 0, 0};
        for (size_t c = 0; c < nc; c++) flag_of[included[c]] = (int)((mask >> (nc - 1 - c)) & 1u);
        std::vector<double> rounded = root;
        for (int axis : no_overlap) {
            const int fv = EDGES[(size_t)axis][0], sv = EDGES[(size_t)axis][1];
            const std::vector<double>& term = terms.at({axis, flag_of[fv], flag_of[sv]});
            for (size_t i = 0; i < side; i++)
                for (size_t j = 0; j < side; j++)
                    for (size_t k = 0; k < side; k++) {
                        size_t idx[3] = {i, j, k};
                        double& r = rounded[(i * side + j) * side + k];
                        r = std::nextafter(r + term[idx[axis]], std::numeric_limits<double>::infinity());
                    }
        }
        js::Value label = js::Value::array();
        for (size_t c = 0; c < nc; c++) {
            js::Value item = js::Value::array();
            item.push(jint(included[c]));
            if (explicit_radii) {
                const int flag = flag_of[included[c]];
                item.push(jq(flag ? radii[(size_t)included[c]].second : radii[(size_t)included[c]].first));
            } else {
                item.push(jint(flag_of[included[c]]));
            }
            label.push(item);
        }
        out.corners.push_back({label, std::move(rounded)});
    }
    out.side = side;
    return out;
}

void check_symmetry(Model& model, const Key3& key) {
    if (!(key == Key3{0, 0, 0} || key == Key3{1, 1, 1})) return;
    exact::Tensor3 t = model.ec().R_tensor(key);
    bool ok = true;
    for (int i = 0; i < t.n; i++)
        for (int j = 0; j < t.n; j++)
            for (int k = 0; k < t.n; k++) ok = ok && t.at(i, j, k) == t.at(j, i, k) && t.at(i, j, k) == t.at(i, k, j);
    typed::PairTensor pair = model.pair_tensor({key[0], key[1]});
    for (int a = 0; a < pair.na; a++) ok = ok && pair.at(a, 0, 1) == pair.at(a, 1, 0);
    require_v(ok, "symmetry shortcut is not valid");
}

js::Value prove(Model& model, const Floors& floors, const Key3& key, const Tables& tables, const Q& gain, const std::vector<Case>& cases,
                std::vector<FailedBox>* failure, const std::array<Q, 3>* factors) {
    require_v(std::find(KEYS.begin(), KEYS.end(), key) != KEYS.end() && gain > Q(0) && gain <= Q::parse("0.001"), "invalid matched polynomial target");
    js::Value coverage = js::Value::array();
    long total_boxes = 0;
    for (const Case& c : cases) {
        LocalThreshold lt = local_threshold(model, floors, key, tables, gain, c.kept, factors);
        for (const auto& corner : c.corners.corners) {
            long boxes = run_t_checker(corner.second, c.corners.side, c.domain, lt.threshold, lt.on_box, 240000, failure);
            js::Value row = js::Value::object();
            row.set("retained_constant_edges", jlist(c.kept));
            row.set("radii_corner", corner.first);
            row.set("boxes", jint(boxes));
            coverage.push(row);
            total_boxes += boxes;
        }
    }
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("key", jkey(key));
    r.set("joint_gain", jq(gain));
    r.set("coverage", coverage);
    r.set("boxes", jint(total_boxes));
    r.set("multiplicity", jint(typed::triple_count({22, 3}, key[0], key[1], key[2])));
    return r;
}

}  // namespace d4s
