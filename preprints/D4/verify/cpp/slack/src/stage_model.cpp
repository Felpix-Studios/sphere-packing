// Shared parts of the stage processes of step 26. See stage_model.hpp.
#include "stage_model.hpp"

#include <algorithm>
#include <cmath>
#include <set>

#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include "assemble.hpp"
#include "d4common.hpp"
#include "exact.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "util.hpp"

namespace d4s {

namespace typed = d4::typed;

const std::array<Key2, 3> EDGES = {Key2{0, 1}, Key2{0, 2}, Key2{1, 2}};
const std::vector<Key3> KEYS = {Key3{0, 0, 0}, Key3{0, 0, 1}, Key3{0, 1, 1}, Key3{1, 1, 1}};
const std::vector<Key2> PAIRS = {Key2{0, 0}, Key2{0, 1}, Key2{1, 1}};
const std::vector<Q> CUTS = {Q(-1), Q(-1, 2), Q(-1, 4), Q(0), Q(1, 4), Q(3, 8), Q(15, 32), Q(63, 128), Q(255, 512)};
const Q ZERO_TOP(5, 16);

std::string key_str(const Key3& key) { return "(" + std::to_string(key[0]) + ", " + std::to_string(key[1]) + ", " + std::to_string(key[2]) + ")"; }
std::string key_str(const Key2& key) { return "(" + std::to_string(key[0]) + ", " + std::to_string(key[1]) + ")"; }

static tcheck::Counts g_counts;
tcheck::Counts& rounding_counts() { return g_counts; }

// ---------------------------------------------------------------- verify_margins.load_model
std::unique_ptr<Model> load_model(int count) {
    require_v(count == 22 || count == 23, "only the two verified typed counts are in scope");
    const Paths& P = paths();
    js::Value cert = read_relocated(pjoin(P.data, "families/G25w_a" + std::to_string(count) + "_0.cert.json"));
    d4::typed::Loaded L = d4::typed::load(cert);
    std::vector<long> ks;
    for (const js::Value& k : cert.at("ks").arr) ks.push_back((long)k.as_i64());
    auto model = std::make_unique<Model>(cert, std::move(L), ks);
    const Q near = d4::assemble::R_N(), compact = d4::assemble::R_1();
    require_v(js::equal(cert.at("M"), js::Value::integer(25)) && js::equal(cert.at("q"), js::Value::integer(2)) && model->L.ec.cls == std::vector<int>{0, 1} &&
                  model->L.ec.lo == std::vector<Q>{Q(2), near} && model->L.ec.hi == std::vector<Q>{near, compact},
              "unexpected typed model");
    return model;
}

// ---------------------------------------------------------------- correlate.read_floors
static Floors prove_floors(const js::Value& margins) {
    require_v(margins.is_array() && margins.size() == 7, "expected seven floor claims");
    auto model = load_model(22);
    Floors floors;
    std::set<std::pair<std::string, std::vector<int>>> seen;
    bool ok = true;
    size_t distinct = 0;
    std::map<std::pair<std::string, std::vector<int>>, Q> keyed;
    std::map<std::pair<std::string, std::vector<int>>, Pt3> points;
    for (const js::Value& row : margins.arr) {
        require_v(row.is_object() && row.keys.size()==4, "unexpected uniform claim fields or domain override");
        std::vector<int> key;
        require_v(row.at("key").is_array() && row.at("point").is_array() && row.at("point").size()==3 && row.at("lower").is_str(), "invalid uniform claim");
        for (const js::Value& v : row.at("key").arr) {
            require_v(v.is_int() && (v.as_i64()==0 || v.as_i64()==1), "invalid uniform type");
            key.push_back((int)v.as_i64());
        }
        std::pair<std::string, std::vector<int>> id{row.at("kind").as_str(), key};
        keyed[id] = fr_of(row.at("lower"));
        for (size_t axis=0; axis<3; ++axis) {
            const auto& coord = row.at("point").arr[axis];
            require_v(coord.is_str(), "invalid uniform reference coordinate");
            points[id][axis] = fr_of(coord);
        }
    }
    distinct = keyed.size();
    std::set<std::pair<std::string, std::vector<int>>> want;
    for (const Key2& k : {Key2{0, 0}, Key2{0, 1}, Key2{1, 1}}) want.insert({"pair", {k[0], k[1]}});
    for (const Key3& k : KEYS) want.insert({"triple", {k[0], k[1], k[2]}});
    for (const auto& kv : keyed) {
        if (!(kv.second > Q(0))) ok = false;
        seen.insert(kv.first);
    }
    require_v(distinct == margins.size() && margins.size() == 7 && ok && seen == want, "missing or duplicate typed floors");
    for (const auto& kv : keyed) {
        if (kv.first.first == "pair") {
            Key2 key{kv.first.second[0], kv.first.second[1]};
            verify_uniform_pair(*model, key, points.at(kv.first), kv.second);
            floors.pair[key] = kv.second;
        } else {
            Key3 key{kv.first.second[0], kv.first.second[1], kv.first.second[2]};
            verify_uniform_triple(*model, key, points.at(kv.first), kv.second);
            floors.triple[key] = kv.second;
        }
    }
    return floors;
}

Floors read_floors() {
    static const Floors proved = prove_floors(read_relocated(pjoin(paths().pkg, "data/uniform-a22.json")).at("claims"));
    return proved;
}

void uniform_controls() {
    paid_floor_control();
    auto claims=read_relocated(pjoin(paths().pkg,"data/uniform-a22.json")).at("claims");
    require_v(claims.is_array() && claims.size()==7,"invalid control fixture");
    for (int control=0; control<6; ++control) {
        auto bad=claims;
        if (control==0) bad.arr.pop_back();
        if (control==1) bad.arr[1]=bad.arr[0];
        if (control==2) bad.arr[0].at("key").arr[0]=js::Value::real(0.5);
        if (control==3) bad.arr[0].set("box",js::Value::array());
        if (control==4) bad.arr[0].set("lower",js::Value::str("1000000000"));
        if (control==5) bad.arr[0].set("kind",js::Value::str("triple"));
        try { prove_floors(bad); } catch (const py::ValueError&) { continue; }
        throw py::ValueError("invalid uniform control accepted: "+std::to_string(control));
    }
}

std::vector<std::pair<Q, Q>> triple_domain(Model& model, const Key3& key) {
    std::vector<std::pair<Q, Q>> domain;
    for (const Key2& e : EDGES) domain.push_back({Q(-1), typed::triple_dyadic_up(model.ec().amax(key[(size_t)e[0]], key[(size_t)e[1]]))});
    return domain;
}

// ---------------------------------------------------------------- witnesses.py
Q determinant(const Pt3& p) { return Q(1) + Q(2) * p[0] * p[1] * p[2] - p[0] * p[0] - p[1] * p[1] - p[2] * p[2]; }

Q evaluate3(const exact::Tensor3& t, const Pt3& point) {
    Q result(0);
    for (int i = t.n - 1; i >= 0; i--) {
        Q plane(0);
        for (int j = t.n - 1; j >= 0; j--) {
            Q row(0);
            for (int k = t.n - 1; k >= 0; k--) row = row * point[2] + t.at(i, j, k);
            plane = plane * point[1] + row;
        }
        result = result * point[0] + plane;
    }
    return result;
}

Q evaluate_pair(const typed::PairTensor& t, const Pt3& point) {
    Q result(0);
    for (int a = t.na - 1; a >= 0; a--) {
        Q plane(0);
        for (int i = t.q - 1; i >= 0; i--) {
            Q row(0);
            for (int j = t.q - 1; j >= 0; j--) row = row * point[2] + t.at(a, i, j);
            plane = plane * point[1] + row;
        }
        result = result * point[0] + plane;
    }
    return result;
}

py::Arb pair_value(Model& model, const Key2& key, const Pt3& point) {
    const Q &cosine = point[0], &radius = point[1], &other_radius = point[2];
    const int first = key[0], second = key[1];
    require_v(model.lo(first) <= radius && radius <= model.hi(first) && model.lo(second) <= other_radius && other_radius <= model.hi(second) &&
                  Q(-1) <= cosine && cosine <= typed::tau(radius, other_radius),
              "not a feasible typed pair witness");
    typed::PairTensor table = model.pair_tensor(key);
    Q terms = evaluate_pair(table, {cosine, typed::tvar(model.lo(first), model.hi(first), radius), typed::tvar(model.lo(second), model.hi(second), other_radius)});
    py::Arb overlap = cosine > Q(-1) ? exact::Pi_arb(radius / Q(2), other_radius / Q(2), cosine) : exact::arb_fr(Q(0));
    const Q Mm1(model.M() - 1);
    py::Arb r = overlap - exact::arb_fr(terms + model.pair_old(key));
    r = r - exact::arb_fr(model.lam(first) / Mm1) * (exact::S_arb(radius) - exact::S_arb(model.hi(first)));
    r = r - exact::arb_fr(model.lam(second) / Mm1) * (exact::S_arb(other_radius) - exact::S_arb(model.hi(second)));
    return r;
}

py::Arb triple_value(Model& model, const Key3& key, const Pt3& point) {
    const int first = key[0], second = key[1], third = key[2];
    const Q tops[3] = {model.ec().amax(first, second), model.ec().amax(first, third), model.ec().amax(second, third)};
    bool ok = true;
    for (int i = 0; i < 3; i++) ok = ok && Q(-1) <= point[(size_t)i] && point[(size_t)i] <= tops[i];
    require_v(ok && determinant(point) >= Q(0), "not a feasible typed triple witness");
    return exact::arb_fr(model.triple_old(key) - evaluate3(model.ec().R_tensor(key), point));
}

// ---------------------------------------------------------------- tensors
std::vector<double> root_tensor_up(const exact::Tensor3& tensor, const std::vector<std::pair<Q, Q>>& domain) {
    std::array<std::array<Q, 2>, 3> box = {std::array<Q, 2>{domain[0].first, domain[0].second}, std::array<Q, 2>{domain[1].first, domain[1].second},
                                            std::array<Q, 2>{domain[2].first, domain[2].second}};
    exact::Tensor3 root = typed::triple_bernstein_root(tensor, box);
    std::vector<double> out;
    out.reserve(root.a.size());
    for (const Q& q : root.a) out.push_back(typed::float_up(q));
    return out;
}

// ---------------------------------------------------------------- all_edges.local_threshold, run_t_checker
LocalThreshold local_threshold(Model& model, const Floors& floors, const Key3& key, const Tables& tables, const Q& gain, const std::vector<int>& kept,
                               const std::array<Q, 3>* factors_in) {
    double threshold = typed::float_down(model.triple_old(key) - floors.triple.at(key) - gain);
    std::array<Q, 3> factors = factors_in ? *factors_in : std::array<Q, 3>{Q(1, PAIR_SHARE), Q(1, PAIR_SHARE), Q(1, PAIR_SHARE)};
    require_v(std::all_of(factors.begin(), factors.end(), [](const Q& v) { return Q(0) <= v && v <= Q(1); }), "invalid fixed residual weights");
    std::vector<tcheck::FloorRow> rows;
    for (int axis = 0; axis < 3; axis++) {
        if (std::find(kept.begin(), kept.end(), axis) == kept.end()) continue;
        const Key2& e = EDGES[(size_t)axis];
        Key2 pair = {key[(size_t)e[0]], key[(size_t)e[1]]};
        const std::vector<Tri>& table = tables.at(pair);
        if (table.empty()) throw py::IndexError("list index out of range");
        auto dom = triple_domain(model, key);
        bool ok = table.front().lo == Q(-1) && table.back().hi == dom[(size_t)axis].second;
        for (size_t i = 0; ok && i + 1 < table.size(); i++) ok = table[i].hi == table[i + 1].lo;
        for (const Tri& row : table) ok = ok && row.extra >= Q(0) && row.lo < row.hi;
        std::vector<Q> edges;
        for (const Tri& row : table) edges.push_back(row.lo);
        edges.push_back(table.back().hi);
        for (const Q& v : edges) ok = ok && Q::from_double(v.to_double()) == v;
        require_v(ok, "incomplete angular floor table");
        tcheck::FloorRow row;
        row.axis = axis;
        for (const Tri& t : table) row.table.push_back({t.lo.to_double(), t.hi.to_double(), typed::float_down(t.extra * factors[(size_t)axis])});
        rows.push_back(row);
    }
    return {threshold, tcheck::make_on_box(threshold, rows)};
}

long run_t_checker(const std::vector<double>& tensor, size_t side, const std::vector<std::pair<Q, Q>>& domain, double threshold, const tcheck::OnBox& on_box,
                   long max_boxes, std::vector<FailedBox>* failed) {
    const Q grid(1 << 20);
    bool ok = true;
    for (const auto& band : domain) {
        Q a = band.first * grid, b = band.second * grid;
        ok = ok && Q(-1) <= band.first && band.first < band.second && band.second < Q(1) && a.is_integer() && b.is_integer();
    }
    require_v(ok, "unexpected sealed triple checker");
    for (double x : tensor)
        if (!std::isfinite(x)) throw py::ValueError("nonfinite correlated Bernstein tensor");
    std::array<std::array<double, 2>, 3> box{};
    for (size_t i = 0; i < 3; i++) box[i] = {domain[i].first.to_double(), domain[i].second.to_double()};
    tcheck::Result res = tcheck::check_upper(tensor, {(long)side, (long)side, (long)side}, box, threshold, "", max_boxes, 0x1p-26, 128, 24, &on_box,
                                             failed != nullptr, &g_counts);
    if (!res.ok) {
        if (failed) failed->push_back(res.failed_box);
        throw typed::Reject(res.reason);
    }
    require_v(res.nboxes >= 1 && res.nboxes <= max_boxes, "invalid correlated coverage");
    return res.nboxes;
}

// ---------------------------------------------------------------- correlate.prove_pair_band
js::Value prove_pair_band(Model& model, const Key2& key, const Q& low, const Q& high, const Q& floor_value, long max_boxes) {
    require_v(model.L.beta.count(key) && floor_value > Q(0) && floor_value < Q::parse("0.001") && Q(-1) <= low && low < high &&
                  high <= typed::triple_dyadic_up(model.ec().amax(key[0], key[1])),
              "invalid typed pair band or floor");
    Q amax = model.ec().amax(key[0], key[1]);
    if (amax <= low) {
        require_v(amax < low, "degenerate nonempty contact slab");
        js::Value r = js::Value::object();
        r.set("boxes", js::Value::integer(0));
        r.set("empty", js::Value::boolean(true));
        return r;
    }
    typed::PairRegion region;
    region.angle_low = low;
    region.has_high = true;
    region.high_is_min = true;
    region.angle_high = high;
    d4::typed::PairResult pr =
        typed::pair_check(model.ec(), model.L.AR, model.ks, model.q(), model.L.lam, model.M(), key, model.pair_old(key) + floor_value, max_boxes, 96, &region);
    js::Value report = js::Value::object();
    report.set("boxes", js::Value::integer(pr.boxes));
    report.set("closed", js::Value::integer(pr.closed));
    report.set("grad_closed", js::Value::integer(pr.grad_closed));
    report.set("dropped", js::Value::integer(pr.dropped));
    report.set("arb_calls", js::Value::integer(pr.arb_calls));
    report.set("worst_margin", js::Value::real(pr.worst_margin));
    saved_pair_floor(report, true);
    require_v(pr.boxes >= 1 && pr.boxes <= max_boxes, "invalid typed pair slab coverage");
    return report;
}

// ---------------------------------------------------------------- all_edges.read_panel_table
static bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }

static Key2 key_of(const js::Value& v, const char* error) {
    if (!v.is_array() || v.size() != 2) throw py::ValueError(error);
    Key2 k{};
    for (size_t i = 0; i < 2; i++) {
        if (!v.arr[i].is_int()) throw py::ValueError(error);
        k[i] = (int)v.arr[i].as_i64();
    }
    return k;
}

Tables read_panel_table(Model& model, const Floors& floors, const std::string& source_in, bool replay) {
    const Paths& P = paths();
    std::string source = util::resolve(source_in);
    require_v(relative_to_ok(source, pjoin(P.schur, "residual-5555")) && util::basename(source) == "panels.json", "wrong angular panel receipt path");
    js::Value receipt = read_relocated(source), job = read_relocated(util::join(util::parent(source), "job.json"));
    require_v(js::equal(receipt.at("status"), job.at("status")) && eq_str(job.at("status"), "PASS") && js::equal(job.at("child_returncode"), js::Value::integer(0)) &&
                  js::equal(job.at("unresolved_pids"), js::Value::array()),
              "unverified angular panel input");
    std::set<std::pair<Key2, std::pair<Q, Q>>> expected;
    for (const Key2& key : PAIRS) {
        std::vector<Q> ends(CUTS.begin() + 1, CUTS.end());
        ends.push_back(typed::triple_dyadic_up(model.ec().amax(key[0], key[1])));
        for (size_t i = 0; i < CUTS.size(); i++) expected.insert({key, {CUTS[i], ends[i]}});
    }
    const js::Value& rows = receipt.at("panels");
    require_v(rows.size() == expected.size(), "wrong angular panel count");
    Tables tables;
    for (const Key2& key : PAIRS) tables[key] = {};
    for (const js::Value& row : rows.arr) {
        const js::Value& jk = row.at("key");
        Key2 key = key_of(jk, "unknown or duplicate angular cell");
        if (!row.at("band").is_array() || row.at("band").size() != 2) throw py::ValueError("band");
        Q lo = fr_of(row.at("band").arr[0]), hi = fr_of(row.at("band").arr[1]);
        auto cell = std::make_pair(key, std::make_pair(lo, hi));
        require_v(expected.count(cell) > 0, "unknown or duplicate angular cell");
        expected.erase(cell);
        Q extra = fr_of(row.at("extra"));
        const js::Value& status = row.at("status");
        if (eq_str(status, "reused uniform")) {
            require_v(extra == Q(0) && row.at("coverage").is_null(), "unproved supplemental floor");
        } else {
            const js::Value& cov = row.at("coverage");
            if (!(eq_str(status, "PASS") && extra > Q(0))) throw py::ValueError("invalid angular cell proof");
            if (cov.is_null()) throw py::TypeError("'NoneType' object is not subscriptable");
            const js::Value& boxes = cov.at("boxes");
            require_v(boxes.is_int() && boxes.as_i64() >= 1 && boxes.as_i64() <= 96000, "invalid angular cell proof");
            saved_pair_floor(cov, true);
            if (replay)
                require_v(js::equal(prove_pair_band(model, key, lo, hi, floors.pair.at(key) + extra, 96000), cov), "saved angular cell failed to reproduce");
        }
        tables[key].push_back({lo, hi, extra});
    }
    for (auto& kv : tables)
        std::sort(kv.second.begin(), kv.second.end(), [](const Tri& a, const Tri& b) {
            if (a.lo != b.lo) return a.lo < b.lo;
            if (a.hi != b.hi) return a.hi < b.hi;
            return a.extra < b.extra;
        });
    return tables;
}

// ---------------------------------------------------------------- refine_panels
std::vector<std::tuple<Key2, Q, Q>> panel_domains(Model& model, const CutConfig& config) {
    std::vector<std::tuple<Key2, Q, Q>> out;
    for (const Key2& key : PAIRS) {
        Q top = typed::triple_dyadic_up(model.ec().amax(key[0], key[1]));
        auto it = config.find(key);
        if (it == config.end()) continue;
        for (const std::vector<std::string>& batch : it->second) {
            std::vector<Q> cuts;
            for (const std::string& c : batch) cuts.push_back(c == "top" ? top : Q::parse(c));
            for (size_t i = 0; i + 1 < cuts.size(); i++) {
                const Q &lo = cuts[i], &hi = cuts[i + 1];
                require_v(Q(-1) <= lo && lo < hi && hi <= top && Q::from_double(lo.to_double()) == lo && Q::from_double(hi.to_double()) == hi, "invalid extra panel cut");
            }
            for (size_t i = 0; i + 1 < cuts.size(); i++) out.push_back({key, cuts[i], cuts[i + 1]});
        }
    }
    return out;
}

Tables overlay(const Tables& tables, const Tables& supplements) {
    Tables merged;
    for (const auto& kv : tables) {
        const std::vector<Tri>& old = kv.second;
        std::vector<Tri> pieces = old;
        auto sit = supplements.find(kv.first);
        if (sit == supplements.end()) throw py::KeyError(key_str(kv.first));
        pieces.insert(pieces.end(), sit->second.begin(), sit->second.end());
        std::vector<Q> cuts;
        for (const Tri& t : pieces) {
            cuts.push_back(t.lo);
            cuts.push_back(t.hi);
        }
        std::sort(cuts.begin(), cuts.end());
        cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());
        require_v(cuts.front() == old.front().lo && cuts.back() == old.back().hi, "extra panel changes angle domain");
        std::vector<Tri> out;
        for (size_t i = 0; i + 1 < cuts.size(); i++) {
            bool any = false;
            Q best(0);
            for (const Tri& t : pieces)
                if (t.lo <= cuts[i] && cuts[i + 1] <= t.hi) {
                    if (!any || t.extra > best) best = t.extra;
                    any = true;
                }
            if (!any) throw py::ValueError("max() arg is an empty sequence");
            out.push_back({cuts[i], cuts[i + 1], best});
        }
        merged[kv.first] = out;
    }
    return merged;
}

Tables load_extras(Model& model, const Floors& floors, const js::Value& rows, bool replay, const CutConfig& config) {
    auto list = panel_domains(model, config);
    std::set<std::tuple<Key2, Q, Q>> expected(list.begin(), list.end());
    Tables tables;
    for (const Key2& key : PAIRS) tables[key] = {};
    require_v(rows.size() == expected.size(), "wrong extra panel list length");
    for (const js::Value& row : rows.arr) {
        Key2 key = key_of(row.at("key"), "wrong or duplicate extra angle cell");
        const js::Value& dom = row.at("domain");
        if (!dom.is_array() || dom.size() != 2) throw py::ValueError("domain");
        Q lo = fr_of(dom.arr[0]), hi = fr_of(dom.arr[1]);
        auto cell = std::make_tuple(key, lo, hi);
        require_v(expected.count(cell) > 0, "wrong or duplicate extra angle cell");
        expected.erase(cell);
        Q extra = fr_of(row.at("extra"));
        const js::Value& status = row.at("status");
        if (eq_str(status, "reused prior")) {
            require_v(extra == Q(0) && row.at("coverage").is_null(), "unverified extra angle credit");
        } else {
            const js::Value& cov = row.at("coverage");
            if (!(eq_str(status, "PASS") && extra > fr_of(row.at("prior")) && fr_of(row.at("prior")) >= Q(0))) throw py::ValueError("invalid extra pair coverage");
            if (cov.is_null()) throw py::TypeError("'NoneType' object is not subscriptable");
            const js::Value& boxes = cov.at("boxes");
            require_v(boxes.is_int() && boxes.as_i64() >= 1 && boxes.as_i64() <= 96000, "invalid extra pair coverage");
            saved_pair_floor(cov, true);
            if (replay)
                require_v(js::equal(prove_pair_band(model, key, lo, hi, floors.pair.at(key) + extra, 96000), cov), "extra angle panel did not reproduce");
            tables[key].push_back({lo, hi, extra});
        }
    }
    return tables;
}

static std::vector<std::string> strs(std::initializer_list<const char*> v) { return std::vector<std::string>(v.begin(), v.end()); }

const CutConfig EXTRA_CUTS = {
    {Key2{0, 0}, {strs({"255/512", "511/1024", "1/2", "513/1024", "515/1024", "129/256", "259/512", "65/128", "top"})}},
    {Key2{0, 1}, {strs({"33/64", "67/128", "17/32", "69/128", "35/64", "top"}), strs({"-13/16", "-3/4"}), strs({"-9/32", "-7/32"})}},
    {Key2{1, 1}, {strs({"33/64", "67/128", "17/32", "69/128", "35/64", "9/16", "top"}), strs({"-17/32", "-1/2"}), strs({"-1/8", "-1/16"})}}};

const CutConfig POSITIVE_CUTS = {
    {Key2{0, 1}, {strs({"255/512", "1/2", "515/1024", "129/256", "517/1024", "259/512", "65/128", "521/1024", "261/512", "131/256", "525/1024", "263/512", "527/1024", "33/64"})}},
    {Key2{1, 1}, {strs({"255/512", "1/2", "515/1024", "129/256", "517/1024", "259/512", "65/128", "521/1024", "261/512", "131/256", "525/1024", "263/512", "527/1024", "33/64"})}}};

static CutConfig make_tiling() {
    // followup.SEAM_CUTS: HALF - 1/2**p for p in 14..20, HALF, HALF + 1/2**p for p in 20 down to 11
    std::vector<std::string> cuts;
    Q half(1, 2);
    for (int p = 14; p <= 20; p++) cuts.push_back((half - Q(1) / Q(1L << p)).str());
    cuts.push_back(half.str());
    for (int p = 20; p > 10; p--) cuts.push_back((half + Q(1) / Q(1L << p)).str());
    return {{Key2{0, 0}, {cuts}}};
}
const CutConfig TILING = make_tiling();

Tables panels(Model& model, const Floors& floors, bool replay) {
    const Paths& P = paths();
    const std::string res = pjoin(P.schur, "residual-5555");
    Tables saved = read_panel_table(model, floors, pjoin(res, "all-edges-1/panels.json"), replay);
    for (const auto& item : std::vector<std::pair<const char*, const CutConfig*>>{{"refine-panels-1", &EXTRA_CUTS}, {"contact-1", &POSITIVE_CUTS}}) {
        // the first pass has config None: load_extras then uses its default EXTRA_CUTS
        std::string root = pjoin(res, item.first);
        js::Value report = read_relocated(pjoin(root, "extras.json")), job = read_relocated(pjoin(root, "job.json"));
        require_v(js::equal(report.at("status"), job.at("status")) && eq_str(job.at("status"), "PASS") && js::equal(job.at("child_returncode"), js::Value::integer(0)) &&
                      js::equal(job.at("unresolved_pids"), js::Value::array()),
                  "missing validated positive panels");
        Tables extras = load_extras(model, floors, report.at("rows"), replay, *item.second);
        saved = overlay(saved, extras);
    }
    return saved;
}

// ---------------------------------------------------------------- restricted_slabs.config and fund_joint configs
static const std::vector<std::string> SLAB_CUTS = {"511/1024", "1023/2048", "2047/4096", "4095/8192", "8191/16384"};
CutConfig old_config(long count) {
    require_v(count >= 0 && count < (long)SLAB_CUTS.size(), "too many named 00 slabs");
    if (!count) return {};
    return {{Key2{0, 0}, {std::vector<std::string>(SLAB_CUTS.begin(), SLAB_CUTS.begin() + count + 1)}}};
}

static const std::vector<std::string> NEAR_CUTS = {"2047/4096", "4095/8192", "8191/16384", "16383/32768", "32767/65536", "1/2"};
CutConfig near_config(long count) {
    require_v(count >= 0 && count < (long)NEAR_CUTS.size(), "too many 00 refinements");
    if (!count) return {};
    return {{Key2{0, 0}, {std::vector<std::string>(NEAR_CUTS.begin(), NEAR_CUTS.begin() + count + 1)}}};
}

CutConfig mixed_config(Model& model) {
    const long scale = 1L << 20;
    Q contact_q = typed::tau(model.lo(0), model.lo(1)) * Q(scale);
    // floor of a rational
    fmpz_t f;
    fmpz_init(f);
    fmpz_fdiv_q(f, fmpq_numref(contact_q.v), fmpq_denref(contact_q.v));
    long contact = fmpz_get_si(f);
    fmpz_clear(f);
    std::vector<std::string> cuts = {"129/256"};
    for (long step : {-4L, 0L, 1L, 8L, 24L, 64L}) cuts.push_back(Q(contact + step, scale).str());
    cuts.push_back("517/1024");
    return {{Key2{0, 1}, {cuts}}};
}

}  // namespace d4s

namespace d4s {
void save_result(const std::string& out_dir, const std::string& file, const js::Value& value) {
    std::string path = util::join(out_dir, file);
    require_v(relative_to_ok(util::resolve(path), util::resolve(out_dir)) && path.size() > 5 && path.compare(path.size() - 5, 5, ".json") == 0 &&
                  !util::exists(path),
              "need a new local JSON");
    js::DumpOptions o;
    o.indent = 2;
    o.allow_nan = false;
    std::string text = js::dump(value, o) + "\n";
    if (!util::create_exclusive(path)) throw py::RuntimeError("FileExistsError: " + path);
    util::write_file(path, text);
}
}  // namespace d4s
