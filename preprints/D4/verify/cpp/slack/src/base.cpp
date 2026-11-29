// Paths, JSON readers and the small modules tighten.py and replay.py of the producer tree.
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <iostream>
#include <set>
#include <tuple>

#include "d4common.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "slack.hpp"
#include "util.hpp"

namespace d4s {

void tighten_fail(const std::string& message) { d4::exit_message("FAIL: " + message); }

// ---------------------------------------------------------------- pathlib helpers
std::vector<std::string> pparts(const std::string& path) {
    std::vector<std::string> parts;
    size_t i = 0;
    while (i <= path.size()) {
        size_t j = path.find('/', i);
        if (j == std::string::npos) j = path.size();
        std::string piece = path.substr(i, j - i);
        if (!piece.empty() && piece != ".") parts.push_back(piece);
        i = j + 1;
    }
    return parts;
}

std::string pjoin(const std::string& a, const std::string& b) {
    if (!b.empty() && b[0] == '/') {
        std::string r = "/";
        std::vector<std::string> p = pparts(b);
        for (size_t i = 0; i < p.size(); i++) r += (i ? "/" : "") + p[i];
        return r;
    }
    std::string r = (!a.empty() && a[0] == '/') ? "/" : "";
    std::vector<std::string> p = pparts(a), q = pparts(b);
    p.insert(p.end(), q.begin(), q.end());
    for (size_t i = 0; i < p.size(); i++) r += (i ? "/" : "") + p[i];
    if (r.empty()) r = ".";
    return r;
}

std::string relative_to(const std::string& path, const std::string& base) {
    std::vector<std::string> p = pparts(path), b = pparts(base);
    bool pa = !path.empty() && path[0] == '/', ba = !base.empty() && base[0] == '/';
    if (pa != ba || p.size() < b.size() || !std::equal(b.begin(), b.end(), p.begin()))
        throw py::ValueError("'" + path + "' is not in the subpath of '" + base + "'");
    std::string r;
    for (size_t i = b.size(); i < p.size(); i++) r += (r.empty() ? "" : "/") + p[i];
    return r.empty() ? "." : r;
}

bool relative_to_ok(const std::string& path, const std::string& base) {
    std::vector<std::string> p = pparts(path), q = pparts(base);
    bool pa = !path.empty() && path[0] == '/', ba = !base.empty() && base[0] == '/';
    return pa == ba && p.size() >= q.size() && std::equal(q.begin(), q.end(), p.begin());
}

// ---------------------------------------------------------------- locations
namespace {
Paths* g_paths = nullptr;
Paths make_paths(const std::string& pkg) {
    Paths p;
    p.pkg = pkg;
    p.work = util::join(pkg, "verify/graph/work");
    p.G = util::join(p.work, "active/g-a74ebb3957e4");
    p.slack = util::join(p.work, "completed/2026-11-24-optimization-audit/d4resume/proof");
    p.prior = util::join(p.work, "completed/2026-11-25-checkpoint8-verification");
    p.root = util::join(p.slack, "source");
    p.audit = util::join(p.root, "work/active/g-be7e8e1fddc7/d4");
    p.old = util::join(p.root, "work/active/g-aa0defb93b9f/d4/cc27-mid");
    p.schur = util::join(p.old, "schur");
    p.residual = util::join(p.schur, "residual-5555");
    p.package = util::join(p.root, "work/d4/simplified-truncated-voronoi/package");
    p.canon = util::join(p.root, "github-repo/preprints/D4");
    p.run = util::join(p.old, "review-recovery/coordinator-replay-2");
    p.data = util::join(p.package, "data");
    p.envelope = util::join(p.old, "depth-run/envelopes/refine-CC27_mid.json");
    p.cert = util::join(p.package, "data/order_stat/CC27_mid.json");
    p.recorded = util::join(p.package, "data/recorded.json");
    return p;
}
}  // namespace

const Paths& paths() {
    if (!g_paths) g_paths = new Paths(make_paths(d4::package_root()));
    return *g_paths;
}

void set_package_root(const std::string& root) {
    delete g_paths;
    g_paths = new Paths(make_paths(util::resolve(root)));
}

// ---------------------------------------------------------------- readers
Q fr_of(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Int: return d4::fraction_of_int(v);
        case js::Kind::Bool: return Q(v.b ? 1 : 0);
        case js::Kind::Str: return Q::parse(v.s);
        case js::Kind::Float: return Q::from_double(v.f);
        default: throw py::TypeError("argument should be a string or a Rational instance");
    }
}

js::Value read_plain(const std::string& path) { return js::parse(util::read_file(path)); }

js::Value read_bytes_json(const std::string& path) { return js::parse_bytes(util::read_file(path)); }

js::Value read_unique(const std::string& path) {
    js::ParseOptions opt;
    opt.reject_duplicate_keys = true;
    opt.duplicate_formatter = [](const std::string& key) { return "duplicate JSON key: " + key; };
    js::Value result;
    try {
        result = js::parse(util::read_file(path), opt);
    } catch (const py::ValueError& e) {
        std::string m = e.what();
        if (m.compare(0, 20, "duplicate JSON key: ") == 0) tighten_fail(m);
        throw;
    }
    require_t(result.is_object(), "expected object in " + path);
    return result;
}

js::Value read_relocated(const std::string& path) {
    js::Value data = read_unique(path);
    const std::string prefix = "<repo>/";
    for (const char* key : {"cert", "candidate"}) {
        const js::Value* value = data.get(key);
        if (value && value->is_str() && value->s.compare(0, prefix.size(), prefix) == 0) {
            std::string rel = value->s.substr(prefix.size());
            std::vector<std::string> parts = pparts(rel);
            bool absolute = !rel.empty() && rel[0] == '/';
            if (absolute || std::find(parts.begin(), parts.end(), "..") != parts.end()) throw py::ValueError("unexpected receipt path");
            data.set(key, js::Value::str(pjoin(paths().root, rel)));
        }
    }
    return data;
}

// ---------------------------------------------------------------- tighten.py
const std::vector<std::tuple<Q, Q, std::string>> INTERVALS = {
    {Q(2), Q::parse("2.0161"), "theta"}, {Q::parse("2.0161"), Q::parse("2.2403"), "theta"}, {Q::parse("2.30"), Q::parse("2.4494898"), "1"}};

namespace {
const js::Value& row_at(const js::Value& row, const char* key) {
    if (!row.is_object()) throw py::TypeError("row is not a mapping");
    return row.at(key);
}
}  // namespace

std::vector<Q> charges(const js::Value& certificate) {
    if (!certificate.is_object()) throw py::TypeError("certificate is not a mapping");
    const js::Value& bounds = certificate.at("bounds");
    if (!bounds.is_array()) throw py::TypeError("bounds is not a list");
    bool same = bounds.arr.size() == INTERVALS.size();
    std::vector<std::tuple<Q, Q, bool>> rows;
    for (const js::Value& row : bounds.arr) {
        Q lo = fr_of(row_at(row, "lo")), hi = fr_of(row_at(row, "hi"));
        const js::Value& alpha = row_at(row, "alpha");
        rows.push_back({lo, hi, alpha.is_str()});
    }
    if (same)
        for (size_t i = 0; i < rows.size(); i++) {
            const auto& want = INTERVALS[i];
            const js::Value& alpha = bounds.arr[i].at("alpha");
            same = same && std::get<0>(rows[i]) == std::get<0>(want) && std::get<1>(rows[i]) == std::get<1>(want) && alpha.is_str() &&
                   alpha.s == std::get<2>(want);
        }
    require_t(same, "unexpected CC27_mid intervals");
    std::vector<Q> out;
    for (const js::Value& row : bounds.arr) out.push_back(fr_of(row_at(row, "m")));
    return out;
}

std::pair<std::vector<Q>, std::vector<Q>> compare_certs(const js::Value& original, const js::Value& candidate) {
    std::vector<Q> old = charges(original), nw = charges(candidate);
    js::Value reverted = candidate;
    const js::Value& ob = original.at("bounds");
    js::Value& rb = reverted.at("bounds");
    if (ob.arr.size() != rb.arr.size()) throw py::ValueError("zip() argument 2 is shorter than argument 1");
    for (size_t i = 0; i < ob.arr.size(); i++) rb.arr[i].set("m", ob.arr[i].at("m"));
    bool decreased = true;
    for (size_t i = 0; i < old.size(); i++) decreased = decreased && nw[i] < old[i];
    require_t(js::equal(reverted, original) && decreased, "expected exactly three decreased charges and no other changes");
    return {old, nw};
}

Q evaluate(const Poly& poly, const Q& radius) {
    Q value(0);
    for (size_t i = poly.size(); i-- > 0;) value = value * radius + poly[i];
    return value;
}

Q endpoint(const Arb& ball, bool upper) {
    require_t(ball.is_finite(), "non-finite Arb value");
    Arb e = upper ? ball.upper() : ball.lower();
    // arb.fmpq(): the exact midpoint of an exact finite ball
    Q result;
    arf_get_fmpq(result.v, arb_midref(e.v));
    return result;
}

Arb density(const Q& level) {
    Arb pi_squared = d4::os::PI_ARB() * d4::os::PI_ARB();
    Arb cell_volume = 9L * pi_squared / 8L - d4::os::arb_from_fr(level);
    require_t(cell_volume > 0L, "nonpositive truncated cell volume");
    return (pi_squared / 2L) / cell_volume;
}

std::vector<std::pair<Q, int>> coupled(const js::Value& original, const std::vector<Q>& radial_charges, const js::Value& recorded) {
    Q theta = fr_of(original.at("theta")), offset = fr_of(original.at("t")) / Q(2);
    if (radial_charges.size() != 3) throw py::ValueError("not enough values to unpack");
    const Q &near = radial_charges[0], &wide = radial_charges[1], &outer = radial_charges[2];
    std::vector<Q> prefix;
    const js::Value& b25 = recorded.at("B25");
    if (!b25.is_array()) throw py::TypeError("B25 is not a list");
    for (const js::Value& x : b25.arr) prefix.push_back(fr_of(x));
    require_t(prefix.size() == 26 && Q(0) < theta && theta < Q(1) && outer < Q(0), "unexpected coupling parameters");
    std::vector<std::pair<Q, int>> out;
    for (size_t count = 0; count < prefix.size(); count++)
        out.push_back({(Q(1) - theta) * prefix[count] + offset + Q((long)count) * near + Q(25 - (long)count) * wide + Q(2) * outer, (int)count});
    return out;
}

// ---------------------------------------------------------------- replay.py
std::vector<std::string> decimal_bracket(const Arb& ball, int digits) {
    fmpz_t scale, lower, upper, tmp;
    fmpz_init(scale);
    fmpz_init(lower);
    fmpz_init(upper);
    fmpz_init(tmp);
    fmpz_ui_pow_ui(scale, 10, (ulong)digits);
    Q lo = endpoint(ball, false), hi = endpoint(ball, true);
    // lower = floor(scale * lo), upper = ceil(scale * hi)
    fmpq_t t;
    fmpq_init(t);
    fmpq_mul_fmpz(t, lo.v, scale);
    fmpz_fdiv_q(lower, fmpq_numref(t), fmpq_denref(t));
    fmpq_mul_fmpz(t, hi.v, scale);
    fmpz_cdiv_q(upper, fmpq_numref(t), fmpq_denref(t));
    fmpq_clear(t);
    Q frl, fru;
    fmpq_set_fmpz_frac(frl.v, lower, scale);
    fmpq_set_fmpz_frac(fru.v, upper, scale);
    bool ok = d4::os::arb_from_fr(frl) < ball && ball < d4::os::arb_from_fr(fru);
    std::vector<std::string> out;
    if (ok) {
        for (fmpz* value : {(fmpz*)lower, (fmpz*)upper}) {
            fmpz_t q, r;
            fmpz_init(q);
            fmpz_init(r);
            fmpz_fdiv_qr(q, r, value, scale);
            char* qs = fmpz_get_str(nullptr, 10, q);
            char* rs = fmpz_get_str(nullptr, 10, r);
            std::string frac(rs);
            if ((int)frac.size() < digits) frac = std::string((size_t)digits - frac.size(), '0') + frac;
            out.push_back(std::string(qs) + "." + frac);
            flint_free(qs);
            flint_free(rs);
            fmpz_clear(q);
            fmpz_clear(r);
        }
    }
    fmpz_clear(scale);
    fmpz_clear(lower);
    fmpz_clear(upper);
    fmpz_clear(tmp);
    require_t(ok, "invalid decimal interval");
    return out;
}

std::vector<CheckedFile> checked_files(const std::string& run) {
    std::vector<CheckedFile> typed, radial;
    for (int count = 15; count < 26; count++) typed.push_back({"families", "G25w_a" + std::to_string(count), "_0.cert.json"});
    for (int count = 0; count < 27; count++) typed.push_back({"families", "F27b_a" + std::to_string(count), "_0.cert.json"});
    for (const char* name : {"CC27_mid", "OS25_a14", "OS27_in", "OS24_far", "OS29"}) radial.push_back({"order_stat", name, ".json"});
    std::set<std::pair<std::string, std::string>> expected, got;
    for (const auto& list : {typed, radial})
        for (const CheckedFile& f : list) expected.insert({f.folder, f.name});
    const std::string suffix = ".verified.json";
    for (const char* folder : {"families", "order_stat"}) {
        std::string dir = util::join(run, folder);
        if (!util::is_dir(dir)) continue;
        for (const std::string& name : util::list_dir(dir))
            if (name.size() >= suffix.size() && name.compare(name.size() - suffix.size(), suffix.size(), suffix) == 0)
                got.insert({folder, name.substr(0, name.size() - suffix.size())});
    }
    require_t(expected == got && expected.size() == 43, "unexpected receipt set: " + run);
    std::vector<CheckedFile> out = typed;
    out.insert(out.end(), radial.begin(), radial.end());
    return out;
}

// ---------------------------------------------------------------- ordered branch tables
Q& branch_at(Branches& b, const std::string& group, const std::string& row) {
    for (Group& g : b)
        if (g.name == group)
            for (Row& r : g.rows)
                if (r.name == row) return r.value;
    throw py::KeyError("'" + group + "'/'" + row + "'");
}
const Q& branch_at(const Branches& b, const std::string& group, const std::string& row) {
    for (const Group& g : b)
        if (g.name == group)
            for (const Row& r : g.rows)
                if (r.name == row) return r.value;
    throw py::KeyError("'" + group + "'/'" + row + "'");
}
std::vector<Q> g_row_values(const Group& g) {
    std::vector<Q> v;
    for (const Row& r : g.rows) v.push_back(r.value);
    return v;
}
js::Value branches_exact_json(const Branches& b) {
    js::Value out = js::Value::object();
    for (const Group& g : b) {
        js::Value row = js::Value::object();
        for (const Row& r : g.rows) row.set(r.name, js::Value::str(r.value.str()));
        out.set(g.name, row);
    }
    return out;
}

}  // namespace d4s
