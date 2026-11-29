#include "assemble.hpp"

#include <algorithm>
#include <iostream>
#include <map>
#include <string_view>

#include "d4common.hpp"
#include "d4main.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "util.hpp"

namespace d4::assemble {

Q CLAIMED_DENSITY() { return Q::parse("0.628105085431"); }
Q R_N() { return Q(20161, 10000); }
Q R_1() { return Q(22403, 10000); }
Q R_2() { return Q(23, 10); }
Q D_STAR() { return Q(24494898, 10000000); }

namespace {

using os::arb_from_fr;
using os::arb_upper_fr;

// The key is a std::string_view, not a const std::string&: GCC 13 and newer warn (-Wdangling-reference) about a reference result
// next to a string-literal argument, although the result never refers to the key.
const js::Value& get_or_null(const js::Value& obj, std::string_view key) {
    static const js::Value null_value;
    const js::Value* v = obj.get(std::string(key));
    return v ? *v : null_value;
}

bool same_file(const js::Value& recorded, const std::string& expected) {
    if (!recorded.is_str()) return false;
    return util::resolve(recorded.s) == util::resolve(expected);
}

// type(value) is int and type(expected) is int and value == expected
bool int_matches(const js::Value& value, const js::Value& expected) {
    return value.is_int() && expected.is_int() && value.num == expected.num;
}
bool int_matches(const js::Value& value, long expected) {
    return value.is_int() && value.num == std::to_string(expected);
}

bool ints_match(const js::Value& values, const js::Value& expected) {
    if (!values.is_array() || !expected.is_array() || values.size() != expected.size()) return false;
    for (size_t i = 0; i < values.arr.size(); i++)
        if (!int_matches(values.arr[i], expected.arr[i])) return false;
    return true;
}
bool ints_match(const js::Value& values, const std::vector<long>& expected) {
    if (!values.is_array() || values.size() != expected.size()) return false;
    for (size_t i = 0; i < expected.size(); i++)
        if (!int_matches(values.arr[i], expected[i])) return false;
    return true;
}

std::string f12(double x) { return py::format_f(x, 12); }

std::string pad_right(const std::string& s, size_t width) { return s.size() >= width ? s : s + std::string(width - s.size(), ' '); }

}  // namespace

js::Value load_json(const std::string& path, const js::Value* receipt) {
    require(util::exists(path), "missing " + path);
    std::string payload = util::read_file(path);
    std::string name = util::basename(path);
    if (receipt) {
        require(same_file(get_or_null(*receipt, "cert"), path), name + ": receipt is for another certificate");
        const js::Value& digest = get_or_null(*receipt, "cert_sha256");
        require(digest.is_str() && digest.s == util::sha256_hex(payload), name + ": certificate digest mismatch");
    }
    js::Value d;
    try {
        d = d4::strict_json_loads_bytes(payload);
    } catch (const py::ValueError& exc) {
        require(false, path + ": invalid JSON: " + exc.what());
    }
    require(d.is_object(), path + " is not an object");
    return d;
}

void check_log(const std::string& out, const std::string& name) {
    std::string path = util::join(out, "logs/" + name + ".log");
    require(util::exists(path), "missing log " + path);
    std::vector<std::string> lines = d4::splitlines(util::read_file(path));
    require(!lines.empty() && lines.back() == "exit 0", util::basename(path) + ": the checker did not exit 0");
}

Q fr(const js::Value& x, const std::string& what) {
    require((x.is_str() || x.is_int()) && !x.is_bool(), what + ": not a rational");
    try {
        return x.is_int() ? d4::fraction_of_int(x) : Q::parse(x.s);
    } catch (const py::ValueError&) {
        require(false, what + ": cannot parse " + (x.is_str() ? d4::py_repr(x.s) : x.num));
    } catch (const py::ZeroDivisionError&) {
        require(false, what + ": cannot parse " + (x.is_str() ? d4::py_repr(x.s) : x.num));
    }
    return Q(0);
}

Q typed_level(const std::string& out, const std::string& data, const std::string& fam, int a, long M, const Q& hi_outer) {
    std::string stem = fam + "_a" + std::to_string(a);
    check_log(out, stem);
    std::string receipt = "families/" + stem + ".verified.json";
    js::Value rec = load_json(util::join(out, receipt));
    std::string cpath = util::join(data, "families/" + stem + "_0.cert.json");
    js::Value cert = load_json(cpath, &rec);
    require(get_or_null(rec, "status").is_str() && get_or_null(rec, "status").s == "PASS", receipt + ": status is not PASS");
    require(int_matches(get_or_null(rec, "M"), M) && int_matches(get_or_null(cert, "M"), M), receipt + ": wrong number of points");
    const std::pair<const char*, std::vector<Q>> wants[2] = {{"lo", {Q(2), R_N()}}, {"hi", {R_N(), hi_outer}}};
    for (const auto& w : wants) {
        const std::pair<const js::Value*, std::string> srcs[2] = {{&rec, receipt}, {&cert, util::basename(cpath)}};
        for (const auto& s : srcs) {
            const js::Value& got = get_or_null(*s.first, w.first);
            bool ok = got.is_array();
            std::vector<Q> vals;
            if (ok)
                for (const js::Value& x : got.arr) vals.push_back(fr(x, s.second + " " + w.first));
            ok = ok && vals == w.second;
            require(ok, s.second + ": wrong type ranges (" + w.first + ")");
        }
    }
    require(ints_match(get_or_null(rec, "cls"), get_or_null(cert, "cls")), receipt + ": classes differ from the certificate");
    const js::Value& vectors = get_or_null(rec, "vectors");
    require(vectors.is_array() && vectors.size() == 1 && ints_match(vectors.arr[0], std::vector<long>{(long)a, M - a}),
            receipt + ": wrong count vector");
    return fr(get_or_null(rec, "level"), receipt + " level");
}

Radial radial(const std::string& out, const std::string& data, const std::string& name, bool theta_one, const Q& dmax,
              const std::vector<IntervalSpec>& intervals) {
    check_log(out, "order_stat_" + name);
    std::string receipt = "order_stat/" + name + ".verified.json";
    js::Value rec = load_json(util::join(out, receipt));
    std::string cpath = util::join(data, "order_stat/" + name + ".json");
    js::Value cert = load_json(cpath, &rec);
    require(get_or_null(rec, "status").is_str() && get_or_null(rec, "status").s == "PASS", name + ": status is not PASS");
    for (const char* key : {"D", "r"})
        require(int_matches(get_or_null(rec, key), get_or_null(cert, key)),
                name + ": receipt field " + key + " differs from the certificate");
    js::Value one = js::Value::str("1");
    const js::Value* tv = cert.get("theta");
    Q theta = fr(tv ? *tv : one, name + " theta");
    Q t = fr(get_or_null(cert, "t"), name + " t");
    bool same = fr(get_or_null(rec, "theta"), name + " receipt theta") == theta;
    same = same && fr(get_or_null(rec, "t"), name + " receipt t") == t;
    same = same && fr(get_or_null(rec, "dmax"), name + " receipt dmax") == fr(get_or_null(cert, "dmax"), name + " dmax");
    require(same, name + ": receipt theta, t or dmax differs from the certificate");
    require(fr(get_or_null(cert, "dmax"), name + " dmax") == dmax, name + ": wrong dmax");
    require(theta_one ? (theta == Q(1)) : (Q(0) < theta && theta < Q(1)), name + ": wrong theta");
    const js::Value& cb = get_or_null(cert, "bounds");
    const js::Value& rb = get_or_null(rec, "bounds");
    require(cb.is_array() && rb.is_array() && cb.size() == rb.size() && rb.size() == intervals.size(),
            name + ": wrong number of radial bounds");
    Radial result{theta, t, {}};
    for (size_t i = 0; i < intervals.size(); i++) {
        const std::pair<const js::Value*, const char*> srcs[2] = {{&cb.arr[i], "certificate"}, {&rb.arr[i], "receipt"}};
        for (const auto& s : srcs) {
            require(s.first->is_object(), name + ": " + s.second + " bound " + std::to_string(i) + " is not an object");
            bool ok = fr(get_or_null(*s.first, "lo"), name) == intervals[i].lo;
            ok = ok && fr(get_or_null(*s.first, "hi"), name) == intervals[i].hi;
            const js::Value& al = get_or_null(*s.first, "alpha");
            ok = ok && al.is_str() && al.s == intervals[i].alpha;
            require(ok, name + ": " + s.second + " bound " + std::to_string(i) + " is not " + intervals[i].alpha + " S + g on [" +
                            intervals[i].lo.str() + ", " + intervals[i].hi.str() + "]");
        }
        Q m = fr(get_or_null(cb.arr[i], "m"), name + " m");
        require(fr(get_or_null(rb.arr[i], "m"), name + " receipt m") == m, name + ": receipt bound " + std::to_string(i) + " differs from the certificate");
        result.ms.push_back(m);
    }
    return result;
}

int main_assemble(int argc, char** argv, const std::string& package_root) {
    std::vector<std::string> args(argv + 1, argv + argc);
    bool write_recorded = std::find(args.begin(), args.end(), "--write-recorded") != args.end();
    args.erase(std::remove(args.begin(), args.end(), std::string("--write-recorded")), args.end());
    std::string data = util::join(package_root, "data");
    const std::string usage = "usage: assemble OUT_DIR [--data DATA_DIR] [--write-recorded]";
    auto it = std::find(args.begin(), args.end(), "--data");
    if (it != args.end()) {
        size_t i = (size_t)(it - args.begin());
        require(i + 1 < args.size(), usage);
        data = util::resolve(args[i + 1]);
        args.erase(args.begin() + (long)i, args.begin() + (long)i + 2);
    }
    require(args.size() == 1, usage);
    std::string out = util::resolve(args[0]);
    for (const char* control : {"order_stat_negative_controls", "typed_negative_controls"}) check_log(out, control);
    std::cout << "=== D4 global assembly ===" << std::endl;
    require(D_STAR() * D_STAR() > Q(6), "D_STAR must cover the shell [2, sqrt 6)");

    const Q R_N_ = R_N(), R_1_ = R_1(), R_2_ = R_2(), D_STAR_ = D_STAR();
    // ---- typed three-point certificates: levels for the count vectors (a, n - a), a points in N
    std::map<std::string, Q> typed;
    std::vector<std::string> typed_order;
    auto add_typed = [&](const std::string& key, const Q& v) { typed[key] = v; typed_order.push_back(key); };
    for (int a = G25W_A_FIRST; a <= G25W_A_LAST; a++) add_typed("G25w_a" + std::to_string(a), typed_level(out, data, "G25w", a, 25, R_1_));
    for (int a = F27B_A_FIRST; a <= F27B_A_LAST; a++) add_typed("F27b_a" + std::to_string(a), typed_level(out, data, "F27b", a, 26, R_2_));
    Q F_max = typed["F27b_a" + std::to_string(F27B_A_FIRST)];
    int F_max_at = F27B_A_FIRST;
    for (int a = F27B_A_FIRST; a <= F27B_A_LAST; a++)
        if (typed["F27b_a" + std::to_string(a)] > F_max) { F_max = typed["F27b_a" + std::to_string(a)]; F_max_at = a; }

    // ---- radial kernels: (theta, t, bounds m); U <= t/2 + sum over the points of their bounds (theta = 1)
    Radial os25 = radial(out, data, "OS25_a14", true, R_1_, {{Q(2), R_N_, "1"}, {R_N_, R_1_, "1"}});
    const Q& m_N = os25.ms[0];
    const Q& m_W = os25.ms[1];
    require(m_W <= m_N, "OS25_a14: needs m on W1 at most m on N");
    Q low25 = os25.t / Q(2) + Q(14) * m_N + Q(11) * m_W;
    std::vector<Q> B25;
    for (int a = 0; a <= 25; a++) B25.push_back(a <= 14 ? low25 : typed["G25w_a" + std::to_string(a)]);
    Q G_max = B25[0];
    size_t G_max_at = 0;
    for (size_t a = 0; a < B25.size(); a++)
        if (B25[a] > G_max) { G_max = B25[a]; G_max_at = a; }

    Radial cc27 = radial(out, data, "CC27_mid", false, D_STAR_, {{Q(2), R_N_, "theta"}, {R_N_, R_1_, "theta"}, {R_2_, D_STAR_, "1"}});
    std::vector<Q> coupled;
    for (int a = 0; a <= 25; a++)
        coupled.push_back((Q(1) - cc27.theta) * B25[(size_t)a] + cc27.t / Q(2) + Q(a) * cc27.ms[0] + Q(25 - a) * cc27.ms[1] + Q(2) * cc27.ms[2]);
    Q coupled_max = coupled[0];
    size_t coupled_at = 0;
    for (size_t a = 0; a < coupled.size(); a++)
        if (coupled[a] > coupled_max) { coupled_max = coupled[a]; coupled_at = a; }
    const Q mu_out = cc27.ms[2];
    std::map<int, Q> cc = {{27, coupled_max}, {28, coupled_max + mu_out}};

    Radial os24 = radial(out, data, "OS24_far", true, D_STAR_, {{Q(2), D_STAR_, "1"}, {R_1_, D_STAR_, "1"}, {R_2_, D_STAR_, "1"}});
    std::map<int, Q> far;
    far[24] = os24.t / Q(2) + Q(24) * os24.ms[0];
    for (int M : {25, 26, 27, 28}) far[M] = os24.t / Q(2) + Q(24) * os24.ms[0] + os24.ms[1] + Q(M - 25) * os24.ms[2];

    Radial os27 = radial(out, data, "OS27_in", true, R_2_, {{Q(2), R_2_, "1"}});
    std::map<int, Q> inner;
    for (int n : {27, 28}) inner[n] = os27.t / Q(2) + Q(n) * os27.ms[0];

    Radial os29r = radial(out, data, "OS29", true, D_STAR_, {{Q(2), D_STAR_, "1"}});
    require(os29r.ms[0] <= Q(0), "OS29: needs m <= 0");
    Q os29 = os29r.t / Q(2) + Q(29) * os29r.ms[0];

    // ---- recorded values
    js::Value fresh_levels = js::Value::object();
    for (const std::string& k : typed_order) fresh_levels.set(k, js::Value::str(typed[k].str()));
    js::Value fresh_B25 = js::Value::array();
    for (const Q& x : B25) fresh_B25.push(js::Value::str(x.str()));
    std::string rec_path = util::join(data, "recorded.json");
    js::Value recorded;
    if (!write_recorded) {
        recorded = load_json(rec_path);
        const std::pair<const char*, const js::Value*> keys[2] = {{"typed_levels", &fresh_levels}, {"B25", &fresh_B25}};
        for (const auto& k : keys)
            require(recorded.get(k.first) && js::equal(*recorded.get(k.first), *k.second),
                    std::string(k.first) + " differ from the recorded run (" + util::basename(rec_path) + ")");
    }

    // ---- cap volumes (Arb upper bounds) and the case split; nu = number of centres within R_2
    Q S2 = arb_upper_fr(os::S_arb(Q(2)));
    Q Sr2 = arb_upper_fr(os::S_arb(R_2_));
    using Group = std::vector<std::pair<std::string, Q>>;
    std::vector<std::pair<std::string, Group>> branches = {
        {"M<=23", {{"at most 23 caps: 23 S(2)", Q(23) * S2}}},
        {"M=24", {{"OS24_far", far[24]}}},
        {"M=25", {{"d25 <= 2.2403: B25(a)", G_max}, {"d25 > 2.2403: OS24_far", far[25]}}},
        {"M=26", {{"nu = 26: F27b", F_max}, {"nu <= 25, d25 <= 2.2403: B25(a) + S(2.30)", G_max + Sr2}, {"nu <= 25, d25 > 2.2403: OS24_far", far[26]}}},
        {"M=27", {{"nu = 27: OS27_in", inner[27]}, {"nu = 26: F27b + S(2.30)", F_max + Sr2},
                  {"nu <= 25, d25 <= 2.2403: CC27_mid with B25(a)", cc[27]}, {"nu <= 25, d25 > 2.2403: OS24_far", far[27]}}},
        {"M=28", {{"nu = 28: OS27_in", inner[28]}, {"nu = 27: OS27_in + S(2.30)", inner[27] + Sr2},
                  {"nu = 26: F27b + 2 S(2.30)", F_max + Q(2) * Sr2}, {"nu <= 25, d25 <= 2.2403: CC27_mid with B25(a)", cc[28]},
                  {"nu <= 25, d25 > 2.2403: OS24_far", far[28]}}},
        {"M>=29", {{"OS29 (m <= 0)", os29}}},
    };
    std::vector<std::pair<std::string, Q>> levels;
    for (const auto& g : branches) {
        Q mx = g.second[0].second;
        for (const auto& b : g.second)
            if (b.second > mx) mx = b.second;
        levels.push_back({g.first, mx});
    }
    for (const auto& g : branches) {
        std::cout << "\n[" << g.first << "]" << std::endl;
        for (const auto& b : g.second) {
            std::string line = "  " + pad_right(b.first, 50) + " " + f12(b.second.to_double());
            std::cout << line << std::endl;
        }
    }
    std::cout << "\nLargest value per class:" << std::endl;
    for (const auto& l : levels) {
        std::string line = "  " + pad_right(l.first, 6) + " " + f12(l.second.to_double());
        std::cout << line << std::endl;
    }

    Q L = levels[0].second;
    std::string binding = levels[0].first;
    for (const auto& l : levels)
        if (l.second > L) { L = l.second; binding = l.first; }
    py::Arb cell = py::Arb::from_fmpq(Q(9, 8)) * os::PI_ARB() * os::PI_ARB() - arb_from_fr(L);
    require(cell > 0, "cell volume bound is not positive");
    py::Arb density = (os::PI_ARB() * os::PI_ARB() / 2) / cell;
    require(density < arb_from_fr(CLAIMED_DENSITY()), "density " + density.str() + " not below " + CLAIMED_DENSITY().str());
    js::Value L_str = js::Value::str(L.str());
    if (write_recorded) {
        js::Value rec = js::Value::object();
        rec.set("description", js::Value::str("Exact values of the recorded full run. verify/assemble.py requires a fresh run to reproduce them."));
        rec.set("typed_levels", fresh_levels);
        rec.set("B25", fresh_B25);
        rec.set("L_global", L_str);
        rec.set("L_global_float", js::Value::real(L.to_double()));
        rec.set("density_upper_arb", js::Value::str(density.str()));
        rec.set("claimed_strict_bound", js::Value::str(CLAIMED_DENSITY().str()));
        js::DumpOptions o;
        o.indent = 1;
        util::write_file(rec_path, js::dump(rec, o) + "\n");
        std::cout << "\nwrote " << rec_path << std::endl;
    } else {
        require(recorded.get("L_global") && js::equal(*recorded.get("L_global"), L_str),
                "L differs from the recorded run (" + util::basename(rec_path) + ")");
    }

    std::cout << "\nBinding class   " << binding << std::endl;
    {
        std::string line = "L_global        " + py::format_f(L.to_double(), 15);
        std::cout << line << std::endl;
    }
    std::cout << "Cell volume >=  " << cell.str() << std::endl;
    std::cout << "Density <=      " << density.str() << std::endl;
    {
        std::string line = "Claimed bound   " + f12(CLAIMED_DENSITY().to_double()) + " (strict)";
        std::cout << line << std::endl;
    }
    std::cout << "D4 GLOBAL ASSEMBLY: PASS" << std::endl;

    auto real = [](const Q& q) { return js::Value::real(q.to_double()); };
    js::Value result = js::Value::object();
    result.set("status", js::Value::str("PASS"));
    result.set("binding_class", js::Value::str(binding));
    result.set("L_global_exact", js::Value::str(L.str()));
    result.set("L_global_float", real(L));
    js::Value per_class = js::Value::object();
    for (const auto& l : levels) per_class.set(l.first, real(l.second));
    result.set("per_class_levels", per_class);
    js::Value br = js::Value::object();
    for (const auto& g : branches) {
        js::Value inner_obj = js::Value::object();
        for (const auto& b : g.second) inner_obj.set(b.first, real(b.second));
        br.set(g.first, inner_obj);
    }
    result.set("branches", br);
    js::Value values = js::Value::object();
    values.set("G_max", real(G_max));
    values.set("G_max_at_a", js::Value::integer((long long)G_max_at));
    values.set("F_max", real(F_max));
    values.set("F_max_at_a", js::Value::integer(F_max_at));
    values.set("OS25_a14", real(low25));
    js::Value cc_obj = js::Value::object();
    for (const auto& kv : cc) cc_obj.set(std::to_string(kv.first), real(kv.second));
    values.set("CC27_mid", cc_obj);
    values.set("CC27_mid_at_a", js::Value::integer((long long)coupled_at));
    js::Value far_obj = js::Value::object();
    for (const auto& kv : far) far_obj.set(std::to_string(kv.first), real(kv.second));
    values.set("OS24_far", far_obj);
    js::Value in_obj = js::Value::object();
    for (const auto& kv : inner) in_obj.set(std::to_string(kv.first), real(kv.second));
    values.set("OS27_in", in_obj);
    values.set("OS29", real(os29));
    values.set("S(2)", real(S2));
    values.set("S(2.30)", real(Sr2));
    js::Value tl = js::Value::object();
    for (const std::string& k : typed_order) tl.set(k, real(typed[k]));
    values.set("typed_levels", tl);
    result.set("values", values);
    js::Value b25 = js::Value::array();
    for (const Q& x : B25) b25.push(real(x));
    result.set("B25", b25);
    js::Value cb = js::Value::array();
    for (const Q& x : coupled) cb.push(real(x));
    result.set("coupled_by_a", cb);
    result.set("cell_volume_lower_arb", js::Value::str(cell.str()));
    result.set("density_upper_arb", js::Value::str(density.str()));
    result.set("claimed_strict_bound", js::Value::str(CLAIMED_DENSITY().str()));
    js::DumpOptions o;
    o.indent = 2;
    util::write_file(util::join(out, "GLOBAL_ASSEMBLY_RESULT.json"), js::dump(result, o) + "\n");
    return 0;
}

}  // namespace d4::assemble
