// Mirrors verify/link_base.py: tie the branch table that the final graph checker consumes to the
// certificates rerun here. Usage: link_base BASE_OUT RADIAL_RECEIPT
#include <flint/arb.h>

#include <iostream>
#include <string_view>
#include <map>

#include "assemble.hpp"
#include "d4common.hpp"
#include "d4main.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace {

using d4::assemble::require;
using py::Arb;
using py::Q;

// The key is a std::string_view, not a const std::string&: GCC 13 and newer warn (-Wdangling-reference) about a reference result
// next to a string-literal argument, although the result never refers to the key.
const js::Value& get_or_null(const js::Value& obj, std::string_view key) {
    static const js::Value null_value;
    const js::Value* v = obj.get(std::string(key));
    return v ? *v : null_value;
}

// Fraction(v) for a decoded JSON str or int (TypeError otherwise, as Fraction raises)
Q fraction_of(const js::Value& v) {
    if (v.is_str()) return Q::parse(v.s);
    if (v.is_int()) return d4::fraction_of_int(v);
    throw py::TypeError("argument should be a string or a Rational instance");
}

js::Value json_loads(const std::string& text) { return js::parse(text); }                 // json.loads(path.read_text())
js::Value json_loads_bytes(const std::string& bytes) { return js::parse_bytes(bytes); }    // json.loads(path.read_bytes())

Q qmax(const std::vector<Q>& v) {
    Q m = v[0];
    for (const Q& x : v) if (x > m) m = x;
    return m;
}

std::string key_repr(const std::pair<std::string, std::string>& k) { return "(" + d4::py_repr(k.first) + ", " + d4::py_repr(k.second) + ")"; }

int link_base_main(int argc, char** argv) {
    namespace A = d4::assemble;
    require(argc == 3, "usage: link_base BASE_OUT RADIAL_RECEIPT");
    std::string pkg = d4::package_root();
    std::string out = util::resolve(argv[1]), receipt = util::resolve(argv[2]);
    std::string data = util::join(pkg, "data");
    const std::string census_dir = util::join(pkg, "verify/graph/work/completed/2026-11-25-checkpoint8-verification/d4");
    const std::string TABLE = util::join(census_dir, "final.json");
    const std::string CENSUS = util::join(census_dir, "fresh/result.json");
    const std::string BLEND = util::join(pkg, "data/radial_blend/CC27_D16_r5_blend30.json");
    for (const char* control : {"order_stat_negative_controls", "typed_negative_controls"}) A::check_log(out, control);
    js::Value result = json_loads(util::read_file(util::join(out, "GLOBAL_ASSEMBLY_RESULT.json")));
    require(get_or_null(result, "status").is_str() && get_or_null(result, "status").s == "PASS", "base assembly did not pass");

    const Q R_N = A::R_N(), R_1 = A::R_1(), R_2 = A::R_2(), D_STAR = A::D_STAR();
    std::map<std::string, Q> typed;
    for (int a = A::G25W_A_FIRST; a <= A::G25W_A_LAST; a++) typed["G25w_a" + std::to_string(a)] = A::typed_level(out, data, "G25w", a, 25, R_1);
    for (int a = A::F27B_A_FIRST; a <= A::F27B_A_LAST; a++) typed["F27b_a" + std::to_string(a)] = A::typed_level(out, data, "F27b", a, 26, R_2);
    Q F_max = typed["F27b_a0"];
    for (int a = A::F27B_A_FIRST; a <= A::F27B_A_LAST; a++) if (typed["F27b_a" + std::to_string(a)] > F_max) F_max = typed["F27b_a" + std::to_string(a)];
    auto os25 = A::radial(out, data, "OS25_a14", true, R_1, {{Q(2), R_N, "1"}, {R_N, R_1, "1"}});
    require(os25.ms[1] <= os25.ms[0], "OS25_a14: needs m_W <= m_N");
    std::vector<Q> B25;
    for (int a = 0; a <= 25; a++)
        B25.push_back(a <= 14 ? os25.t / Q(2) + Q(14) * os25.ms[0] + Q(11) * os25.ms[1] : typed["G25w_a" + std::to_string(a)]);
    auto os24 = A::radial(out, data, "OS24_far", true, D_STAR, {{Q(2), D_STAR, "1"}, {R_1, D_STAR, "1"}, {R_2, D_STAR, "1"}});
    std::map<int, Q> far;
    far[24] = os24.t / Q(2) + Q(24) * os24.ms[0];
    for (int M : {25, 26, 27, 28}) far[M] = os24.t / Q(2) + Q(24) * os24.ms[0] + os24.ms[1] + Q(M - 25) * os24.ms[2];
    auto os27 = A::radial(out, data, "OS27_in", true, R_2, {{Q(2), R_2, "1"}});
    std::map<int, Q> inner;
    for (int n : {27, 28}) inner[n] = os27.t / Q(2) + Q(n) * os27.ms[0];
    auto os29r = A::radial(out, data, "OS29", true, D_STAR, {{Q(2), D_STAR, "1"}});
    require(os29r.ms[0] <= Q(0), "OS29: needs m <= 0");
    Q os29 = os29r.t / Q(2) + Q(29) * os29r.ms[0];
    Q S2 = d4::os::arb_upper_fr(d4::os::S_arb(Q(2)));

    js::Value table = json_loads_bytes(util::read_file(TABLE));
    require(get_or_null(table, "status").is_str() && get_or_null(table, "status").s == "PASS", "branch table status is not PASS");
    std::map<std::pair<std::string, std::string>, Q> got;
    {
        const js::Value& branches = table.at("branches");
        for (size_t i = 0; i < branches.keys.size(); i++) {
            const js::Value& e = branches.vals[i];
            for (size_t j = 0; j < e.keys.size(); j++) got[{branches.keys[i], e.keys[j]}] = fraction_of(e.vals[j]);
        }
    }
    require(got.size() == 17, "branch table does not have 17 branches");
    std::vector<Q> prefix;
    for (const js::Value& x : table.at("prefix25").arr) prefix.push_back(fraction_of(x));
    require(prefix.size() == 26, "prefix array does not have 26 entries");
    {
        bool ok = true;
        for (size_t a = 0; a < 26; a++) if (a != 22 && a != 23 && prefix[a] != B25[a]) ok = false;
        require(ok, "prefix entries differ from the base bounds");
    }
    auto G = [&](const char* g, const char* k) -> const Q& {
        auto it = got.find({g, k});
        if (it == got.end()) throw py::KeyError(std::string("('") + g + "', '" + k + "')");
        return it->second;
    };
    Q s30 = G("M=27", "nu=26") - G("M=26", "nu=26");
    require(s30 == Q::parse("5471880213640047/576460752303423488"), "paper cap rational differs");
    require(s30 > Q(0) && d4::os::arb_from_fr(s30) > d4::os::S_arb(R_2), "cap bound for S(2.30) is not an upper bound");
    std::vector<std::pair<std::pair<std::string, std::string>, Q>> expected = {
        {{"M<=23", "cap sum"}, Q(23) * S2},
        {{"M=24", "OS24_far"}, far[24]},
        {{"M=25", "OS24_far"}, far[25]},
        {{"M=26", "nu=26"}, F_max},
        {{"M=26", "OS24_far"}, far[26]},
        {{"M=27", "nu=27"}, inner[27]},
        {{"M=27", "nu=26"}, F_max + s30},
        {{"M=27", "OS24_far"}, far[27]},
        {{"M=28", "nu=28"}, inner[28]},
        {{"M=28", "nu=27"}, inner[27] + s30},
        {{"M=28", "nu=26"}, F_max + Q(2) * s30},
        {{"M=28", "OS24_far"}, far[28]},
        {{"M>=29", "OS29"}, os29},
    };
    for (const auto& kv : expected) {
        auto it = got.find(kv.first);
        require(it != got.end() && it->second == kv.second, "branch " + key_repr(kv.first) + " differs from the base certificates");
    }
    Q pmax = qmax(prefix);
    require(G("M=25", "compact prefix") == pmax, "M=25 compact branch is not the prefix maximum");
    // This cap bound exceeds S(2.30) by less than 1e-59, so compare at 448 bits with a fresh closed form.
    Q cap26 = G("M=26", "compact prefix") - pmax;
    slong old_prec = py::ctx.prec;
    py::ctx.prec = 448;
    {
        Arb radius_sq = Arb::from_fmpq(Q(3, 2));
        Arb angle = (Arb::from_fmpq(Q(23, 20)) / radius_sq.sqrt()).acos();
        Arb s2a, s4a;
        arb_sin(s2a.v, (2 * angle).v, py::ctx.prec);
        arb_sin(s4a.v, (4 * angle).v, py::ctx.prec);
        Arb S230 = 4 * Arb::pi() / 3 * pow(radius_sq, 2) * (3 * angle / 8 - s2a / 4 + s4a / 32);
        require(Arb::from_fmpq(cap26) > S230, "M=26 compact branch is not the prefix maximum plus an upper bound for S(2.30)");
    }
    py::ctx.prec = old_prec;

    js::Value rec = json_loads_bytes(util::read_file(receipt));
    std::string digest = util::sha256_hex(util::read_file(BLEND));
    require(get_or_null(rec, "status").is_str() && get_or_null(rec, "status").s == "PASS" && get_or_null(rec, "cert_sha256").is_str() &&
                get_or_null(rec, "cert_sha256").s == digest,
            "coupled-kernel receipt is not a pass for this file");
    require(get_or_null(table, "cert_sha256").is_str() && get_or_null(table, "cert_sha256").s == digest, "branch table records a different coupled kernel");
    require(js::equal(get_or_null(rec, "D"), js::Value::integer(16)) && js::equal(get_or_null(rec, "r"), js::Value::integer(5)) &&
                js::equal(get_or_null(rec, "theta"), js::Value::str("31801/200000")),
            "coupled kernel has unexpected parameters");
    // Coupled branches: per near count a, the smaller of deletion and the sixth kernel through
    // U <= (1-theta) P25(a) + t/2 + a mu0 + (25-a) mu1 + (M-25) mu_out (coupled corollary).
    std::map<std::tuple<std::string, std::string, std::string>, Q> bounds;
    for (const js::Value& b : rec.at("bounds").arr)
        bounds[{b.at("lo").as_str(), b.at("hi").as_str(), b.at("alpha").as_str()}] = fraction_of(b.at("m"));
    require(bounds.size() == 3 && js::equal(get_or_null(rec, "dmax"), js::Value::str("12247449/5000000")), "coupled kernel bounds have unexpected ranges");
    auto B = [&](const char* lo, const char* hi, const char* alpha) -> const Q& {
        auto it = bounds.find({lo, hi, alpha});
        if (it == bounds.end()) throw py::KeyError(std::string("('") + lo + "', '" + hi + "', '" + alpha + "')");
        return it->second;
    };
    const Q mu0 = B("2", "20161/10000", "theta");
    const Q mu1 = B("20161/10000", "22403/10000", "theta");
    const Q mu_out = B("23/10", "12247449/5000000", "1");
    Q theta = fraction_of(rec.at("theta")), t6 = fraction_of(rec.at("t"));
    require(Q(0) < theta && theta <= Q(1), "coupled kernel theta out of range");
    auto coupled_bound = [&](const std::vector<Q>& p, int M) {
        std::vector<Q> vals;
        for (int a = 0; a < 26; a++) {
            Q deletion = p[(size_t)a] + Q(M - 25) * s30;
            Q kernel = (Q(1) - theta) * p[(size_t)a] + t6 / Q(2) + Q(a) * mu0 + Q(25 - a) * mu1 + Q(M - 25) * mu_out;
            vals.push_back(kernel < deletion ? kernel : deletion);
        }
        return qmax(vals);
    };
    for (int M : {27, 28}) {
        Q bound = coupled_bound(prefix, M);
        require(G(("M=" + std::to_string(M)).c_str(), "coupled compact prefix") >= bound, "M=" + std::to_string(M) + " coupled branch is below the recomputed bound");
    }
    // Prefix entry 23 is not needed. With the base bound B25(23) in its place, entry 22 (lowered by the
    // final graph credit) stays the prefix maximum and both coupled branches stay below the final M=26 value.
    js::Value census = json_loads_bytes(util::read_file(CENSUS));
    std::vector<Q> w;
    for (const js::Value& x : census.at("weights").arr) w.push_back(fraction_of(x));
    bool positive = true;
    for (const Q& x : w) if (!(x > Q(0))) positive = false;
    require(w.size() == 4 && positive, "payment weights must be four positive rationals");
    auto pay = [&](long E, long W, long T) {
        return w[0] * Q(20 * E - W + T - 696) + w[1] * Q(E - 38) + w[2] * Q(W) + w[3] * Q(T);
    };
    require(fraction_of(census.at("new_credit")) == pay(61, 287, 13), "census credit is not the payment at (61,287,13)");
    Q delta = pay(61, 285, 13) - pay(61, 287, 13);
    require(delta > Q(0) && prefix[23] <= B25[23], "unexpected credit increase or entry 23");
    std::vector<Q> plain;
    for (size_t a = 0; a < 26; a++) plain.push_back(a == 23 ? B25[23] : prefix[a]);
    Q top = prefix[22] - delta;
    {
        bool ok = true;
        for (size_t a = 0; a < 26; a++) if (a != 22 && !(plain[a] < top)) ok = false;
        require(ok, "entry 22 is not the maximum without the entry-23 refinement");
    }
    for (int M : {27, 28}) {
        Q alternative = coupled_bound(plain, M);
        require(alternative < top + cap26, "M=" + std::to_string(M) + " needs the entry-23 refinement");
    }
    js::Value summary = js::Value::object();
    plain[22] = top;
    got[{"M=25", "compact prefix"}] = qmax(plain);
    got[{"M=26", "compact prefix"}] = qmax(plain) + s30;
    for (int count : {27, 28}) got[{"M=" + std::to_string(count), "coupled compact prefix"}] = coupled_bound(plain, count);
    Q paper_cap = top + s30;
    js::Value levels = js::Value::array();
    for (const auto& row : got) {
        bool winner = row.first == std::make_pair(std::string("M=26"),std::string("compact prefix"));
        require(winner ? row.second == paper_cap : row.second < paper_cap, "wrong rational-cap branch maximum");
        js::Value level = js::Value::object();
        level.set("group",js::Value::str(row.first.first));
        level.set("case",js::Value::str(row.first.second));
        level.set("upper",js::Value::str(row.second.str()));
        levels.push(level);
    }
    Arb unit=pow(Arb::pi(),2)/2;
    Arb volume=unit*9/4-Arb::from_fmpq(paper_cap);
    require(volume>0 && unit/volume<Arb::from_fmpq(Q::parse("0.628071145232134")),"paper rational cap misses strict ceiling");
    summary.set("rational_branch_upper_bounds", levels);
    summary.set("rational_cap",js::Value::str(s30.str()));
    summary.set("winning_group",js::Value::str("M=26"));
    summary.set("winning_prefix_count",js::Value::integer(22));
    summary.set("volume",js::Value::str(volume.str()));
    summary.set("density",js::Value::str((unit/volume).str()));
    summary.set("status", js::Value::str("D4_BASE_LINK_PASS"));
    summary.set("base_branches_matched", js::Value::integer((long long)expected.size()));
    summary.set("prefix_entries_matched", js::Value::integer(24));
    summary.set("compact_branches_checked", js::Value::integer(2));
    summary.set("coupled_branches_checked", js::Value::integer(2));
    summary.set("entry23_refinement_needed", js::Value::boolean(false));
    summary.set("coupled_kernel_sha256", js::Value::str(digest));
    js::DumpOptions o;
    o.indent = 2;
    std::cout << js::dump(summary, o) << std::endl;
    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment();
        return link_base_main(argc, argv);
    });
}
