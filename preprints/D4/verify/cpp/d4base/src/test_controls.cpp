// Mirrors verify/truncated_cell/test_controls.py: controls for verify_typed.
// Negative controls damage a copy of the certificate G25w_a22 and require exit code 1 with the
// expected message. Positive controls: the unmodified copy must pass, and the pair inequality of
// G25w_a22 is evaluated in floating point at random admissible points, where it must hold.
// The bern.check_upper regressions replace unittest.mock.patch with the Hooks of bern.hpp.
#include <cfenv>
#include <cmath>
#include <iostream>
#include <limits>
#include <string>

#if defined(__x86_64__) || defined(_M_X64)
#include <xmmintrin.h>
#endif

#include "bern.hpp"
#include "d4common.hpp"
#include "d4main.hpp"
#include "geom.hpp"
#include "pyfloat.hpp"
#include "pynum.hpp"
#include "pyrandom.hpp"
#include "rational.hpp"
#include "testkit.hpp"
#include "typed.hpp"
#include "util.hpp"

namespace {

using d4::testkit::contains_ci;
using d4::testkit::pad_right;
using d4::testkit::tail;
using py::Q;

const double INF = std::numeric_limits<double>::infinity();
const double NaN = std::numeric_limits<double>::quiet_NaN();

std::vector<std::string> FAILED;
int COUNT_PASS = 0, COUNT_REJECT = 0;
std::string g_tmp, g_verifier, g_pkg;
const std::string FAM_VEC = "[[22,3]]";

Q fr_of(const js::Value& v) { return v.is_int() ? d4::fraction_of_int(v) : Q::parse(v.s); }
js::Value S(const Q& q) { return js::Value::str(q.str()); }

d4::testkit::RunResult run(const std::string& cert_text, const std::string& vectors, const std::string& name) {
    std::string p = g_tmp + "/" + name + ".json";
    d4::testkit::write_text(p, cert_text);
    return d4::testkit::run_capture({g_verifier, p, vectors, g_tmp + "/" + name + ".out.json"}, g_tmp);
}

void reject(const std::string& name, const std::string& cert_text, const std::string& vectors, const std::string& expected) {
    auto res = run(cert_text, vectors, name);
    COUNT_REJECT++;
    bool ok = res.code == 1 && contains_ci(res.output, expected) && !util::exists(g_tmp + "/" + name + ".out.json");
    std::cout << "  " << pad_right(name, 28) << " exit " << res.code << " (must be 1, with: " << expected << ")" << std::endl;
    if (!ok) {
        FAILED.push_back(name);
        std::cout << tail(res.output, 600) << std::endl;
    }
}
void reject(const std::string& name, const js::Value& cert, const std::string& vectors, const std::string& expected) {
    reject(name, d4::testkit::dumps(cert), vectors, expected);
}

void accept(const std::string& name, const js::Value& cert, const std::string& vectors) {
    auto res = run(d4::testkit::dumps(cert), vectors, name);
    COUNT_PASS++;
    std::cout << "  " << pad_right(name, 28) << " exit " << res.code << " (must be 0)" << std::endl;
    if (res.code != 0) {
        FAILED.push_back(name);
        std::cout << tail(res.output, 600) << std::endl;
    }
}

js::Value shift_W(const js::Value& cert, long index, const Q& delta) {
    js::Value c = cert;
    js::Value& w = c.at("constants").at("W").at(index);
    w = S(fr_of(w) + delta);
    return c;
}
js::Value shift_key(const js::Value& cert, const std::string& group, const std::string& key, const Q& delta) {
    js::Value c = cert;
    js::Value& w = c.at("constants").at(group).at(key);
    w = S(fr_of(w) + delta);
    return c;
}

// float evaluation of P + lam psi + lam psi + beta <= Pi at random admissible points
bool sampled_pair_inequality(const js::Value& cert, int samples = 20000) {
    namespace T = d4::typed;
    T::Loaded L = T::load(cert);
    long M = cert.at("M").as_i64();
    int q = (int)cert.at("q").as_i64();
    std::vector<long> ks;
    for (const js::Value& k : cert.at("ks").arr) ks.push_back(k.as_i64());
    d4::PyRandom rng(1);
    double worst = -1.0;
    // beta.items() in the order of the certificate's "beta" object
    const js::Value& beta_json = cert.at("constants").at("beta");
    for (const std::string& key_text : beta_json.keys) {
        size_t comma = key_text.find(',');
        std::array<int, 2> key = {std::stoi(key_text.substr(0, comma)), std::stoi(key_text.substr(comma + 1))};
        const Q& b = L.beta.at(key);
        int s = key[0], t = key[1];
        T::PairTensor C = T::pair_tensor(L.ec, L.AR, ks, q, key);
        std::vector<double> Cf;
        for (const Q& x : C.c) Cf.push_back(x.to_double());
        double los = L.ec.lo[(size_t)s].to_double(), his = L.ec.hi[(size_t)s].to_double();
        double lot = L.ec.lo[(size_t)t].to_double(), hit = L.ec.hi[(size_t)t].to_double();
        for (int n = 0; n < samples; n++) {
            double ud = rng.uniform(los, his);
            double items_d[3] = {los, his, ud};
            double d = items_d[rng.choice_index(3)];
            double ue = rng.uniform(lot, hit);
            double items_e[3] = {lot, hit, ue};
            double e = items_e[rng.choice_index(3)];
            double top = d4::geom::amax(d, e);
            double u1 = rng.uniform(-1.0, top);
            double u2 = top - 0.2 * py::pow(rng.random(), 3.0);
            double items_u[3] = {top, u1, u2};
            double u = items_u[rng.choice_index(3)];
            double td = py::div(2 * d - los - his, his - los), te = py::div(2 * e - lot - hit, hit - lot);
            std::vector<double> terms;
            for (int a = 0; a < C.na; a++)
                for (int i = 0; i < q; i++)
                    for (int j = 0; j < q; j++)
                        terms.push_back(Cf[((size_t)a * (size_t)q + (size_t)i) * (size_t)q + (size_t)j] * py::pow(u, (double)a) *
                                        py::pow(td, (double)i) * py::pow(te, (double)j));
            double P = d4::py_sum(terms);                      // Python sum(): compensated for floats
            double ps = py::div(d4::geom::S(d) - d4::geom::S(his), (double)(M - 1));
            double pt = py::div(d4::geom::S(e) - d4::geom::S(hit), (double)(M - 1));
            worst = d4::pymax(worst, P + L.lam[(size_t)s].to_double() * ps + L.lam[(size_t)t].to_double() * pt + b.to_double() -
                                         d4::geom::Pi(d / 2, e / 2, u));
        }
    }
    std::cout << "  sampled pair inequality: largest left side minus Pi = " << py::format_e(worst, 3) << " (must be at most 1e-9)" << std::endl;
    return worst <= 1e-9;
}

void nonfinite_controls() {
    using namespace d4::bern;
    const std::array<long, 3> shape = {3, 3, 3};
    std::vector<double> zeros(27, 0.0), nans(27, NaN);
    std::array<std::array<double, 2>, 3> box = {{{-1.0, 0.5}, {-1.0, 0.5}, {-1.0, 0.5}}};
    std::array<std::array<double, 2>, 3> inf_box = {{{-1.0, INF}, {-1.0, INF}, {-1.0, INF}}};
    struct Case { const char* label; const std::vector<double>* coeff; std::array<std::array<double, 2>, 3> domain; double target; };
    for (const Case& cs : {Case{"NaN coefficient", &nans, box, 0.0}, Case{"infinite endpoint", &zeros, inf_box, 0.0},
                           Case{"NaN target", &zeros, box, NaN}}) {
        auto r = check_upper(*cs.coeff, shape, cs.domain, cs.target);
        if (r.ok || r.reason.find("nonfinite") == std::string::npos) FAILED.push_back(cs.label);
    }
    {
        Hooks hooks;
        hooks.det_bern = [&](const std::vector<double>&, const std::vector<double>&, size_t, int, bool) { return nans; };   // tensor[None] + nan
        auto r = check_upper(zeros, shape, box, 0.0, "", 6000000, DEFAULT_MIN_WIDTH, 2000, 24, &hooks);
        if (r.ok || r.reason.find("nonfinite") == std::string::npos) FAILED.push_back("NaN determinant");
    }
    for (double value : {NaN, INF, -INF}) {
        Hooks hooks;
        hooks.box_bounds = [&](const std::vector<double>&, const std::vector<double>&, const std::vector<double>&, size_t, int,
                               bool, double, int, double) {
            BoxBounds bb;
            bb.feas = {0};
            bb.ub = {value};
            bb.dmin = {0.0};
            return bb;
        };
        auto r = check_upper(zeros, shape, box, 0.0, "", 6000000, DEFAULT_MIN_WIDTH, 2000, 24, &hooks);
        if (r.ok || r.reason.find("nonfinite") == std::string::npos)
            FAILED.push_back("nonfinite upper bound " + py::float_repr(value));
    }
    if (FAILED.empty()) std::cout << "7 nonfinite triple regressions rejected as required" << std::endl;
}

Q floor_q(const Q& x) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_fdiv_q(z, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

Q comb_q(long n, long k) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_bin_uiui(z, (ulong)n, (ulong)k);
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

void rounding_and_domain_controls() {
    using namespace d4::bern;
    const int degree = 8;
    const Q lo(-1), hi(1, 2);
    const Q quantum = Q(1) / Q(2).pow(1074);
    std::vector<Q> linear, square;
    for (int i = 0; i <= degree; i++) linear.push_back(lo + (hi - lo) * Q(i, degree));
    for (int i = 0; i <= degree; i++)
        square.push_back((lo * lo * comb_q(degree - i, 2) + lo * hi * Q(i) * Q(degree - i) + hi * hi * comb_q(i, 2)) / comb_q(degree, 2));
    const size_t side = (size_t)degree + 1;
    std::vector<Q> coeff(side * side * side);
    auto ci = [&](size_t i, size_t j, size_t k) -> Q& { return coeff[(i * side + j) * side + k]; };
    for (size_t i = 0; i < side; i++)
        for (size_t j = 0; j < side; j++)
            for (size_t k = 0; k < side; k++) {
                Q det = Q(1) + Q(2) * linear[i] * linear[j] * linear[k] - square[i] - square[j] - square[k];
                ci(i, j, k) = -floor_q(det + Q(1, 2));
            }
    Q point[3] = {Q(0), Q(-3, 5), Q(-4, 5)};
    Q prod = point[0] * point[1] * point[2];
    Q det = Q(1) + Q(2) * prod - (point[0] * point[0] + point[1] * point[1] + point[2] * point[2]);
    std::vector<std::vector<Q>> weights(3);
    for (int c = 0; c < 3; c++) {
        Q t = (point[c] - lo) / (hi - lo);
        for (int i = 0; i <= degree; i++) weights[(size_t)c].push_back(comb_q(degree, i) * t.pow(i) * (Q(1) - t).pow(degree - i));
    }
    Q value(0);
    for (size_t i = 0; i < side; i++)
        for (size_t j = 0; j < side; j++)
            for (size_t k = 0; k < side; k++) value += ci(i, j, k) * weights[0][i] * weights[1][j] * weights[2][k];
    std::array<std::array<double, 2>, 3> box = {{{lo.to_double(), hi.to_double()}, {lo.to_double(), hi.to_double()}, {lo.to_double(), hi.to_double()}}};
    const double quantum_f = quantum.to_double();
    std::vector<double> scaled;
    for (const Q& c : coeff) scaled.push_back(c.to_double() * quantum_f);
    auto r = check_upper(scaled, {(long)side, (long)side, (long)side}, box, 0.0, "", 1);
    Q expected_value = Q::parse("1727402865402152642404") / Q::parse("43095327221832275390625");
    if (det != Q(0) || value != expected_value || r.ok || r.reason.find("more than 1 boxes") == std::string::npos)
        FAILED.push_back("finite subnormal false pass");

    const double tiny = quantum_f;
    std::vector<double> constant = {1.0};
    const double high = std::nextafter(0.75, 1.0);
    std::vector<double> asymmetric(8, 0.0);
    asymmetric[(0 * 2 + 1) * 2 + 1] = 1.0;
    struct Case {
        const char* label;
        const std::vector<double>* tensor;
        long side;
        std::array<std::array<double, 2>, 3> domain;
        const char* sym;
        const char* expected;
    };
    std::array<std::array<double, 2>, 3> d1 = {{{0.5, high}, {0.0, 0.125}, {0.0, 0.125}}};
    std::array<std::array<double, 2>, 3> d2 = {{{0.0, tiny}, {0.0, tiny}, {0.0, tiny}}};
    std::array<std::array<double, 2>, 3> d3 = {{{-1.0, 2.0}, {-1.0, 2.0}, {-1.0, 2.0}}};
    std::array<std::array<double, 2>, 3> d4_ = {{{-1.0, 0.0}, {-1.0, 0.5}, {-1.0, 0.5}}};
    for (const Case& cs : {Case{"rounded midpoint", &constant, 1, d1, "", "inexact triple midpoint"},
                           Case{"underflowed midpoint", &constant, 1, d2, "", "inexact triple midpoint"},
                           Case{"out-of-range correlation", &constant, 1, d3, "", "invalid triple correlation box"},
                           Case{"noncube with symmetry", &constant, 1, d4_, "all", "requires a cube"},
                           Case{"asymmetric tensor", &asymmetric, 2, box, "all", "requires a cube"}}) {
        auto rr = check_upper(*cs.tensor, {cs.side, cs.side, cs.side}, cs.domain, 0.0, cs.sym, 6000000, 0.0);
        if (rr.ok || rr.reason.find(cs.expected) == std::string::npos) FAILED.push_back(cs.label);
    }
    if (!check_upper(constant, {1, 1, 1}, box, 1.0).ok) FAILED.push_back("degree-zero positive control");
    std::vector<double> split_input = {0.0, tiny};     // shape (1, 2, 1, 1)
    std::vector<double> left, right;
    split(split_input, 1, {2, 1, 1}, 0, true, left, right);
    Q a = Q::from_double(left[1]), b = Q::from_double(right[0]);
    if ((a < b ? a : b) < quantum / Q(2)) FAILED.push_back("subnormal split upper bound");
    if (FAILED.empty()) std::cout << "8 triple rounding and domain controls behaved as required" << std::endl;
}

// require_ieee_environment must reject a changed rounding mode and flush-to-zero, and accept the default state. Each control
// changes the state, calls the check, and restores the state before anything else runs.
bool environment_rejected() {
    try {
        d4::require_ieee_environment();
    } catch (const py::RuntimeError&) {
        return true;
    }
    return false;
}

void fp_environment_controls() {
    const size_t before = FAILED.size();
    if (environment_rejected()) FAILED.push_back("default floating-point environment rejected");
    const int old_mode = std::fegetround();
    int controls = 0;
    for (int mode : {FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO}) {
        if (std::fesetround(mode) != 0) {
            FAILED.push_back("rounding mode cannot be set here");
            continue;
        }
        const bool rejected = environment_rejected();
        std::fesetround(old_mode);
        controls++;
        if (!rejected) FAILED.push_back("changed rounding mode accepted: " + std::to_string(mode));
    }
#if defined(__x86_64__) || defined(_M_X64)
    for (unsigned bit : {0x8000u, 0x0040u}) {   // MXCSR FTZ, DAZ
        const unsigned csr = _mm_getcsr();
        _mm_setcsr(csr | bit);
        const bool rejected = environment_rejected();
        _mm_setcsr(csr);
        controls++;
        if (!rejected) FAILED.push_back("MXCSR flush bit accepted: " + std::to_string(bit));
    }
#elif defined(__aarch64__)
    for (unsigned long long bit : {1ull << 24, 1ull << 0}) {   // FPCR FZ, FIZ
        unsigned long long fpcr;
        __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
        __asm__ volatile("msr fpcr, %0" : : "r"(fpcr | bit));
        unsigned long long after;
        __asm__ volatile("mrs %0, fpcr" : "=r"(after));
        const bool rejected = environment_rejected();
        __asm__ volatile("msr fpcr, %0" : : "r"(fpcr));
        if ((after & bit) == 0) continue;   // this CPU does not implement the bit (FIZ is optional): the environment did not change
        controls++;
        if (!rejected) FAILED.push_back("FPCR flush bit accepted: " + std::to_string(bit));
    }
#endif
    if (environment_rejected()) FAILED.push_back("floating-point environment not restored");
    if (FAILED.size() == before) std::cout << controls << " floating-point environment controls behaved as required" << std::endl;
}

int test_controls_main() {
    g_pkg = d4::package_root();
    g_verifier = util::join(util::self_exe_dir(), "verify_typed");
    nonfinite_controls();
    rounding_and_domain_controls();
    fp_environment_controls();
    js::Value fam = d4::testkit::load_json(util::join(g_pkg, "data/families/G25w_a22_0.cert.json"));
    std::cout << "controls for verify_typed" << std::endl;
    {
        d4::testkit::TempDir tmp;
        g_tmp = tmp.path();
        accept("unmodified_family", fam, FAM_VEC);
        COUNT_PASS++;
        if (!sampled_pair_inequality(fam)) FAILED.push_back("sampled_pair_inequality");

        // constants on the wrong side by 1e-6 (beta is within about 5e-8 of the largest value the check accepts)
        const Q e6(1, 1000000);
        reject("beta_00_too_large", shift_key(fam, "beta", "0,0", e6), FAM_VEC, "beta is too large");
        reject("beta_01_too_large", shift_key(fam, "beta", "0,1", e6), FAM_VEC, "beta is too large");
        reject("beta_11_too_large", shift_key(fam, "beta", "1,1", e6), FAM_VEC, "beta is too large");
        reject("kappa_000_too_small", shift_key(fam, "kappa", "0,0,0", -e6), FAM_VEC, "kappa is too small");
        reject("kappa_011_too_small", shift_key(fam, "kappa", "0,1,1", -e6), FAM_VEC, "kappa is too small");
        reject("W_0_too_small", shift_W(fam, 0, -e6), FAM_VEC, "is too small");
        reject("kappa_001_too_small", shift_key(fam, "kappa", "0,0,1", -e6), FAM_VEC, "kappa is too small");
        reject("kappa_111_too_small", shift_key(fam, "kappa", "1,1,1", -e6), FAM_VEC, "kappa is too small");
        reject("W_1_too_small", shift_W(fam, 1, -e6), FAM_VEC, "is too small");

        // malformed input
        reject("vector_total_wrong", fam, "[[22,2]]", "does not have");
        reject("vector_negative", fam, "[[26,-1]]", "does not have");
        reject("vectors_empty", fam, "[]", "nonempty list");
        js::Value c = fam;
        c.at("lam").at(1) = js::Value::str("2");
        reject("lambda_above_1", c, FAM_VEC, "lam_s > 1");
        c = fam;
        c.at("L").at(0).at(0).at(0).at(0) = js::Value::real(0.5);
        reject("noninteger_F_factor", c, FAM_VEC, "must be integers");
        c = fam;
        c.at("LR").at(0).at(0).at(0) = js::Value::real(0.5);
        reject("noninteger_A_factor", c, FAM_VEC, "must be integers");
        c = fam;
        c.at("hi").at(1) = js::Value::str("5/2");
        reject("type_range_too_big", c, FAM_VEC, "hi^2 < 6");
        c = fam;
        c.set("q", js::Value::integer(1));
        reject("q_not_supported", c, FAM_VEC, "q must be 2");
        c = fam;
        c.set("M", js::Value::integer(26));
        reject("M_differs_from_vector", c, FAM_VEC, "does not have");
        c = fam;
        c.at("constants").at("beta").erase("0,1");
        reject("missing_beta", c, FAM_VEC, "a needed beta is missing");
        c = fam;
        c.at("constants").at("kappa").erase("0,0,1");
        reject("missing_kappa", c, FAM_VEC, "a needed kappa is missing");
        c = fam;
        c.at("constants").at("W").at(0) = js::Value::real(fr_of(c.at("constants").at("W").at(0)).to_double());
        reject("float_constant", c, FAM_VEC, "expected an integer or a rational string");
        c = fam;
        c.erase("constants");
        reject("no_constants", c, FAM_VEC, "constants missing");
        c = fam;
        c.at("LR").arr.pop_back();
        reject("missing_A_factor", c, FAM_VEC, "LR must have one matrix per entry of ks");
        reject("duplicate_vector", fam, "[[22,3],[22,3]]", "duplicate count vector");
        reject("duplicate_json_field", "{\"M\":0," + d4::testkit::dumps(fam).substr(1), FAM_VEC, "duplicate JSON field 'M'");
        reject("nonfinite_json_constant", "{\"unused\":Infinity," + d4::testkit::dumps(fam).substr(1), FAM_VEC, "nonfinite JSON constant Infinity");
    }
    if (!FAILED.empty()) {
        std::string s = "TYPED CONTROL CHECK FAILED: ";
        for (size_t i = 0; i < FAILED.size(); i++) s += (i ? ", " : "") + FAILED[i];
        std::cout << s << std::endl;
        return 1;
    }
    std::cout << "ALL TYPED CONTROLS BEHAVED AS REQUIRED (" << COUNT_PASS << " passes, " << COUNT_REJECT << " rejections)" << std::endl;
    return 0;
}

}  // namespace

int main() {
    return d4::guarded_main([] {
        d4::init_environment();
        return test_controls_main();
    });
}
