// Mirrors verify/order_stat/test_verifier.py: negative controls for verify_order_stat.
// Each control damages a copy of the certificate OS29 and requires the checker to exit nonzero
// with the expected message. Two positive controls must pass: the unmodified certificate, and a
// copy scaled by theta = 1/2 whose bound uses alpha = "theta".
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyfloat.hpp"
#include "rational.hpp"
#include "testkit.hpp"
#include "util.hpp"

namespace {

using d4::testkit::contains_ci;
using d4::testkit::pad_right;
using d4::testkit::tail;
using py::Q;

std::string g_tmp;
std::string g_verifier;
std::vector<std::string> FAILED;
int COUNT_PASS = 0, COUNT_REJECT = 0;
int g_file = 0;

d4::testkit::RunResult run_verifier(const std::string& cert_text) {
    std::string path = g_tmp + "/cert_" + std::to_string(g_file++) + ".json";
    d4::testkit::write_text(path, cert_text);
    auto r = d4::testkit::run_capture({g_verifier, path}, g_tmp);
    d4::testkit::remove_if_exists(path);
    return r;
}

void expect_fail(const std::string& label, const std::string& cert_text, const std::string& expected) {
    auto res = run_verifier(cert_text);
    bool ok = res.code != 0 && contains_ci(res.output, expected);
    COUNT_REJECT++;
    std::cout << "  " << pad_right(label, 28) << " exit " << res.code << " (must be nonzero, with: " << expected << ")" << std::endl;
    if (!ok) {
        FAILED.push_back(label);
        std::cout << tail(res.output, 600) << std::endl;
    }
}

void expect_fail(const std::string& label, const js::Value& cert, const std::string& expected) {
    expect_fail(label, d4::testkit::dumps(cert), expected);
}

void expect_pass(const std::string& label, const js::Value& cert) {
    auto res = run_verifier(d4::testkit::dumps(cert));
    COUNT_PASS++;
    std::cout << "  " << pad_right(label, 28) << " exit " << res.code << " (must be 0)" << std::endl;
    if (res.code != 0) {
        FAILED.push_back(label);
        std::cout << tail(res.output, 600) << std::endl;
    }
}

Q fr_of(const js::Value& v) { return v.is_int() ? d4::fraction_of_int(v) : Q::parse(v.s); }

js::Value S(const Q& q) { return js::Value::str(q.str()); }

// scaled(cert, theta)
js::Value scaled(const js::Value& cert, const Q& theta) {
    js::Value c = cert;
    c.set("theta", S(theta));
    js::Value A = js::Value::array();
    for (const js::Value& mat : cert.at("A").arr) {
        js::Value m = js::Value::array();
        for (const js::Value& row : mat.arr) {
            js::Value r = js::Value::array();
            for (const js::Value& x : row.arr) r.push(S(theta * fr_of(x)));
            m.push(r);
        }
        A.push(m);
    }
    c.set("A", A);
    js::Value z = js::Value::array();
    for (const js::Value& x : cert.at("z").arr) z.push(S(theta * fr_of(x)));
    c.set("z", z);
    c.set("t", S(theta * fr_of(cert.at("t"))));
    js::Value bounds = js::Value::array();
    for (const js::Value& b : cert.at("bounds").arr) {
        js::Value nb = b;
        nb.set("alpha", js::Value::str("theta"));
        nb.set("m", S(theta * fr_of(b.at("m"))));
        bounds.push(nb);
    }
    c.set("bounds", bounds);
    return c;
}

int test_verifier_main() {
    std::string pkg = d4::package_root();
    g_verifier = util::join(util::self_exe_dir(), "verify_order_stat");
    d4::testkit::TempDir tmp;
    g_tmp = tmp.path();
    js::Value base = d4::testkit::load_json(util::join(pkg, "data/order_stat/OS29.json"));
    js::Value half = scaled(base, Q(1, 2));
    std::cout << "controls for verify_order_stat" << std::endl;

    expect_pass("unmodified", base);
    expect_pass("scaled_theta_half", half);

    js::Value c = base;
    c.set("t", js::Value::real(fr_of(c.at("t")).to_double()));
    expect_fail("float_input", c, "expected int or rational string");

    c = base;
    c.at("bounds").at(0).set("m", js::Value::real(fr_of(c.at("bounds").at(0).at("m")).to_double()));
    expect_fail("float_bound", c, "expected int or rational string");

    c = base;
    c.at("A").at(1).at(0).at(1) = S(fr_of(c.at("A").at(1).at(0).at(1)) + Q(1, 1000));
    expect_fail("asymmetric_Ak", c, "not symmetric");

    c = base;
    c.at("A").at(1).at(0).at(0) = js::Value::str("-1/1000");
    expect_fail("non_psd_Ak", c, "failed exact rational LDL^T");

    c = base;
    c.set("t", S(fr_of(c.at("t")) - Q(1, 100)));
    expect_fail("bordered_t_too_small", c, "[[A[0], z], [z^T, t]] failed");

    // K raised by 1/10 everywhere (A_0[0][0] is the coefficient of the constant); t raised to keep positivity
    c = base;
    c.at("A").at(0).at(0).at(0) = S(fr_of(c.at("A").at(0).at(0).at(0)) + Q(1, 10));
    c.set("t", S(fr_of(c.at("t")) + Q(10)));
    expect_fail("violated_pair_inequality", c, "pair B&B");

    c = base;
    c.at("bounds").at(0).set("m", S(fr_of(c.at("bounds").at(0).at("m")) - Q(1, 100)));
    expect_fail("lowered_bound_alpha_1", c, "1D check");

    c = half;
    c.at("bounds").at(0).set("m", S(fr_of(c.at("bounds").at(0).at("m")) - Q(1, 100)));
    expect_fail("lowered_bound_alpha_theta", c, "1D check");

    // with theta = 1/2 the bound for alpha = 1 is larger than the stored one by S/2
    c = half;
    c.at("bounds").at(0).set("alpha", js::Value::str("1"));
    expect_fail("alpha_1_on_theta_bound", c, "1D check");

    c = base;
    c.set("theta", js::Value::str("101/100"));
    expect_fail("theta_above_1", c, "theta must be in (0, 1]");

    c = base;
    c.set("theta", js::Value::str("0"));
    expect_fail("theta_zero", c, "theta must be in (0, 1]");

    c = base;
    c.set("dmax", js::Value::str("3"));
    expect_fail("dmax_at_least_sqrt8", c, "dmax^2 must be < 8");

    c = base;
    c.at("bounds").at(0).set("hi", js::Value::str("5/2"));
    expect_fail("bound_outside_range", c, "out of [2,");

    c = base;
    c.at("bounds").at(0).set("alpha", js::Value::str("2"));
    expect_fail("unknown_alpha", c, "alpha must be");

    c = base;
    c.set("bounds", js::Value::array());
    expect_fail("no_bounds", c, "bounds must be a nonempty list");

    c = base;
    c.at("A").arr.pop_back();
    expect_fail("wrong_number_of_matrices", c, "A must be a list of length");

    c = base;
    {
        js::Value dup = c.at("bounds").at(0);
        dup.set("lo", js::Value::str("2/1"));
        c.at("bounds").push(dup);
    }
    expect_fail("duplicate_radial_interval", c, "duplicate radial interval and alpha");
    expect_fail("duplicate_json_field", "{\"t\":0," + d4::testkit::dumps(base).substr(1), "duplicate JSON field 't'");
    expect_fail("nonfinite_json_constant", "{\"unused\":NaN," + d4::testkit::dumps(base).substr(1), "nonfinite JSON constant NaN");

    if (!FAILED.empty()) {
        std::string s = "ORDER-STAT CONTROL CHECK FAILED: ";
        for (size_t i = 0; i < FAILED.size(); i++) s += (i ? ", " : "") + FAILED[i];
        std::cout << s << std::endl;
        return 1;
    }
    std::cout << "ALL ORDER-STAT CONTROLS BEHAVED AS REQUIRED (" << COUNT_PASS << " passes, " << COUNT_REJECT << " rejections)" << std::endl;
    return 0;
}

}  // namespace

int main() {
    return d4::guarded_main([] {
        d4::init_environment();
        return test_verifier_main();
    });
}
