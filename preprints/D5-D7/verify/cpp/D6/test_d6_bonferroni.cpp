// C++ port of verify/D6/test_d6_bonferroni.py: geometry identities, the E6 72-root star sanity check,
// the symmetric-tensor contractions and the certificate negative controls.
//   test_d6_bonferroni CERT_PATH
//   test_d6_bonferroni CERT_PATH --report-integrals   print the Arb enclosures of the integrals, one JSON line each
//
// Difference from the Python: scipy.integrate.quad and tplquad are replaced by rigorous Arb integrals
// (acb_calc_integrate, D6/arbquad6.hpp). Each integral is the same exact quantity after an exact
// change of variables that makes the integrand analytic on the whole path:
//   S_6 cross-section:  int_{d/2}^{R} (8 pi^2/15)(R^2 - x^2)^(5/2) dx, x = R - L t^2, L = R - d/2,
//       = (8 pi^2/15) 2 L^(7/2) int_0^1 t^6 (2R - L t^2)^(5/2) dt.
//   triple overlap at d = (2,2,2), u = 1/2: (4 pi/3) sqrt(2) times the integral over the orthant s >= 0
//       of max(0, P(s))^(3/2), P = 1/10 - t - q(s), t = s1+s2+s3, q = 3/2 t^2 - 4 e2(s). With s = r sigma
//       (sigma in the triangle sum = 1; ds = r^2 dr dsigma), P = 1/10 - r - Q r^2 with Q = 3/2 - 4 e2(sigma),
//       and the r integral over [0, r*], r* = (1/5)/(1 + sqrt(1 + 2Q/5)), is taken with r = r*(1 - v^2).
// An inequality on the resulting ball is a proof, not a tolerance check on a float. The Python
// tolerances (1e-13 for S_6) and inequalities (ub_simp > exact, ub_simp < 1.15 exact) are kept.
#include <flint/acb.h>
#include <flint/fmpq.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <iostream>
#include <set>

#include <stdlib.h>
#include <unistd.h>

#include "../common/cli.hpp"
#include "../common/json.hpp"
#include "../common/polylemma.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"
#include "arbquad6.hpp"
#include "d6.hpp"

using namespace d6;
using js::Value;
using py::require;

static const slong INT_PREC = 128;  // working precision of the integrals; the balls are rigorous at any precision

// ---------- rigorous integrals ----------

static std::string ball_text(const Arb& x) {
    fmpz_t m, e;
    fmpz_init(m); fmpz_init(e);
    auto two = [&](const arf_t v) {
        arf_get_fmpz_2exp(m, e, v);
        char* a = fmpz_get_str(nullptr, 10, m);
        char* b = fmpz_get_str(nullptr, 10, e);
        std::string s = std::string(a) + "p" + b;
        flint_free(a);
        flint_free(b);
        return s;
    };
    std::string out = two(arb_midref(x.v)) + "r";
    arf_t r;
    arf_init(r);
    arf_set_mag(r, arb_radref(x.v));
    out += two(r);
    arf_clear(r);
    fmpz_clear(m); fmpz_clear(e);
    return out;
}

// int_{d/2}^{R} (8 pi^2/15)(R^2 - x^2)^(5/2) dx with R^2 = 8/5, for the binary64 d.
static Arb s6_cross_section_integral(double d) {
    Arb R = (Arb(8L) / Arb(5L)).sqrt();
    Arb L = R - Arb::from_double(0.5 * d);
    require(L > Arb(0L));
    Arb twoR = Arb(2L) * R;
    arbquad6::Integrand f = [&](acb_t out, const acb_t t, slong order, slong prec) {
        acb_t x, t2, t6;
        acb_init(x); acb_init(t2); acb_init(t6);
        acb_mul(t2, t, t, prec);
        acb_mul(t6, t2, t2, prec);
        acb_mul(t6, t6, t2, prec);                      // t^6
        acb_mul_arb(x, t2, L.v, prec);
        acb_neg(x, x);
        arb_add(acb_realref(x), acb_realref(x), twoR.v, prec);  // 2R - L t^2
        acb_t x2, s;
        acb_init(x2); acb_init(s);
        acb_mul(x2, x, x, prec);
        acb_sqrt_analytic(s, x, order != 0, prec);
        acb_mul(x2, x2, s, prec);                       // x^(5/2)
        acb_mul(out, t6, x2, prec);
        acb_clear(x); acb_clear(t2); acb_clear(t6); acb_clear(x2); acb_clear(s);
    };
    acb_t res;
    acb_init(res);
    arbquad6::integrate01(res, f, 90, INT_PREC);
    Arb out;
    require(arb_contains_zero(acb_imagref(res)));
    arb_set(out.v, acb_realref(res));
    acb_clear(res);
    Arb L72 = L * L * L * L.sqrt();  // L^(7/2)
    return (Arb(8L) * py::pow(Arb::pi(), 2L) / Arb(15L)) * Arb(2L) * L72 * out;
}

// The triple overlap volume at the equilateral configuration, as an Arb enclosure.
// I = (4 pi/3) sqrt(2) I_s, I_s = integral over the orthant of max(0, P)^(3/2), reduced exactly:
//   P = 1/10 - r - Q r^2 along s = r sigma, so the r integral is F(Q) = int_0^{r*} P^(3/2) r^2 dr, a function of
//   Q = 3/2 - 4 e2(sigma) = 1/6 + 2 rho^2 where rho is the distance of sigma from the centroid of the triangle
//   sum(sigma) = 1 (inradius r_in = 1/sqrt(6), circumradius 2 r_in), and ds = r^2 dr dsigma1 dsigma2,
//   dsigma1 dsigma2 = dA/sqrt(3). The circle of radius rho lies inside the triangle for rho <= r_in and has
//   length rho (2 pi - 6 acos(r_in/rho)) inside it for r_in <= rho <= 2 r_in. With rho = r_in x and
//   rho = r_in sec(theta), theta = pi tau/3:
//   sqrt(3) I_s = (pi/3) int_0^1 F((1+2x^2)/6) x dx
//               + (pi^2/9) int_0^1 F((1+2 sec^2 theta)/6) sec^2 theta tan theta (1 - tau) dtau.
//   F(Q) = 2 r*^3 (Q r*)^(3/2) int_0^1 v^4 (1-v^2)^2 (r*(2-v^2) + 1/Q)^(3/2) dv, r* = (1/5)/(1 + sqrt(1 + 2Q/5)),
//   from r = r*(1 - v^2) and P = Q (r* - r)(r + r* + 1/Q). Every integrand is analytic on its whole path.
static Arb triple_overlap_integral() {
    const slong prec = INT_PREC;
    auto F = [&](acb_t out, const acb_t Q, slong order) {
        acb_t tmp, root, rstar, invQ, Qr, p32, W;
        for (acb_t* z : {&tmp, &root, &rstar, &invQ, &Qr, &p32, &W}) acb_init(*z);
        acb_mul_si(tmp, Q, 2, prec);
        acb_div_si(tmp, tmp, 5, prec);
        acb_add_ui(tmp, tmp, 1, prec);                  // 1 + 2Q/5
        acb_sqrt_analytic(root, tmp, order != 0, prec);
        acb_add_ui(tmp, root, 1, prec);                 // 1 + sqrt(1 + 2Q/5)
        acb_set_si(rstar, 1);
        acb_div_si(rstar, rstar, 5, prec);
        acb_div(rstar, rstar, tmp, prec);               // r* = (1/5)/(1 + sqrt(1 + 2Q/5))
        acb_inv(invQ, Q, prec);
        acb_mul(Qr, Q, rstar, prec);
        arbquad6::Integrand g = [&](acb_t o, const acb_t v, slong ord, slong p) {
            acb_t v2, w, x, y;
            for (acb_t* z : {&v2, &w, &x, &y}) acb_init(*z);
            acb_mul(v2, v, v, p);
            acb_mul(w, v2, v2, p);                      // v^4
            acb_one(x);
            acb_sub(x, x, v2, p);
            acb_mul(x, x, x, p);                        // (1 - v^2)^2
            acb_mul(w, w, x, p);
            acb_set_si(y, 2);
            acb_sub(y, y, v2, p);
            acb_mul(y, y, rstar, p);
            acb_add(y, y, invQ, p);                     // r*(2 - v^2) + 1/Q
            arbquad6::pow_3_2(x, y, ord, p);
            acb_mul(o, w, x, p);
            for (acb_t* z : {&v2, &w, &x, &y}) acb_clear(*z);
        };
        arbquad6::integrate01(W, g, 70, prec, false, 4000);
        acb_mul(tmp, rstar, rstar, prec);
        acb_mul(tmp, tmp, rstar, prec);
        acb_mul_si(tmp, tmp, 2, prec);                  // 2 r*^3
        arbquad6::pow_3_2(p32, Qr, order, prec);
        acb_mul(tmp, tmp, p32, prec);
        acb_mul(out, tmp, W, prec);                     // F(Q)
        for (acb_t* z : {&tmp, &root, &rstar, &invQ, &Qr, &p32, &W}) acb_clear(*z);
    };
    // piece 1: Q = (1 + 2x^2)/6, weight x
    arbquad6::Integrand piece1 = [&](acb_t out, const acb_t x, slong order, slong p) {
        acb_t Q, f;
        acb_init(Q); acb_init(f);
        acb_mul(Q, x, x, p);
        acb_mul_si(Q, Q, 2, p);
        acb_add_ui(Q, Q, 1, p);
        acb_div_si(Q, Q, 6, p);
        F(f, Q, order);
        acb_mul(out, f, x, p);
        acb_clear(Q); acb_clear(f);
    };
    // piece 2: theta = pi tau / 3, Q = (1 + 2 sec^2 theta)/6, weight sec^2 theta tan theta (1 - tau)
    arbquad6::Integrand piece2 = [&](acb_t out, const acb_t tau, slong order, slong p) {
        acb_t theta, c, s, sec2, tan, Q, f, w;
        for (acb_t* z : {&theta, &c, &s, &sec2, &tan, &Q, &f, &w}) acb_init(*z);
        arb_t pi3;
        arb_init(pi3);
        arb_const_pi(pi3, p);
        arb_div_ui(pi3, pi3, 3, p);
        acb_mul_arb(theta, tau, pi3, p);
        acb_cos(c, theta, p);
        acb_sin(s, theta, p);
        acb_mul(sec2, c, c, p);
        acb_inv(sec2, sec2, p);
        acb_div(tan, s, c, p);
        acb_mul_si(Q, sec2, 2, p);
        acb_add_ui(Q, Q, 1, p);
        acb_div_si(Q, Q, 6, p);
        F(f, Q, order);
        acb_mul(w, sec2, tan, p);
        acb_one(c);
        acb_sub(c, c, tau, p);                          // 1 - tau
        acb_mul(w, w, c, p);
        acb_mul(out, f, w, p);
        arb_clear(pi3);
        for (acb_t* z : {&theta, &c, &s, &sec2, &tan, &Q, &f, &w}) acb_clear(*z);
    };
    acb_t r1, r2;
    acb_init(r1); acb_init(r2);
    arbquad6::integrate01(r1, piece1, 62, prec);
    arbquad6::integrate01(r2, piece2, 62, prec);
    require(arb_contains_zero(acb_imagref(r1)) && arb_contains_zero(acb_imagref(r2)));
    Arb a1, a2;
    arb_set(a1.v, acb_realref(r1));
    arb_set(a2.v, acb_realref(r2));
    acb_clear(r1); acb_clear(r2);
    Arb pi = Arb::pi();
    Arb sqrt3_Is = (pi / Arb(3L)) * a1 + (pi * pi / Arb(9L)) * a2;
    Arb Is = sqrt3_Is / Arb(3L).sqrt();
    return (Arb(4L) * pi / Arb(3L)) * Arb(2L).sqrt() * Is;
}

// ---------- the tests ----------

static void test_geometry(bool report) {
    Arb R_sq = Arb(8L) / Arb(5L);
    Arb R = R_sq.sqrt();
    for (double d : {2.0, 2.08, 2.25, 2.45}) {
        double s_arb = S6_arb_point(Arb::from_double(d), R).mid().to_double();
        Arb integral = s6_cross_section_integral(d);
        if (report) {
            std::cout << "{\"kind\":\"S6\",\"d\":\"" << py::float_hex(d) << "\",\"s_arb_mid\":\"" << py::float_hex(s_arb) << "\",\"integral\":\"" << ball_text(integral) << "\"}" << std::endl;
            continue;
        }
        require(abs(Arb::from_double(s_arb) - integral) < Arb::from_double(1e-13), "S_6 mismatch at d=" + py::float_repr(d) + ": " + py::float_repr(s_arb) + " vs " + integral.str());
    }
    if (report) {
        Arb exact_q = triple_overlap_integral();
        std::cout << "{\"kind\":\"triple\",\"integral\":\"" << ball_text(exact_q) << "\"}" << std::endl;
        return;
    }
    struct Case { double d1, d2, u; };
    for (const Case& c : {Case{2.02, 2.08, 0.45}, Case{2.0, 2.15, 0.35}, Case{2.05, 2.05, 0.5}}) {
        double eps = 1e-6;
        auto grad = Pi6_2_grad_arb_box(Arb::from_double(c.d1), Arb::from_double(c.d2), Arb::from_double(c.u), R);
        if (!grad) throw py::TypeError("cannot unpack non-iterable NoneType object");
        auto P = [&](double a, double b, double u) { return Pi6_2_arb_point(Arb::from_double(a), Arb::from_double(b), Arb::from_double(u), R).mid().to_double(); };
        double fd1 = (P(c.d1 + eps, c.d2, c.u) - P(c.d1 - eps, c.d2, c.u)) / (2 * eps);
        double fd2 = (P(c.d1, c.d2 + eps, c.u) - P(c.d1, c.d2 - eps, c.u)) / (2 * eps);
        double fdu = (P(c.d1, c.d2, c.u + eps) - P(c.d1, c.d2, c.u - eps)) / (2 * eps);
        double g1 = (*grad)[0].mid().to_double(), g2 = (*grad)[1].mid().to_double(), gu = (*grad)[2].mid().to_double();
        require(std::fabs(g1 - fd1) < 1e-9, "(" + py::float_repr(g1) + ", " + py::float_repr(fd1) + ")");
        require(std::fabs(g2 - fd2) < 1e-9, "(" + py::float_repr(g2) + ", " + py::float_repr(fd2) + ")");
        require(std::fabs(gu - fdu) < 1e-9, "(" + py::float_repr(gu) + ", " + py::float_repr(fdu) + ")");
    }
    double ub_simp = pi6_3_ub_arb_on_u_box(2.0, 2.0, 2.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, R, R_sq, std::nullopt);
    Arb exact_q = triple_overlap_integral();
    Arb ub = Arb::from_double(ub_simp);
    require(ub > exact_q && ub < Arb(115L) / Arb(100L) * exact_q, "(" + py::float_repr(ub_simp) + ", " + exact_q.str() + ")");
    // Exact triple-disjoint threshold d_3 = 4/sqrt(3) < 2.31
    pi6_3_ub_arb_on_u_box(2.0, 2.0, 2.31, -1.0, 0.626, -1.0, 0.626, -1.0, 0.626, R, R_sq, std::nullopt);
    double ub_d3_legal = pi6_3_ub_arb_on_u_box(2.0, 2.0, 2.31, 0.5, 0.5, 0.5775, 0.5775, 0.5775, 0.5775, R, R_sq, std::nullopt);
    require(ub_d3_legal == 0.0, "Expected 0 at d_3=2.31, got " + py::float_repr(ub_d3_legal));
    double exact_float = exact_q.mid().to_double();
    std::printf("[PASS] Geometry identities (simplex_ub=%s > exact_quad=%s, ratio=%s, d3_legal=0.0)\n", py::format_e(ub_simp, 6).c_str(),
                py::format_e(exact_float, 6).c_str(), py::format_f(ub_simp / exact_float, 4).c_str());
}

static void test_e6_star(const Value& cert) {
    Arb R_sq = frac_to_arb(cli::fraction(cert.at("R_sq")));
    Arb R = R_sq.sqrt();
    // The 72 roots of E6 (norm^2 = 2 inside E8 with x0 == x1 == x2).
    std::vector<std::array<double, 8>> e8;
    for (int i = 0; i < 8; i++)
        for (int j = i + 1; j < 8; j++)
            for (double s1 : {-1.0, 1.0})
                for (double s2 : {-1.0, 1.0}) {
                    std::array<double, 8> v{};
                    v[i] = s1;
                    v[j] = s2;
                    e8.push_back(v);
                }
    for (int mask = 0; mask < 256; mask++) {
        // itertools.product((-0.5, 0.5), repeat=8), even number of negative entries
        std::array<double, 8> signs;
        int negatives = 0;
        for (int k = 0; k < 8; k++) {
            bool plus = (mask >> (7 - k)) & 1;
            signs[k] = plus ? 0.5 : -0.5;
            if (!plus) negatives++;
        }
        if (negatives % 2 == 0) e8.push_back(signs);
    }
    std::vector<std::array<double, 8>> e6;
    for (const auto& v : e8)
        if (v[0] == v[1] && v[1] == v[2]) e6.push_back(v);
    require(e6.size() == 72);
    std::vector<std::set<int>> adj(72);
    long pairs = 0;
    for (int i = 0; i < 72; i++)
        for (int j = i + 1; j < 72; j++) {
            double dot = 0.0;
            for (int k = 0; k < 8; k++) dot = dot + e6[i][k] * e6[j][k];
            if (std::fabs(dot - 1.0) < 1e-9) {
                pairs++;
                adj[i].insert(j);
                adj[j].insert(i);
            }
        }
    long triples = 0;
    for (int i = 0; i < 72; i++)
        for (int j : adj[i])
            if (j > i)
                for (int k : adj[i])
                    if (k > j && adj[j].count(k)) triples++;
    require(pairs == 720 && triples == 2160);

    double s6_2 = S6_arb_point(Arb(2L), R).mid().to_double();
    double p2_eq = Pi6_2_arb_point(Arb(2L), Arb(2L), Arb(1L) / Arb(2L), R).mid().to_double();
    double p3_ub = pi6_3_ub_arb_on_u_box(2.0, 2.0, 2.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, R, R_sq, std::nullopt);
    double u_e6 = 72.0 * s6_2 - (double)pairs * p2_eq + (double)triples * p3_ub;
    double u_cert = cli::fraction(cert.at("claimed_U6_bound")).to_double();
    require(u_e6 < u_cert, "E6 star U6_Bonf=" + py::float_repr(u_e6) + " >= U6_cert=" + py::float_repr(u_cert) + "!");
    std::printf("[PASS] E6 72-root sanity check: U6_Bonf(E6)=%s < U6_cert=%s\n", py::format_f(u_e6, 6).c_str(), py::format_f(u_cert, 6).c_str());
}

static std::string qs(const py::Q& q) {  // f"{v.numerator}/{v.denominator}"
    char* n = fmpz_get_str(nullptr, 10, fmpq_numref(q.v));
    char* d = fmpz_get_str(nullptr, 10, fmpq_denref(q.v));
    std::string s = std::string(n) + "/" + d;
    flint_free(n);
    flint_free(d);
    return s;
}

static void test_contractions(const Value& data) {
    for (size_t j = 0; j < data.at("degs").arr.size(); j++) {
        long degree = data.at("degs").at((long)j).as_i64();
        Block blocks;
        for (long index = 0; index <= degree; index++)
            blocks.push_back(parse_sym_matrix(data.at("Bs").at((long)j).at(index), degree + 1 - index, "block"));
        QT3 tensor = build_RB_monomial_3d(blocks, degree);
        auto [pair, diagonal] = build_HB_poly_rat(blocks, degree);
        std::vector<py::Q> coefficients(2 * degree + 1, py::Q(0L));
        for (long first = 0; first <= degree; first++)
            for (long second = 0; second <= degree; second++)
                for (long third = 0; third <= degree; third++) {
                    const py::Q& value = tensor(first, second, third);
                    require(value == tensor(second, first, third) && tensor(second, first, third) == tensor(third, second, first));
                    coefficients[second + third] += value;
                }
        std::vector<py::Q> padded = pair;
        while (padded.size() < coefficients.size()) padded.push_back(py::Q(0L));
        require(coefficients == padded);
        py::Q total(0L);
        for (const auto& c : coefficients) total += c;
        require(total == py::Q(6L) * diagonal);
    }
    std::printf("[PASS] Exact symmetric tensor and repeated-direction contractions\n");
}

static std::string write_temp(const std::string& bytes) {
    std::string tmpl = util::temp_dir() + "/tmpXXXXXX.json";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    int fd = ::mkstemps(buf.data(), 5);
    require(fd >= 0, "cannot create a temporary file");
    ::close(fd);
    util::write_file(buf.data(), bytes);
    return buf.data();
}

static void expect_fail(const Value& base, const std::string& name, const std::function<void(Value&)>& mutator, const std::string& expected = "") {
    Value d = base;
    mutator(d);
    std::string tmp_path = write_temp(js::dump(d));
    try {
        verify_certificate(tmp_path, nullptr, false);
    } catch (const py::ValueError& exc) {
        std::string msg = exc.what();
        util::remove_file(tmp_path);
        if (!expected.empty() && msg.find(expected) == std::string::npos)
            throw py::AssertionError("Negative control '" + name + "' failed on wrong gate: expected '" + expected + "', got '" + msg + "'");
        std::printf("[PASS] Negative control '%s' rejected: %s\n", name.c_str(), msg.substr(0, 95).c_str());
        return;
    } catch (...) {
        util::remove_file(tmp_path);
        throw;
    }
    util::remove_file(tmp_path);
    throw py::AssertionError("Negative control '" + name + "' UNEXPECTEDLY PASSED!");
}

static void run_negative_controls(const std::string& cert_path) {
    Value base = js::parse(util::read_file(cert_path));
    using py::Q;
    auto frac = [](const Value& v) { return cli::fraction(v); };
    expect_fail(base, "float_R_sq", [](Value& d) { d.set("R_sq", Value::real(1.6)); }, "invalid rational");
    expect_fail(base, "float_matrix_entry", [](Value& d) { d.at("M0").at(0L).at(0L) = Value::real(1.2345); }, "invalid rational");
    expect_fail(base, "bool_D", [](Value& d) { d.set("D", Value::boolean(true)); }, "expected integer");
    expect_fail(base, "zero_denom_rational", [](Value& d) { d.set("R_sq", Value::str("8/0")); }, "invalid rational");
    expect_fail(base, "shell_below_d3", [](Value& d) { d.at("shells").at(-1L) = Value::str("230/100"); }, "d3^2");
    expect_fail(base, "d_end_below_2R", [](Value& d) { d.set("d_end_basis", Value::str("252/100")); }, "d_end_basis");
    expect_fail(base, "asymmetric_A1", [&](Value& d) {
        Q v = frac(d.at("As").at(1L).at(0L).at(1L)) + Q(1L, 1000L);
        d.at("As").at(1L).at(0L).at(1L) = Value::str(qs(v));
    }, "asymmetric");
    expect_fail(base, "A0_M0_mismatch", [&](Value& d) {
        Q v = frac(d.at("As").at(0L).at(0L).at(0L)) + Q(1L, 1000L);
        d.at("As").at(0L).at(0L).at(0L) = Value::str(qs(v));
    }, "As[0] != M0");
    expect_fail(base, "broken_PSD_M0", [](Value& d) {
        d.at("M0").at(0L).at(0L) = Value::str("-1/100");
        d.at("As").at(0L).at(0L).at(0L) = Value::str("-1/100");
    }, "LDL^T PSD");
    expect_fail(base, "broken_PSD_B", [](Value& d) { d.at("Bs").at(0L).at(0L).at(0L).at(0L) = Value::str("-1/100"); }, "LDL^T PSD");
    expect_fail(base, "violated_condition_D", [&](Value& d) {
        Q v = frac(d.at("M0").at(0L).at(0L)) + Q(10L, 1L);
        std::string s = qs(v);
        d.at("M0").at(0L).at(0L) = Value::str(s);
        d.at("As").at(0L).at(0L).at(0L) = Value::str(s);
    }, "Condition (D) FAILED");
    expect_fail(base, "claimed_U6_too_tight", [&](Value& d) {
        Q v = frac(d.at("claimed_U6_bound")) - Q(1L, 1000L);
        d.set("claimed_U6_bound", Value::str(qs(v)));
    }, "equal to t/2");
    expect_fail(base, "claimed_U6_too_loose", [](Value& d) { d.set("claimed_U6_bound", Value::str("9")); }, "equal to t/2");
    expect_fail(base, "violated_condition_P", [&](Value& d) {
        long r = (long)d.at("M0").size() - 1;
        Q v_a2 = frac(d.at("As").at(2L).at(0L).at(0L)) + Q(5L, 1L);
        d.at("As").at(2L).at(0L).at(0L) = Value::str(qs(v_a2));
        Q v_z = frac(d.at("M0").at(0L).at(r)) - Q(3L, 1L);
        d.at("M0").at(0L).at(r) = Value::str(qs(v_z));
        d.at("M0").at(r).at(0L) = Value::str(qs(v_z));
        Q ten10 = Q::from_integer_string("10000000000");
        Q v_t = frac(d.at("M0").at(r).at(r)) + ten10;
        d.at("M0").at(r).at(r) = Value::str(qs(v_t));
        d.set("claimed_U6_bound", Value::str((v_t / Q(2L)).str()));
        d.set("claimed_density_bound", Value::str("999/1000"));
    }, "Condition (P) FAILED");
    // Violated Condition (T): directly test verify_condition_T with tampered PSD Bs
    Arb R_sq_arb = frac_to_arb(parse_rat(base.at("R_sq"), "R_sq"));
    Arb R_arb = R_sq_arb.sqrt();
    std::vector<Q> shells;
    for (size_t i = 0; i < base.at("shells").arr.size(); i++) shells.push_back(parse_rat(base.at("shells").at((long)i), "shells[" + std::to_string(i) + "]"));
    std::vector<long> degs;
    for (const auto& x : base.at("degs").arr) degs.push_back(x.as_i64());
    std::vector<Block> Bs_tamp;
    for (size_t j = 0; j < shells.size(); j++) {
        Block blk;
        for (long k = 0; k <= degs[j]; k++)
            blk.push_back(parse_sym_matrix(base.at("Bs").at((long)j).at(k), degs[j] + 1 - k, "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]"));
        Bs_tamp.push_back(blk);
    }
    Bs_tamp.back()[0][0][0] += Q(1L, 100L);  // stays strictly PSD, breaks Condition (T)
    {
        bool rejected = false;
        try {
            verify_condition_T(R_arb, R_sq_arb, shells, degs, Bs_tamp);
        } catch (const py::ValueError& exc) {
            std::string msg = exc.what();
            if (msg.find("Condition (T_") == std::string::npos) throw py::AssertionError("Negative control 'violated_condition_T' failed on wrong gate: '" + msg + "'");
            std::printf("[PASS] Negative control 'violated_condition_T' rejected: %s\n", msg.substr(0, 95).c_str());
            rejected = true;
        }
        if (!rejected) throw py::AssertionError("Negative control 'violated_condition_T' UNEXPECTEDLY PASSED!");
    }
    {
        Q cap = frac(base.at("claimed_U6_bound"));
        Q tight = frac(base.at("claimed_density_bound")) - Q(1L, 1000L);
        bool rejected = false;
        try {
            density_check(R_arb, cap, tight, nullptr, nullptr);
        } catch (const py::ValueError& exc) {
            require(std::string(exc.what()).find("NOT strictly below") != std::string::npos);
            std::printf("[PASS] Negative control 'claimed_density_too_tight' rejected\n");
            rejected = true;
        }
        if (!rejected) throw py::AssertionError("density_check accepted a false bound");
    }
    expect_fail(base, "negative_anchor", [](Value& d) { d.set("d_end_basis", Value::str("-253/100")); }, "d_end_basis");
    expect_fail(base, "anchor_above_pair_ceiling_domain", [](Value& d) { d.set("d_end_basis", Value::str("3")); }, "pair ceiling");
    expect_fail(base, "unsupported_pair_degree", [](Value& d) { d.set("D", Value::integer(25)); }, "unsupported Bernstein tensor degree");
    expect_fail(base, "unsupported_repeated_triple_degree", [](Value& d) { d.at("degs").at(0L) = Value::integer(13); }, "unsupported Bernstein tensor degree");
}

static void test_duplicate_certificate_field(const std::string& cert_path) {
    std::string bytes = util::read_file(cert_path);
    size_t start = bytes.find_first_not_of(" \t\n\r\x0b\x0c");
    std::string dup = "{\"dimension\":0," + bytes.substr(start + 1);
    std::string dir = util::temp_dir() + "/d6_dup_XXXXXX";
    std::vector<char> buf(dir.begin(), dir.end());
    buf.push_back('\0');
    require(::mkdtemp(buf.data()) != nullptr);
    std::string directory = buf.data();
    std::string duplicate = util::join(directory, "duplicate.json"), receipt = util::join(directory, "receipt.json");
    util::write_file(duplicate, dup);
    bool rejected = false;
    try {
        verify_certificate(duplicate, &receipt, false);
    } catch (const py::ValueError& exc) {
        require(std::string(exc.what()).find("duplicate JSON field: dimension") != std::string::npos && !util::exists(receipt));
        rejected = true;
    }
    util::remove_file(duplicate);
    util::remove_file(receipt);
    ::rmdir(directory.c_str());
    require(rejected, "accepted duplicate certificate field");
    std::printf("[PASS] Duplicate certificate field rejected before certification\n");
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (argc < 2) {
            std::cerr << "Usage: test_d6_bonferroni CERT_PATH" << std::endl;
            return 1;
        }
        std::string cert_path = argv[1];
        bool report = argc > 2 && std::string(argv[2]) == "--report-integrals";
        init_module();
        if (report) {
            test_geometry(true);
            return 0;
        }
        test_geometry(false);
        Value cert_data = js::parse(util::read_file(cert_path));
        test_e6_star(cert_data);
        test_contractions(cert_data);
        run_negative_controls(cert_path);
        test_duplicate_certificate_field(cert_path);
        std::printf("ALL GEOMETRY, E6 STAR, AND CERTIFICATE NEGATIVE CONTROLS PASSED!\n");
        return 0;
    });
}
