// C++ port of verify/D5/test_d5_bonferroni.py and of verify/D5/equilateral_overlap_series.py
// (loaded by it). Negative controls run the C++ checker binary verify_d5.
//   test_d5_bonferroni [CERT]
//   test_d5_bonferroni --report-integrals     print the rigorous enclosures used in place of SciPy quad
// Differences: scipy.integrate.quad becomes a rigorous Arb integral (acb_calc_integrate, common/arbquad.hpp)
// of the same integrand over the same interval, and the 1e-13 comparison is made on balls, so it holds
// for the exact integral and not for a float estimate. tests/compare_d5_quad.py shows that SciPy's
// values lie inside the same 1e-13 tolerance of the enclosures. The printed coarse rectangle diagnostic
// is not recomputed (Python prints it and asserts nothing).
#include <stdlib.h>
#include <unistd.h>

#include <cmath>
#include <cstdio>
#include <functional>
#include <map>

#include "../common/cli.hpp"
#include "../common/arbquad.hpp"
#include "../common/pyfloat.hpp"
#include "../common/pynp.hpp"
#include "d5.hpp"

using js::Value;
using py::Arb;
using py::Q;
using py::require;
using py::T3;

static void test_outward_endpoint_and_transport() {
    Arb tenth;
    arb_set_str(tenth.v, "0.1", py::ctx.prec);
    for (const Arb& value : {Arb(1L) / 3L, tenth, (Arb(8L) / Arb(5L)).sqrt(), Arb::pi()}) {
        double upper = d5::arb_upper_f64(value), lower = d5::arb_lower_f64(value);
        require(Arb::from_double(upper) >= value && Arb::from_double(lower) <= value);
    }
    auto interval = [](double value, double error) { return (Arb::from_double(value) - Arb::from_double(error)).union_(Arb::from_double(value) + Arb::from_double(error)); };
    auto check_enclosure = [](const std::vector<Arb>& values, const T3& out, double error) {
        for (size_t index = 0; index < values.size(); index++) {
            double lo = d5::coefficient_lower(out((int)index, 0, 0), error);
            T3 one(1, 1, 1);
            one(0, 0, 0) = out((int)index, 0, 0);
            double hi = d5::coefficient_upper(one, error);
            require(Arb::from_double(lo) <= values[index] && Arb::from_double(hi) >= values[index]);
        }
    };
    T3 base(3, 1, 1);
    base(0, 0, 0) = 1.25; base(1, 0, 0) = -0.75; base(2, 0, 0) = 2.5;
    double base_err = 0x1p-45;
    std::vector<Arb> input;
    for (int i = 0; i < 3; i++) input.push_back(interval(base(i, 0, 0), base_err));
    d5::Split sp = d5::split_bernstein_axis_f64(base, base_err, 0);
    std::vector<Arb> work = input, left = {work[0]}, right(3);
    right[2] = work.back();
    for (int level = 1; level < 3; level++) {
        std::vector<Arb> next;
        for (size_t i = 0; i + 1 < work.size(); i++) next.push_back((work[i] + work[i + 1]) / 2L);
        work = next;
        left.push_back(work[0]);
        right[2 - level] = work.back();
    }
    check_enclosure(left, sp.left, sp.err);
    check_enclosure(right, sp.right, sp.err);
    double clip_t = 0.37;
    auto [clipped, clip_err] = d5::clip_bernstein_right_f64(base, base_err, 0, clip_t);
    work = input;
    std::vector<Arb> expected = {work[0]};
    Arb t = Arb::from_double(clip_t);
    for (int r = 1; r < 3; r++) {
        std::vector<Arb> next;
        for (size_t i = 0; i + 1 < work.size(); i++) next.push_back((Arb(1L) - t) * work[i] + t * work[i + 1]);
        work = next;
        expected.push_back(work[0]);
    }
    check_enclosure(expected, clipped, clip_err);
    std::cout << "[PASS] Direct Arb endpoints and split/clip transport are outward" << std::endl;
}

static void test_nonfinite_rejection() {
    T3 large(6, 1, 1);
    const double lv[6] = {-1e308, -1e308, 8e307, 8e307, 8e307, 8e307};
    for (int i = 0; i < 6; i++) large(i, 0, 0) = lv[i];
    const long comb5[6] = {1, 5, 10, 10, 5, 1};
    Q midpoint(0L);
    for (int i = 0; i < 6; i++) midpoint += Q(comb5[i]) * Q::from_double(lv[i]);
    midpoint = midpoint / Q(32L);
    require(midpoint > Q(0L));
    T3 hidden_inf(2, 1, 1);
    hidden_inf(0, 0, 0) = -INFINITY; hidden_inf(1, 0, 0) = -1.0;
    T3 flat(1, 1, 1);
    T3 flat_inf(1, 1, 1);
    flat_inf(0, 0, 0) = INFINITY;
    T3 mvt(2, 2, 2);
    for (auto& x : mvt.a) x = -1e308;
    std::array<std::pair<Q, Q>, 3> bounds = {std::make_pair(Q(-1L), Q(1L)), std::make_pair(Q(-1L), Q(1L)), std::make_pair(Q(-1L), Q(1L))};
    std::vector<std::pair<std::string, std::function<void()>>> cases = {
        {"midpoint overflow", [&] { d5::split_bernstein_axis_f64(large, 0.0, 0); }},
        {"nonfinite zero-degree split", [&] { d5::split_bernstein_axis_f64(flat_inf, 0.0, 0); }},
        {"nonfinite identity clip", [&] { d5::clip_bernstein_right_f64(hidden_inf, 0.0, 0, 1.0); }},
        {"hidden infinite coefficient", [&] { d5::coefficient_upper(hidden_inf, 0.0); }},
        {"nonfinite lower coefficient", [&] { d5::coefficient_lower(INFINITY, 0.0); }},
        {"negative error radius", [&] { d5::coefficient_upper(flat, -1.0); }},
        {"nonfinite error radius", [&] { d5::coefficient_upper(flat, INFINITY); }},
        {"negative raw overflow", [&] { d5::outward_upper_sum({-1e308, -1e308}); }},
        {"positive raw overflow", [&] { d5::outward_lower_sum({1e308, 1e308}); }},
        {"negative infinite summand", [&] { d5::outward_upper_sum({-INFINITY}); }},
        {"positive infinite summand", [&] { d5::outward_lower_sum({INFINITY}); }},
        {"nonfinite geometry endpoint", [&] { d5::arb_box(-INFINITY, 0.0); }},
        {"mean-value subtraction overflow",
         [&] { d5::mvt_upper(mvt, 0.0, bounds, {Arb::from_double(1e308), Arb(0L), Arb(0L)}, Arb(0L)); }},
    };
    for (const auto& [name, run] : cases) {
        bool rejected = false;
        try { run(); } catch (const py::ArithmeticError&) { rejected = true; }
        require(rejected, "Nonfinite regression did not reject " + name);
    }
    std::cout << "[PASS] " << cases.size() << " nonfinite regressions, including the degree-five midpoint false sign" << std::endl;
}

// equilateral_overlap_series.enclosure(even_order)
static std::pair<Arb, Arb> series_enclosure(int even_order) {
    require(even_order >= 4 && even_order % 2 == 0);
    auto fact = [](long n) { fmpz_t f; fmpz_init(f); fmpz_fac_ui(f, (ulong)n); Q q = Q::from_fmpz(f); fmpz_clear(f); return q; };
    auto coefficient = [&](long k) { return Q(12L) * fact(2 * k + 2) / (Q(4L).pow(k) * fact(k) * fact(k + 4)); };
    std::vector<Q> want = {Q(1L), Q(3L, 5L), Q(3L, 8L), Q(1L, 4L), Q(45L, 256L)};
    for (long k = 0; k < 5; k++) require(coefficient(k) == want[k]);
    const std::map<std::array<long, 3>, long> TERMS = {{{2, 0, 0}, 6}, {{0, 2, 0}, 6}, {{0, 0, 2}, 6}, {{1, 1, 0}, -4}, {{1, 0, 1}, -4}, {{0, 1, 1}, -4}};
    std::map<std::array<long, 3>, Q> poly = {{{0, 0, 0}, Q(1L)}};
    Q partial(0L), upper(0L), lower(0L);
    std::vector<Q> moments;
    for (long k = 0; k < even_order + 2; k++) {
        Q moment(0L);
        for (const auto& [e, c] : poly) moment += c * Q(2L) * fact(e[0]) * fact(e[1]) * fact(e[2]) / fact(2 * k + 2);
        moments.push_back(moment);
        require(moment > Q(0L));
        partial += Q(k % 2 == 0 ? 1L : -1L) * coefficient(k) * moment / Q(10L).pow(k);
        if (k == even_order) upper = partial;
        if (k == even_order + 1) { lower = partial; break; }
        std::map<std::array<long, 3>, Q> nxt;
        for (const auto& [e, c] : poly)
            for (const auto& [f, d] : TERMS) {
                std::array<long, 3> power = {e[0] + f[0], e[1] + f[1], e[2] + f[2]};
                nxt[power] += c * Q(d);
            }
        poly.clear();
        for (const auto& [e, c] : nxt) if (!c.is_zero()) poly[e] = c;
    }
    require(moments[0] == Q(1L) && moments[1] == Q(2L) && moments[2] == Q(76L, 15L));
    require(Q(0L) < lower && lower < upper && upper < Q(1L));
    long saved = py::ctx.prec;
    py::ctx.prec = std::max(400L, saved);
    Arb raw = Arb::pi() * Arb(2L).sqrt() / 240000L;
    Arb lo = raw * Arb::from_fmpq(lower), hi = raw * Arb::from_fmpq(upper);
    py::ctx.prec = saved;
    return {lo, hi};
}

// The coarse rectangle sum of test_geometry_identities: a diagnostic the Python prints and does not assert on.
// It follows the NumPy code operation by operation (linspace, square, pairwise sum) so the printed value is the same.
static double coarse_rectangle_diagnostic(double R_f) {
    const long n = 120;
    std::vector<double> x1g = pynp::linspace(1.0, R_f, n);
    double dx1 = x1g[1] - x1g[0];
    double exact_num = 0.0;
    const double s3 = py::sqrt(3.0), c2 = 2.0 * py::sqrt(2.0 / 3.0);
    for (double x1 : x1g) {
        double x2_lo = (2.0 - x1) / s3;
        double rem2 = py::pow(R_f, 2.0) - py::pow(x1, 2.0);
        if (rem2 <= py::pow(x2_lo, 2.0)) continue;
        double x2_hi = py::sqrt(rem2);
        std::vector<double> x2g = pynp::linspace(x2_lo, x2_hi, n);
        double dx2 = (x2_hi - x2_lo) / (double)(n - 1);
        std::vector<double> z_int;
        for (long k = 0; k < n; k++) {
            double x3_lo = ((2.0 - x1) - x2g[(size_t)k] / s3) / c2;
            double rem3 = rem2 - x2g[(size_t)k] * x2g[(size_t)k];
            double clipped = 0.0 >= x3_lo ? 0.0 : x3_lo;  // np.maximum(0.0, x3_lo)
            if (!(rem3 > clipped * clipped)) continue;
            double r3 = std::sqrt(rem3);
            double a3 = x3_lo;
            z_int.push_back(M_PI * (((2.0 / 3.0) * std::pow(r3, 3.0) - (r3 * r3) * a3) + std::pow(a3, 3.0) / 3.0));
        }
        if (z_int.empty()) continue;
        exact_num += dx1 * dx2 * pynp::sum(z_int);
    }
    return exact_num;
}

// The integral of the 4D cross-section (pi^2/2)(R_f^2 - x^2)^2 over [d/2, R_f], as an Arb enclosure.
// R_f and d/2 are the exact binary64 values the Python test passes to scipy quad.
static Arb s5_cross_section_integral(double R_f, double d) {
    Arb R2 = Arb::from_double(R_f) * Arb::from_double(R_f);  // exact: 106 bits fit in the working precision
    Arb coefficient = Arb::pi() * Arb::pi() / 2L;
    arbquad::Integrand f = [&](acb_t out, const acb_t x, slong prec) {
        acb_mul(out, x, x, prec);
        acb_neg(out, out);
        arb_add(acb_realref(out), acb_realref(out), R2.v, prec);
        acb_mul(out, out, out, prec);
        acb_mul_arb(out, out, coefficient.v, prec);
    };
    return arbquad::integrate(f, Arb::from_double(0.5 * d), Arb::from_double(R_f));
}

static void test_geometry_identities() {
    Arb R_arb = (Arb(8L) / Arb(5L)).sqrt();
    Arb angles = Arb::from_double(0.5);
    {
        Arb rad = Arb::from_double(0x1p-22);
        arb_add_error(angles.v, rad.v);
    }
    Arb secant_square = 1L / py::pow(angles.cos(), 2L);
    Arb height = R_arb / secant_square.mid().sqrt();
    bool raised = false;
    try { d5::G5_arb(height, angles, R_arb); } catch (const py::ValueError&) { raised = true; }
    require(raised, "an uncertain interior angle was treated as an endpoint");
    auto w = d5::coverage_witnesses();
    require(w[1].d1 == w[0].d2 && w[1].d2 == w[0].d1 && w[1].u == w[0].u);
    const Q &first = w[0].d1, &second = w[0].d2, &cosine = w[0].u;
    require(Q(2L) < first && first < second && second < Q(107L, 50L) && Q(-1L) < cosine && cosine < Q(1L));
    require(first.pow(2) + second.pow(2) - Q(2L) * first * second * cosine > Q(4L));
    Q lo(-1L), hi(2L, 3L);
    std::vector<std::pair<bool, Q>> cuts = {{true, Q(7L, 12L)}, {false, Q(-1L, 3L)}, {true, cosine}};
    for (const auto& [right, cut] : cuts) {
        auto [length, endpoint] = d5::clip_length(lo, hi, cut, right);
        if (right) { require(cut <= endpoint && endpoint == lo + Q::from_double(length) * (hi - lo)); hi = endpoint; }
        else { require(cut >= endpoint && endpoint == hi - Q::from_double(length) * (hi - lo)); lo = endpoint; }
    }
    raised = false;
    try {
        std::array<std::pair<Q, Q>, 3> nb;
        d5::mvt_upper(T3(1, 2, 2), 0, nb, {Arb(0L), Arb(0L), Arb(0L)}, Arb(0L));
    } catch (const py::ValueError&) { raised = true; }
    require(raised, "MVT accepted a zero-degree coordinate");
    double R_f = py::sqrt(1.6);
    auto coeffs = d5::S5_poly_coeffs_arb(R_arb);
    for (double d : {2.0, 2.15, 2.40}) {
        Arb s_val(0L), p(1L);
        for (const auto& c : coeffs) { s_val = s_val + c * p; p = p * Arb::from_double(d); }
        Arb integral = s5_cross_section_integral(R_f, d);
        require(abs(Arb::from_double(s_val.mid().to_double()) - integral) < Arb::from_double(1e-13), "S5 mismatch at d=" + py::float_repr(d));
    }
    double d1 = 2.05, d2 = 2.12, u = 0.48, eps = 1e-6;
    auto P = [&](double a, double b, double c) { return d5::Pi5_2_arb_point(Arb::from_double(a), Arb::from_double(b), Arb::from_double(c), R_arb).mid().to_double(); };
    double p0 = P(d1, d2, u);
    double fd_d1 = (P(d1 + eps, d2, u) - P(d1 - eps, d2, u)) / (2 * eps);
    double fd_d2 = (P(d1, d2 + eps, u) - P(d1, d2 - eps, u)) / (2 * eps);
    double fd_u = (P(d1, d2, u + eps) - P(d1, d2, u - eps)) / (2 * eps);
    auto grad = d5::Pi5_2_grad_arb_box(Arb::from_double(d1), Arb::from_double(d2), Arb::from_double(u), R_arb);
    require(grad.has_value());
    double g0 = (*grad)[0].mid().to_double(), g1 = (*grad)[1].mid().to_double(), g2 = (*grad)[2].mid().to_double();
    require(std::fabs(g0 - fd_d1) < 1e-9 && std::fabs(g1 - fd_d2) < 1e-9 && std::fabs(g2 - fd_u) < 1e-9);
    require(p0 > 0.0 && g0 < 0 && g1 < 0 && g2 > 0);
    double ub_arb = d5::pi5_3_ub_arb_on_u_box(2.0, 2.0, 2.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, R_arb, Arb(8L) / Arb(5L), std::nullopt);
    auto [exact_lo, exact_hi] = series_enclosure(24);
    require(Arb::from_double(ub_arb) > exact_hi && Arb::from_double(ub_arb) < (Arb(6L) / 5L) * exact_lo,
            "Triple UB " + py::float_repr(ub_arb) + " vs rigorous enclosure");
    double ub_zero = d5::pi5_3_ub_arb_on_u_box(2.0, 2.0, 2.31, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, R_arb, Arb(8L) / Arb(5L), std::nullopt);
    require(ub_zero == 0.0, "Expected 0 at d3=2.31, got " + py::float_repr(ub_zero));
    double exact_num = coarse_rectangle_diagnostic(R_f);
    std::cout << "[PASS] Geometry identities (S5, Pi5_2, grad, triple UB=" << py::format_e(ub_arb, 6)
              << " > independently enclosed actual overlap; coarse rectangle diagnostic=" << py::format_e(exact_num, 6) << "; d3 threshold)" << std::endl;
}

static void test_d5_star_sanity(const Value& cert) {
    Q R_sq_fr = d5::parse_rat(cert.at("R_sq"), "R_sq");
    Arb R_arb = d5::frac_to_arb(R_sq_fr).sqrt();
    double s2 = py::sqrt(2.0);
    std::vector<std::array<double, 5>> roots;
    for (int i = 0; i < 5; i++)
        for (int j = i + 1; j < 5; j++)
            for (double si : {-1.0, 1.0})
                for (double sj : {-1.0, 1.0}) {
                    std::array<double, 5> v = {0, 0, 0, 0, 0};
                    v[i] = si * s2;
                    v[j] = sj * s2;
                    roots.push_back(v);
                }
    require(roots.size() == 40);
    // G = roots @ roots.T / 4, compared with a tolerance of 1e-12.
    auto G = [&](int i, int j) { double s = 0; for (int k = 0; k < 5; k++) s += roots[i][k] * roots[j][k]; return s / 4.0; };
    long pairs = 0, triples = 0;
    for (int i = 0; i < 40; i++)
        for (int j = i + 1; j < 40; j++)
            if (std::fabs(G(i, j) - 0.5) < 1e-12) {
                pairs++;
                for (int k = j + 1; k < 40; k++)
                    if (std::fabs(G(i, k) - 0.5) < 1e-12 && std::fabs(G(j, k) - 0.5) < 1e-12) triples++;
            }
    require(pairs == 240 && triples == 400);
    auto coeffs = d5::S5_poly_coeffs_arb(R_arb);
    Arb s(0L);
    for (size_t k = 0; k < coeffs.size(); k++) s = s + coeffs[k] * py::pow(Arb(2L), (long)k);
    double s20 = s.mid().to_double();
    double p20 = d5::Pi5_2_arb_point(Arb(2L), Arb(2L), Arb::from_double(0.5), R_arb).mid().to_double();
    double pi3_ub = d5::pi5_3_ub_arb_on_u_box(2.0, 2.0, 2.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, R_arb, d5::frac_to_arb(R_sq_fr), std::nullopt);
    double U5_bonf_D5 = 40 * s20 - 240 * p20 + 400 * pi3_ub;
    double U5_cert = d5::parse_rat(cert.at("claimed_U5_bound"), "claimed_U5_bound").to_double();
    require(U5_bonf_D5 < U5_cert, "D5 Bonferroni >= cert");
    std::cout << "[PASS] D5 40-root sanity check: U5_Bonf(D5)=" << py::format_f(U5_bonf_D5, 6) << " < U5_cert=" << py::format_f(U5_cert, 6) << std::endl;
}

struct CliResult { int code; std::string out, err; };

// run_verifier_cli: the certificate goes to a temporary file, the checker runs with --quiet, and the
// exit code, stdout and stderr come back.
static CliResult run_verifier_cli(const Value& cert) {
    std::string tmpl = util::temp_dir() + "/d5_negative_XXXXXX.json";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    int fd = ::mkstemps(buf.data(), 5);
    require(fd >= 0);
    ::close(fd);
    std::string path = buf.data();
    util::write_file(path, js::dump(cert));
    CliResult r;
    try {
        r.code = util::run_capture_split({util::join(cli::bin_dir(), "verify_d5"), path, "--quiet"}, r.out, r.err);
    } catch (...) {
        util::remove_file(path);
        throw;
    }
    util::remove_file(path);
    return r;
}

// str[:n] for n code points.
static std::string head_chars(const std::string& s, size_t n) {
    size_t i = 0, count = 0;
    while (i < s.size() && count < n) {
        i++;
        while (i < s.size() && ((unsigned char)s[i] & 0xC0) == 0x80) i++;
        count++;
    }
    return s.substr(0, i);
}

// str.strip().splitlines()[-1]
static std::string last_line(const std::string& text) {
    size_t b = 0, e = text.size();
    auto ws = [](char c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f'; };
    while (b < e && ws(text[b])) b++;
    while (e > b && ws(text[e - 1])) e--;
    std::string t = text.substr(b, e - b);
    size_t k = t.find_last_of("\n\r");
    return k == std::string::npos ? t : t.substr(k + 1);
}

static void test_negative_controls(const std::string& cert_path) {
    Value base = js::parse(util::read_file(cert_path));
    std::vector<std::tuple<std::string, Value, std::string>> cases;
    Value c;
    c = base; c.set("R_sq", Value::real(1.6)); cases.emplace_back("float_R_sq", c, "invalid rational");
    c = base; c.at("As").at(1L).at(0L).at(0L) = Value::real(0.5); cases.emplace_back("float_matrix_entry", c, "invalid rational");
    c = base; c.set("D", Value::boolean(true)); cases.emplace_back("bool_D", c, "expected integer");
    c = base; c.set("claimed_density_bound", Value::str("1/0")); cases.emplace_back("zero_denom_rational", c, "invalid rational");
    c = base; c.at("shells").at(-1L) = Value::str("23/10"); cases.emplace_back("shell_below_d3", c, "Outer shell");
    c = base; c.set("d_end_basis", Value::str("5/2")); cases.emplace_back("d_end_below_2R", c, "d_end_basis");
    c = base; c.set("d_end_basis", Value::str("-3")); cases.emplace_back("negative_anchor", c, "d_end_basis");
    c = base; c.at("As").at(1L).at(0L).at(1L) = Value::str("999"); cases.emplace_back("asymmetric_A1", c, "asymmetric");
    c = base; c.at("As").at(0L).at(0L).at(0L) = Value::str("999"); cases.emplace_back("A0_M0_mismatch", c, "As[0] != M0");
    {
        c = base;
        long r_tot = 0;
        for (const auto& r : c.at("rs").arr) r_tot += r.as_i64();
        Q t_orig = cli::fraction(c.at("M0").at(r_tot).at(r_tot));
        c.at("M0").at(r_tot).at(r_tot) = Value::str((t_orig - Q(1L, 10L)).str());
        c.set("claimed_U5_bound", Value::str((cli::fraction(c.at("M0").at(r_tot).at(r_tot)) / Q(2L)).str()));
        cases.emplace_back("broken_PSD_M0", c, "LDL^T PSD");
    }
    c = base; c.at("Bs").at(0L).at(1L).at(0L).at(0L) = Value::str("-1"); cases.emplace_back("broken_PSD_B", c, "LDL^T PSD");
    {
        c = base;
        Q a00 = cli::fraction(c.at("M0").at(0L).at(0L)) + Q(1L, 1L);
        c.at("M0").at(0L).at(0L) = Value::str(a00.str());
        c.at("As").at(0L).at(0L).at(0L) = Value::str(a00.str());
        cases.emplace_back("violated_condition_D", c, "Condition (D) FAILED");
    }
    c = base; c.set("claimed_U5_bound", Value::str("1")); cases.emplace_back("claimed_U5_too_tight", c, "does not equal claimed_U5_bound");
    for (const auto& [name, obj, expect] : cases) {
        CliResult res = run_verifier_cli(obj);
        require(res.code == 1, "Negative control " + name + " unexpectedly returned rc=" + std::to_string(res.code) + "!");
        require(res.err.find(expect) != std::string::npos, "Negative control " + name + " error " + js::py_repr_str(res.err) + " did not mention " + js::py_repr_str(expect));
        char label[64];
        std::snprintf(label, sizeof label, "%-24s", name.c_str());
        std::cout << "[PASS] Negative control " << label << " -> rejected (rc=1): " << head_chars(last_line(res.err), 90) << std::endl;
    }
    Q R_sq_fr = d5::parse_rat(base.at("R_sq"), "R_sq");
    Arb R_sq_arb = d5::frac_to_arb(R_sq_fr);
    Arb R_arb = R_sq_arb.sqrt();
    std::vector<Q> shells;
    for (const auto& s : base.at("shells").arr) shells.push_back(d5::parse_rat(s, "s"));
    Q d_end = d5::parse_rat(base.at("d_end_basis"), "d_end");
    std::vector<long> degs, rs;
    for (const auto& d : base.at("degs").arr) degs.push_back(d.as_i64());
    for (const auto& r : base.at("rs").arr) rs.push_back(r.as_i64());
    long D = base.at("D").as_i64(), r_tot = 0;
    for (long r : rs) r_tot += r;
    std::vector<py::Matrix> As;
    for (const auto& M : base.at("As").arr) As.push_back(d5::parse_sym_matrix(M, r_tot, "A"));
    std::vector<py::Block> Bs;
    for (size_t j = 0; j < degs.size(); j++) {
        py::Block b;
        for (long k = 0; k <= degs[j]; k++) b.push_back(d5::parse_sym_matrix(base.at("Bs").at((long)j).at(k), degs[j] + 1 - k, "B"));
        Bs.push_back(b);
    }
    std::vector<py::Matrix> As_bad = As;
    As_bad[0][0][0] += Q(1L, 10L);
    std::vector<py::Poly> H_Bs;
    for (size_t j = 0; j < degs.size(); j++) H_Bs.push_back(d5::build_HB_poly_rat(Bs[j], degs[j]).first);
    bool failed_P = false;
    try {
        d5::verify_condition_P(R_arb, shells, d_end, rs, D, As_bad, H_Bs, {});
    } catch (const py::ValueError& exc) {
        require(std::string(exc.what()).find("Condition (P) FAILED") != std::string::npos);
        failed_P = true;
        std::cout << "[PASS] Negative control violated_condition_P     -> rejected: " << head_chars(exc.what(), 90) << std::endl;
    }
    require(failed_P, "violated_condition_P did not fail!");
    std::vector<py::Block> Bs_bad = Bs;
    Bs_bad[0][0][0][0] += Q(1L, 10L);
    bool failed_T = false;
    try {
        d5::verify_condition_T(R_arb, R_sq_arb, shells, degs, Bs_bad);
    } catch (const py::ValueError& exc) {
        std::string m = exc.what();
        require(m.find("Condition (T_0) FAILED") != std::string::npos || m.rfind("Condition (T_polynomial) FAILED: Polynomial nonpositivity rejected shell0:", 0) == 0);
        failed_T = true;
        std::cout << "[PASS] Negative control violated_condition_T     -> rejected: " << head_chars(exc.what(), 90) << std::endl;
    }
    require(failed_T, "violated_condition_T did not fail!");
    Value tightened = base;
    tightened.set("claimed_density_bound", Value::str("1/2"));
    CliResult tight = run_verifier_cli(tightened);
    require(tight.code == 1 && tight.err.find("NOT strictly below claimed 1/2") != std::string::npos, tight.err);
    std::cout << "[PASS] Negative control claimed_density_too_tight -> verifier rejected (rc=1)" << std::endl;
}

// --report-integrals: one JSON object per line with the enclosure and the S5 polynomial value, for
// tests/compare_d5_quad.py.
static void report_integrals() {
    Arb R_arb = (Arb(8L) / Arb(5L)).sqrt();
    double R_f = py::sqrt(1.6);
    auto coeffs = d5::S5_poly_coeffs_arb(R_arb);
    for (double d : {2.0, 2.15, 2.40}) {
        Arb s_val(0L), p(1L);
        for (const auto& c : coeffs) { s_val = s_val + c * p; p = p * Arb::from_double(d); }
        Value row = Value::object();
        row.set("d", Value::real(d));
        row.set("R_f", Value::real(R_f));
        row.set("enclosure", Value::str(s5_cross_section_integral(R_f, d).str()));
        row.set("s5_polynomial_mid", Value::real(s_val.mid().to_double()));
        std::cout << js::dump(row) << std::endl;
    }
    Value coarse = Value::object();
    coarse.set("coarse_rectangle_diagnostic", Value::real(coarse_rectangle_diagnostic(R_f)));
    std::cout << js::dump(coarse) << std::endl;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (argc > 1 && std::string(argv[1]) == "--report-integrals") {
            d5::init_module();
            report_integrals();
            return 0;
        }
        std::string cert_path = argc > 1 ? argv[1] : util::join(cli::package_root(), "data/D5/D5_BONF_R8_5_2BLK.json");
        d5::init_module();
        Value cert = js::parse(util::read_file(cert_path));
        test_outward_endpoint_and_transport();
        test_nonfinite_rejection();
        test_geometry_identities();
        test_d5_star_sanity(cert);
        test_negative_controls(cert_path);
        std::cout << "\nALL 16 NEGATIVE CONTROLS AND GEOMETRY REGRESSION TESTS PASSED!" << std::endl;
        return 0;
    });
}
