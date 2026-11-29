// C++ port of verify/D6/test_endpoint_transport.py: direct outward-endpoint and Bernstein-clip
// regression tests. The Python tests pass one-dimensional NumPy arrays to the splitting and clipping
// functions; here a one-dimensional array of n entries is the tensor of shape (n, 1, 1) with axis 0,
// and the three-dimensional arrays keep their shapes. The loops over a fiber are the same.
//   test_d6_endpoint_transport
#include <cmath>
#include <functional>
#include <iostream>
#include <limits>

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "d6.hpp"

using namespace d6;
using py::Q;
using py::require;

static constexpr double INF = std::numeric_limits<double>::infinity();

static T3 vec(const std::vector<double>& v) {  // np.array(v): shape (n,), as (n, 1, 1)
    T3 t((int)v.size(), 1, 1);
    for (size_t i = 0; i < v.size(); i++) t.a[i] = v[i];
    return t;
}
static T3 row(const std::vector<double>& v) {  // shape (1, 1, n)
    T3 t(1, 1, (int)v.size());
    for (size_t i = 0; i < v.size(); i++) t.a[i] = v[i];
    return t;
}

static Q qabs(const Q& x) { return x.sign() < 0 ? -x : x; }

static Arb from_decimal(const char* text) {
    Arb r;
    arb_set_str(r.v, text, py::ctx.prec);
    return r;
}

static void assert_upper(const Arb& value) {
    double endpoint = arb_upper_f64(value);
    require(Arb::from_double(endpoint) >= value.upper(), "upper endpoint below the ball");
    double previous = py::nextafter(endpoint, -INF);
    require(!std::isfinite(previous) || Arb::from_double(previous) < value.upper(), "upper endpoint not tight");
}

static void assert_lower(const Arb& value) {
    double endpoint = arb_lower_f64(value);
    require(Arb::from_double(endpoint) <= value.lower(), "lower endpoint above the ball");
    double successor = py::nextafter(endpoint, INF);
    require(!std::isfinite(successor) || Arb::from_double(successor) > value.lower(), "lower endpoint not tight");
}

static void test_direct_endpoint_conversion() {
    std::vector<Arb> values = {Arb(1L) / Arb(3L), (Arb(8L) / Arb(5L)).sqrt(), from_decimal("1.234567890123456789"), from_decimal("-1.234567890123456789")};
    for (const auto& value : values) {
        assert_upper(value);
        assert_lower(value);
    }
}

static void test_clip_coverage() {
    std::vector<double> coefficients = {-0.75, 0.25, 0.5, 0.9};
    auto right = clip_bernstein_right_f64(row(coefficients), 0.0, 2, 0.375);
    auto left = clip_bernstein_left_by_len_f64(row(coefficients), 0.0, 2, 0.625);
    require(right.second >= 0.0 && left.second >= 0.0);
    require(right.first.n[0] == 1 && right.first.n[1] == 1 && right.first.n[2] == 4);
    require(left.first.n[0] == 1 && left.first.n[1] == 1 && left.first.n[2] == 4);
    for (double x : right.first.a) require(std::isfinite(x));
    for (double x : left.first.a) require(std::isfinite(x));
    // The clip parameter is represented by an outward endpoint below.
    Q t(3L, 8L);
    double endpoint = arb_upper_f64(Arb::frac(t));
    require(endpoint >= t.to_double());
}

static void test_inherited_error_transport() {
    T3 coefficients = row({1e-300, -1e-300, 2e-300});
    double inherited = 1e-4;
    Split s = split_bernstein_axis_f64(coefficients, inherited, 2);
    auto c = clip_bernstein_right_f64(coefficients, inherited, 2, 0.5);
    require(s.err > inherited);
    require(c.second > inherited);
}

static void test_mixed_restrictions() {
    Q lower(-1L), upper(1L);
    std::vector<Q> exact;
    for (long index = 0; index < 15; index++) exact.push_back(Q(((index % 2 == 0) ? 1 : -1) * (index + 1), 17));
    std::vector<double> d;
    for (const auto& q : exact) d.push_back(q.to_double());
    T3 stored = row(d);
    double error;
    {
        Q worst(0L);
        for (size_t i = 0; i < exact.size(); i++) {
            Q diff = qabs(Q::from_double(stored.a[i]) - exact[i]);
            if (i == 0 || diff > worst) worst = diff;
        }
        error = fraction_upper_f64(worst);
    }
    for (int step = 0; step < 24; step++) {
        Q target = lower + Q(2L, 7L) * (upper - lower);
        Q parameter;
        if (step % 3 == 0) {
            double length = fraction_upper_f64((target - lower) / (upper - lower));
            parameter = Q::from_double(length);
            upper = lower + parameter * (upper - lower);
            require(upper >= target);
            auto r = clip_bernstein_right_f64(stored, error, 2, length);
            stored = r.first;
            error = r.second;
        } else if (step % 3 == 1) {
            double length = fraction_upper_f64((upper - target) / (upper - lower));
            parameter = Q(1L) - Q::from_double(length);
            lower = upper - Q::from_double(length) * (upper - lower);
            require(lower <= target);
            auto r = clip_bernstein_left_by_len_f64(stored, error, 2, length);
            stored = r.first;
            error = r.second;
        } else {
            parameter = Q(1L, 2L);
            upper = (lower + upper) / Q(2L);
            Split s = split_bernstein_axis_f64(stored, error, 2);
            stored = s.left;
            error = s.err;
        }
        std::vector<Q> left, right;
        while (!exact.empty()) {
            left.push_back(exact.front());
            right.push_back(exact.back());
            std::vector<Q> next;
            for (size_t i = 0; i + 1 < exact.size(); i++) next.push_back((Q(1L) - parameter) * exact[i] + parameter * exact[i + 1]);
            exact = next;
        }
        if (step % 3 == 1) exact.assign(right.rbegin(), right.rend());
        else exact = left;
        require(stored.a.size() == exact.size(), "zip(strict=True)");
        Q bound = Q::from_double(error);
        for (size_t i = 0; i < exact.size(); i++) require(qabs(Q::from_double(stored.a[i]) - exact[i]) <= bound);
    }
}

static void expect_value_error(const std::function<void()>& call, const std::string& reason, const std::string& what) {
    try {
        call();
    } catch (const py::ValueError& exc) {
        require(std::string(exc.what()).find(reason) != std::string::npos, std::string(exc.what()));
        return;
    }
    throw py::AssertionError(what + " accepted invalid arithmetic");
}

static void test_unresolved_geometry() {
    Arb radius = (Arb(8L) / Arb(5L)).sqrt();
    expect_value_error([&] { S6_arb_point(2L * radius - py::pow(Arb(2L), -260L), radius); }, "Unresolved cap endpoint", "S6_arb_point");
    expect_value_error([&] { Pi6_2_arb_point(Arb(2L), Arb(2L), Arb(1L) / Arb(4L), radius); }, "Unresolved pair tangency", "Pi6_2_arb_point");
}

static void test_arithmetic_guards() {
    std::vector<double> extreme = {-1e308, -1e308};
    for (int i = 0; i < 5; i++) extreme.push_back(8e307);
    Q exact_midpoint(0L);
    long comb6[7] = {1, 6, 15, 20, 15, 6, 1};
    for (size_t index = 0; index < extreme.size(); index++) exact_midpoint += Q(comb6[index]) * Q::from_double(extreme[index]);
    exact_midpoint = exact_midpoint / Q(64L);
    require(exact_midpoint > Q(0L));
    QT3 huge(1, 1, 1);
    {
        std::string digits = "1" + std::string(400, '0');
        huge(0, 0, 0) = Q::parse(digits);
    }
    std::vector<double> zeros(MAX_BERNSTEIN_DEGREE + 2, 0.0);
    expect_value_error([&] { split_bernstein_axis_f64(vec(extreme), 0.0, 0); }, "out-of-range", "split_bernstein_axis_f64");
    expect_value_error([&] { split_bernstein_axis_f64(vec(zeros), 0.0, 0); }, "tensor degree", "split_bernstein_axis_f64");
    expect_value_error([&] { clip_bernstein_right_f64(vec({1.0, -INF}), 0.0, 0, 1.0); }, "nonfinite", "clip_bernstein_right_f64");
    expect_value_error([&] { clip_bernstein_left_by_len_f64(vec({1.0, 2.0}), 0.0, 0, std::numeric_limits<double>::quiet_NaN()); }, "clip length",
                       "clip_bernstein_left_by_len_f64");
    expect_value_error([&] { clip_bernstein_right_f64(vec({1.0, 2.0}), 0.0, 0, -0.01); }, "clip length", "clip_bernstein_right_f64");
    expect_value_error([&] { outward_max_plus_error(vec({-1.0, std::numeric_limits<double>::quiet_NaN()}), 0.0); }, "nonfinite", "outward_max_plus_error");
    expect_value_error([&] { outward_max_plus_error(vec({-1.0}), -1.0); }, "coefficient error", "outward_max_plus_error");
    expect_value_error([&] { outward_max_plus_error(vec({-1.0}), INF); }, "coefficient error", "outward_max_plus_error");
    expect_value_error(
        [&] {
            Arb z = frac_to_arb(Q(0L)), o = frac_to_arb(Q(1L));
            tensor3_monomial_to_bernstein_f64_with_err(huge, z, o, z, o, z, o);
        },
        "nonfinite", "tensor3_monomial_to_bernstein_f64_with_err");
}

static void test_subnormal_restrictions_at_degree_limit() {
    double tiny = py::ulp(0.0);
    std::vector<double> d;
    for (int index = 0; index <= MAX_BERNSTEIN_DEGREE; index++) d.push_back(tiny * (double)((index % 5) - 2));
    T3 stored = vec(d);
    std::vector<Q> original;
    for (double x : d) original.push_back(Q::from_double(x));
    Split mid = split_bernstein_axis_f64(stored, 0.0, 0);
    double length = py::nextafter(1.0, 0.0);
    auto right = clip_bernstein_right_f64(stored, 0.0, 0, length);
    auto left = clip_bernstein_left_by_len_f64(stored, 0.0, 0, length);
    struct Row { const T3* approx; double error; Q parameter; bool reverse; };
    std::vector<Row> rows = {{&mid.left, mid.err, Q(1L, 2L), false}, {&right.first, right.second, Q::from_double(length), false}, {&left.first, left.second, Q::from_double(length), true}};
    for (const auto& r : rows) {
        std::vector<Q> exact = original;
        if (r.reverse) exact.assign(original.rbegin(), original.rend());
        std::vector<double> actual = r.approx->a;
        if (r.reverse) actual.assign(r.approx->a.rbegin(), r.approx->a.rend());
        require(r.error > (double)MAX_BERNSTEIN_DEGREE * tiny);
        Q bound = Q::from_double(r.error);
        for (double value : actual) {
            require(qabs(Q::from_double(value) - exact[0]) <= bound);
            std::vector<Q> next;
            for (size_t i = 0; i + 1 < exact.size(); i++) next.push_back((Q(1L) - r.parameter) * exact[i] + r.parameter * exact[i + 1]);
            exact = next;
        }
    }
}

int main() {
    return cli::run_main([&]() -> int {
        py::ctx.set_dps(65);
        test_mixed_restrictions();
        test_unresolved_geometry();
        test_direct_endpoint_conversion();
        test_clip_coverage();
        test_inherited_error_transport();
        test_arithmetic_guards();
        test_subnormal_restrictions_at_degree_limit();
        std::cout << "ENDPOINT_TRANSPORT_PASS" << std::endl;
        return 0;
    });
}
