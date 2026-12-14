// Small controls only. No cover calls.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <limits>
#include "tm.hpp"
#include "tm2.hpp"
#include "tm4.cpp"
#include "l4_arb.cpp"

thread_local unsigned scale_warning = 0;
static void check(bool condition, const char *name) {
    if (!condition) { std::fprintf(stderr, "FAIL %s\n", name); std::exit(1); }
}

static void check_guard(unsigned expect, const char *name) {
    check(scale_warning == expect, name);
    scale_warning = 0;
}

static void guards() {
    constexpr auto huge = 0x1.0000000001p1000, tiny = 0x1.0000000001p-1030;
    static_assert(l4::TINY == 0x1p-250 && l5n::TINY == l4::TINY && tm4::TINY == l4::TINY);
    auto z = l4::jscale(l4::cst(huge), tiny);
    check(z.rem < 0x1p-110, "floor alone misses error");
    check_guard(2, "L4 scale");
    auto y = l5n::jmul(l5n::cst<10>(tiny), l5n::cst<10>(huge));
    check(y.rem < 0x1p-110, "product charge alone misses error");
    check_guard(1, "L5 degree-two multiply");
    bool bad = false;
    auto r = l4::jrecip(l4::cst(0x1p-301), bad);
    check(!bad && r.c0 > 0, "reciprocal otherwise valid");
    check_guard(4, "small reciprocal");
    auto s = l5n::jsqrt(l5n::cst<7>(0x1p301), bad);
    check(!bad && s.c0 > 0, "root otherwise valid");
    check_guard(4, "large root");
    auto v = l4::cst(1.);
    v.rem = 2;
    (void)l4::jsqrt(v, bad);
    check(bad, "domain failure");
    auto x = l5n::cst<7>(1.);
    x.rem = 0x1p81;
    (void)l5n::jatan(x, bad);
    check_guard(8, "degree two spread");
    tm4::TM a{}, b{}, o{};
    tm4::Ctx ctx{};
    tm4::cnst(a, tiny, tiny);
    tm4::cnst(b, huge, huge);
    tm4::mul(o, a, b);
    check_guard(16, "degree four multiply");
    tm4::scale(o, b, tiny);
    check_guard(32, "degree four scale");
    tm4::cnst(a, 0x1p301, 0x1p301);
    tm4::sqrt(ctx, o, a);
    check_guard(64, "degree four root");
    tm4::cnst(a, 1., 1.);
    for (auto& u : a.rem) u = 0x1p170;
    tm4::atan(ctx, o, a);
    check_guard(0, "permitted wide atan");
    double lo[4], hi[4];
    tm4::bound(o, lo, hi);
    for (int j = 0; j < 4; ++j)
        check(!ctx.bad[j] && std::isfinite(lo[j]) && std::isfinite(hi[j])
              && lo[j] < -2 && hi[j] > 2, "wide range");
    a.rem[3] = 0x1p180; // spread after inflation exceeds the limit
    tm4::atan(ctx, o, a);
    check_guard(128, "excessive wide atan");
    tm4::cnst(a, 0x1p81, 0x1p81);
    tm4::atan(ctx, o, a);
    check_guard(128, "atan centre");
    std::puts("PASS eight guard bits, two old underflows, domain and widened atan controls");
}

using Mon = std::map<int, std::array<long, 4>>;
static int code(int r) {
    int k = 0, d = 0, mask = 0;
    for (int j = 9; j >= 0; --j) {
        int a = tm4::MEXP[r][j];
        check(0 <= a && a <= 4, "exponent");
        k = 5*k+a;
        d += a;
        if (a) mask |= 1<<j;
    }
    check(d == tm4::MDEG[r] && mask == tm4::MMASK[r] && d <= 4, "row data");
    return k;
}
static bool live(const tm4::TM& a, int r) {
    return !(tm4::MMASK[r] & ~a.mask) && a.lo <= tm4::MDEG[r] && tm4::MDEG[r] <= a.deg;
}
static void fill(tm4::TM& x, int mask, int l, int d, int seed) {
    x.mask = mask; x.lo = l; x.deg = d;
    for (int r = 0; r < tm4::NR; ++r) for (int j = 0; j < 4; ++j) {
        if (live(x, r)) {
            x.C[r][j] = (11*r+3*j+seed)%17-8;
            x.nrm[tm4::MDEG[r]][j] += std::fabs(x.C[r][j]);
        } else x.C[r][j] = r ? std::numeric_limits<double>::quiet_NaN() : 0.;
    }
}
static void convolution(const tm4::TM& a, const tm4::TM& b, bool square) {
    tm4::TM c{};
    for (auto& row : c.C) for (double& x : row) x = std::numeric_limits<double>::quiet_NaN();
    if (square) tm4::sqr(c, a);
    else tm4::mul(c, a, b);
    Mon exp;
    for (int r = 0; r < tm4::NR; ++r) if (live(a,r)) {
        for (int s = 0; s < tm4::NR; ++s) if (live(b,s) && tm4::MDEG[r]+tm4::MDEG[s] <= 4) {
            auto& target = exp[code(r)+code(s)];
            for (int j = 0; j < 4; ++j) target[j] += long(a.C[r][j])*long(b.C[s][j]);
        }
    }
    double norm[5][4]{};
    for (int r = 0; r < tm4::NR; ++r) if (live(c,r) || r == 0) {
        auto& target = exp[code(r)];
        for (int j = 0; j < 4; ++j) {
            check(c.C[r][j] == target[j], "convolution");
            norm[tm4::MDEG[r]][j] += std::fabs(c.C[r][j]);
        }
        exp.erase(code(r));
    }
    check(exp.empty(), "omitted row");
    for (int j = 0; j < 4; ++j) {
        check(std::isfinite(c.rem[j]) && c.rem[j] >= 0, "poison reached remainder");
        for (int k = 0; k <= 4; ++k) check(norm[k][j] == c.nrm[k][j], "norm mismatch");
    }
}
static void sparse() {
    Mon ids;
    for (int i = 0; i < tm4::NR; ++i) (void)ids[code(i)];
    check(ids.size() == 1001, "uniqueness");
    const int tests[][6] = {{1023,0,4,1023,0,4}, {1023,1,4,1023,2,4}, {0,0,0,1023,1,4},
        {5,1,4,10,2,3}, {11,2,2,838,2,4}, {123,3,4,205,2,4}, {512,0,1,1,0,1},
        {245,1,1,575,1,3}, {0,1,0,813,1,2}, {55,0,3,537,0,4}, {1023,4,4,1023,0,1}};
    for (auto& t : tests) {
        tm4::TM a{}, b{};
        fill(a, t[0], t[1], t[2], 1);
        fill(b, t[3], t[4], t[5], 5);
        convolution(a, b, false);
        convolution(b, a, false);
        convolution(a, a, true);
        convolution(b, b, true);
    }
    check_guard(0, "sparse guard");
    std::puts("PASS 44 degree-four products versus base-five integer convolution, poisoned inactive rows");
}

static void arctangents() {
    arb_t x, a, l, h;
    arb_init(x); arb_init(a); arb_init(l); arb_init(h);
    int count = 0;
    auto test = [&](double arg) {
        arb_set_d(x, arg);
        arb_atan(a, x, 256);
        auto encloses = [&](double lo, double hi) {
            check(std::isfinite(lo) && std::isfinite(hi), "atan finite");
            arb_set_d(l, lo);
            arb_set_d(h, hi);
            check(arb_le(l,a) && arb_le(a,h), "atan containment");
            ++count;
        };
        double lo, hi;
        l4::atan_bounds(arg, lo, hi); encloses(lo, hi);
        l5n::atan_bounds_ref(arg, lo, hi); encloses(lo, hi);
        l5n::atan_bounds(arg, lo, hi); encloses(lo, hi);
        check(tm4::atan_bounds(arg, lo, hi), "atan4 valid");
        encloses(lo, hi);
    };
    for (int i = 0; i <= 128; ++i) {
        double a0 = i / 128.;
        for (double t : {a0, l4::dn(a0), l4::up(a0)}) { test(t); test(-t); }
    }
    for (double t : {0x1p-1074,0x1p-1022,0x1p-1000,0x1p-359,0x1p-300,0x1p-50,1.,2.,0x1p80}) {
        test(t); test(-t);
    }
    double b = l4::dn(1./128);
    check(int(64*b+.5)==1 && b-1./64 == -1./128 && b<1./128, "rounded index and subtraction");
    double c = l4::dn(b); // 2^-7 - 2^-59, last argument below the rounded index transition
    check(int(64*c+.5)==0, "last zero index");
    test(c); test(-c);
    arb_clear(x); arb_clear(a); arb_clear(l); arb_clear(h);
    std::printf("PASS %d scalar atan enclosures against Arb, including rounded-index boundary\n", count);
}

static void serial_guard(arb_t value, arb_srcptr R) {
    const double positive[6] = {4.5,4.5,4.5,4.5,4.5,4.5};
    check(flint_get_num_threads()==1 && l4_v_test(positive,3,0,nullptr,nullptr), "serial value");
    l4_arb_eval_counters(nullptr,nullptr,1);
    flint_set_num_threads(2);
    check(flint_get_num_threads()==2, "nonserial control setup");
    for (int mode : {0,1,2}) {
        arb_one(value);
        check(l4_plackett_phi4_ex(value,R,40,64,mode,nullptr)==L4A_NOT_SERIAL &&
              !arb_is_finite(value), "nonserial quadrature");
    }
    int status;
    double lo;
    check(!l4_v_test(positive,3,0,&lo,&status) && status==L4A_NOT_SERIAL &&
          lo==-INFINITY, "nonserial value");
    slong n0, n1;
    l4_arb_eval_counters(&n0,&n1,0);
    check(n0==0 && n1==0, "nonserial callbacks");
    flint_set_num_threads(1);
    check(l4_v_test(positive,3,0,nullptr,nullptr), "restored serial value");
    std::puts("PASS nonserial FLINT rejected before quadrature, serial value restored");
}

static void quadrature() {
    arb_ptr R = _arb_vec_init(16);
    arb_t value;
    arb_init(value);
    for (int i = 0; i < 4; ++i) arb_one(R+5*i);
    for (int j : {1,4,11,14}) arb_set_d(R+j, .5);
    fmpq_t target;
    fmpq_init(target);
    fmpq_set_si(target, 1, 9);
    check(l4_plackett_phi4(value,R,40,64)==L4A_OK && arb_contains_fmpq(value,target) &&
          mag_cmp_2exp_si(arb_radref(value),-30)<0, "two independent pairs give 1/9");
    serial_guard(value,R);
    arb_set_si(R+1,2);
    check(l4_plackett_phi4(value,R,40,64)==L4A_BAD_INPUT, "asymmetric");
    arb_set_si(R+4,2);
    check(l4_plackett_phi4(value,R,40,64)==L4A_NOT_DOMAIN, "indefinite");
    const double regular[6] = {4,4,4,4,4,4}, invalid[6] = {8,8,8,8,8,8};
    check(l4_point_arb(value, regular,3,64,40)==L4A_OK && arb_contains_zero(value), "regular score");
    check(!l4_v_test(regular,3,0,nullptr,nullptr), "strict sign at equality");
    check(!l4_v_test(invalid,3,0,nullptr,nullptr), "outside domain");
    check(!l4_v_test(regular,3,NAN,nullptr,nullptr), "NaN");
    fmpq_clear(target);
    arb_clear(value);
    _arb_vec_clear(R,16);

    Plk q{};
    plk_init(&q);
    q.mode = 1;
    for (int i = 0; i < 6; ++i) {
        arb_set_d(q.r+i, (i==0 || i==5) ? .5 : 0.);
        q.skip[i] = arb_is_zero(q.r+i);
    }
    acb_t t, realval, big, box;
    acb_init(t); acb_init(realval); acb_init(big); acb_init(box);
    for (double d : {.5, .875}) {
        arb_set_d(q.r+5, d);
        plk_coeffs(&q,128);
        acb_one(t);
        integrand_fast(realval,t,&q,1,128);
        check(acb_is_finite(realval), "real branch");
        mag_set_ui_2exp_si(arb_radref(acb_imagref(t)),1,-12);
        check(bool(bound_box(big,t,&q,128)) == (d==.5), "power series selection");
        check(complex_box(box,t,1,&q,128) && acb_contains(box,realval), "complex logarithms");
        integrand_fast(big,t,&q,1,128);
        check(acb_is_finite(big) && acb_contains(big,realval), "analytic enclosure");
        integrand_fast(big,t,&q,0,128);
        check(acb_is_finite(big) && acb_contains(big,realval), "complex point enclosure");
    }
    acb_set_si(t,2);
    check(!bound_box(big,t,&q,128) && !complex_box(big,t,1,&q,128), "cut rejection");
    integrand_fast(big,t,&q,1,128);
    check(!acb_is_finite(big), "real singularity");
    mag_set_ui_2exp_si(arb_radref(acb_imagref(t)),1,-12);
    integrand_fast(big,t,&q,1,128);
    check(!acb_is_finite(big), "complex singularity");
    acb_clear(t); acb_clear(realval); acb_clear(big); acb_clear(box);
    plk_clear(&q);
    std::puts("PASS orthant 1/9, exact regular control, domain, strict sign, both analytic branches and cuts");
}
int main() {
    tm4::init();
    check(l5n::fp_env_ok(), "environment");
    guards();
    sparse();
    arctangents();
    quadrature();
    flint_cleanup();
}
