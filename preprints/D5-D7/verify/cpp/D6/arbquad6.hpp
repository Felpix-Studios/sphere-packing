// Rigorous integrals over [0, 1] with FLINT's acb_calc_integrate (adaptive Gauss-Legendre with
// rigorous error bounds), for the D6 geometry controls that replace SciPy quad and tplquad.
// Unlike common/arbquad.hpp the integrand receives `order` (0: enclose f on the ball; nonzero: f
// must be analytic on the ball or return a non-finite value), so that sqrt and powers of
// quantities that stay positive are flagged through acb_sqrt_analytic. The integrand may itself
// call integrate01 with the complex ball as a parameter (nested integrals): the inner result then
// encloses the inner integral for every parameter value in the ball.
#pragma once
#include <flint/acb.h>
#include <flint/acb_calc.h>
#include <flint/mag.h>

#include <functional>

#include "../common/pyerr.hpp"

namespace arbquad6 {

using Integrand = std::function<void(acb_t out, const acb_t x, slong order, slong prec)>;

namespace detail {
inline int trampoline(acb_ptr out, const acb_t x, void* param, slong order, slong prec) {
    (*static_cast<const Integrand*>(param))(out, x, order, prec);
    return 0;
}
}  // namespace detail

// res = integral of f over the real interval [0, 1], absolute tolerance 2^-tol_bits, working precision prec.
// require_finite: throw if the result is not finite (the outermost call); nested calls pass false.
// eval_limit: 0 for the library default.
inline void integrate01(acb_t res, const Integrand& f, slong tol_bits, slong prec, bool require_finite = true, slong eval_limit = 0) {
    acb_t lo, hi;
    acb_init(lo);
    acb_init(hi);
    acb_zero(lo);
    acb_one(hi);
    mag_t tol;
    mag_init(tol);
    mag_set_ui_2exp_si(tol, 1, -tol_bits);
    acb_calc_integrate_opt_t options;
    acb_calc_integrate_opt_init(options);
    if (eval_limit > 0) options->eval_limit = eval_limit;  // a nested call on a wide parameter ball gives up early, with a wide but rigorous ball
    acb_calc_integrate(res, detail::trampoline, const_cast<Integrand*>(&f), lo, hi, tol_bits, tol, options, prec);
    mag_clear(tol);
    acb_clear(lo);
    acb_clear(hi);
    // A nested call must not throw through FLINT's C frames: it returns the non-finite ball, which the
    // enclosing integrator treats as an evaluation failure and answers by subdividing.
    if (require_finite && !acb_is_finite(res)) throw py::ArithmeticError("rigorous integral did not produce a finite enclosure");
}

// x * sqrt(x) with the analyticity check: indeterminate when the ball touches the cut of sqrt.
inline void pow_3_2(acb_t out, const acb_t x, slong order, slong prec) {
    acb_t s;
    acb_init(s);
    acb_sqrt_analytic(s, x, order != 0, prec);
    acb_mul(out, x, s, prec);
    acb_clear(s);
}

}  // namespace arbquad6
