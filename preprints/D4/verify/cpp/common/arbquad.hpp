// Rigorous one-dimensional integrals with FLINT's acb_calc_integrate (adaptive Gauss-Legendre with
// rigorous error bounds). It replaces scipy.integrate.quad in the numeric regression controls:
// the result is an Arb ball that contains the exact integral, so an inequality on it is a proof
// and not a tolerance check on a float.
//
//   Arb J = arbquad::integrate(f, a, b);
//
// f(out, x, prec) must set out to the value of an analytic function at the complex ball x. The
// controls use polynomials, so f is entire. A function that is not analytic on the whole path
// must return an indeterminate ball (acb_indeterminate) instead of a value; the integral is then
// not finite and integrate() raises.
#pragma once
#include <flint/acb.h>
#include <flint/acb_calc.h>
#include <flint/mag.h>

#include <functional>

#include "arbx.hpp"
#include "pyerr.hpp"

namespace arbquad {

using Integrand = std::function<void(acb_t out, const acb_t x, slong prec)>;

namespace detail {
inline int trampoline(acb_ptr out, const acb_t x, void* param, slong /*order*/, slong prec) {
    (*static_cast<const Integrand*>(param))(out, x, prec);
    return 0;
}
}  // namespace detail

// Integral of f over the real interval [a, b] to about `goal_bits` bits (default: the working precision).
inline py::Arb integrate(const Integrand& f, const py::Arb& a, const py::Arb& b, slong goal_bits = 0, slong prec = 0) {
    if (prec <= 0) prec = py::ctx.prec;
    if (goal_bits <= 0) goal_bits = prec - 20;
    acb_t lo, hi, res;
    acb_init(lo);
    acb_init(hi);
    acb_init(res);
    arb_set(acb_realref(lo), a.v);
    arb_set(acb_realref(hi), b.v);
    mag_t tol;
    mag_init(tol);
    mag_set_ui_2exp_si(tol, 1, -goal_bits);
    acb_calc_integrate_opt_t options;
    acb_calc_integrate_opt_init(options);
    int status = acb_calc_integrate(res, detail::trampoline, const_cast<Integrand*>(&f), lo, hi, goal_bits, tol, options, prec);
    py::Arb out;
    bool ok = acb_is_finite(res) && arb_contains_zero(acb_imagref(res));
    if (ok) arb_set(out.v, acb_realref(res));
    mag_clear(tol);
    acb_clear(lo);
    acb_clear(hi);
    acb_clear(res);
    (void)status;  // ARB_CALC_SUCCESS or not: the ball is rigorous either way; its width is checked by the caller
    if (!ok) throw py::ArithmeticError("rigorous integral did not produce a finite real enclosure");
    return out;
}

}  // namespace arbquad
