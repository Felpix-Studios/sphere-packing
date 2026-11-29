#include "jx.hpp"

namespace d4g {

py::Q floordiv_q(const py::Q& a, const py::Q& b) {
    if (b.is_zero()) throw py::ZeroDivisionError("Fraction(%s, 0)");
    py::Q quotient = a / b;
    fmpz_t f;
    fmpz_init(f);
    fmpz_fdiv_q(f, fmpq_numref(quotient.v), fmpq_denref(quotient.v));
    py::Q r = py::Q::from_fmpz(f);
    fmpz_clear(f);
    return r;
}

py::Q q_of_big(const std::string& decimal) { return py::Q::from_integer_string(decimal); }

bool q_fits_i64(const py::Q& q) { return q.is_integer() && fmpz_fits_si(fmpq_numref(q.v)); }

i64 q_to_i64(const py::Q& q) {
    if (!q_fits_i64(q)) throw py::OverflowError("value does not fit in 64 bits");
    return (i64)fmpz_get_si(fmpq_numref(q.v));
}

}  // namespace d4g
