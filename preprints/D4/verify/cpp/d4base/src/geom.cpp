#include "geom.hpp"

#include <cmath>

#include "pyfloat.hpp"
#include "pynum.hpp"

namespace d4::geom {

const double R2 = 1.5;
const double R = py::sqrt(R2);
const double BALL = py::pow(d4::PI, 2.0) * R2 * R2 / 2.0;  // 9 pi^2 / 8

double S(double d) {
    double h = d / 2.0;
    if (h >= R) return 0.0;
    double r = py::sqrt(R2 - h * h);
    return (4 * d4::PI / 3) * ((3 * R2 * R2 / 8) * d4::acos(h / R) - (h / 8) * (5 * R2 - 2 * h * h) * r);
}

static double G(double h, double x) {
    double t = d4::tan(x);
    return R2 * R2 * x - 2 * R2 * h * h * t + py::pow(h, 4.0) * (t + py::pow(t, 3.0) / 3);
}

double Pi(double h1, double h2, double u) {
    if (h1 >= R || h2 >= R) return 0.0;
    u = d4::pymax(-1.0, d4::pymin(1.0, u));
    double g = d4::acos(u);
    double a1 = d4::acos(h1 / R);
    double a2 = d4::acos(h2 / R);
    double L = d4::pymax(-a1, g - a2);
    double U = d4::pymin(a1, g + a2);
    if (L >= U) return 0.0;
    double sg = std::sin(g);
    double pc;
    if (sg < 1e-300) {
        pc = (h2 - h1 * u > 0) ? U : L;
    } else {
        pc = d4::atan2(h2 - h1 * u, h1 * sg);
    }
    pc = d4::pymax(L, d4::pymin(U, pc));
    return (d4::PI / 4) * (G(h2, pc - g) - G(h2, L - g) + G(h1, U) - G(h1, pc));
}

double amax(double d1, double d2) { return py::div(d1 * d1 + d2 * d2 - 4.0, 2.0 * d1 * d2); }

}  // namespace d4::geom
