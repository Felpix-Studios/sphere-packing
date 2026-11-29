// Mirrors verify/truncated_cell/geom.py: cap and pair-overlap volumes inside B(0, R), R^2 = 3/2,
// unit-ball scale, in binary64. Every operation follows the Python expression order.
#pragma once

namespace d4::geom {

extern const double R2;
extern const double R;
extern const double BALL;

double S(double d);
double Pi(double h1, double h2, double u);
double amax(double d1, double d2);

}  // namespace d4::geom
