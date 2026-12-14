"""Exact check of the polynomial identity used in solid-angle-derivation.md:
prod_cyc [(x - y z) + i D] = -(1/2)(1 - x)(1 - y)(1 - z)(N + i D)^2  modulo  D^2 = 1 - x^2 - y^2 - z^2 + 2xyz,
N = 1 + x + y + z; and N^2 + D^2 = 2(1 + x)(1 + y)(1 + z) modulo the same relation. Plus a float check of the
final formula and its branch against Girard's area (not evidence)."""
import sympy as sp, numpy as np, math
x, y, z, D = sp.symbols('x y z D', real=True)
I = sp.I
G = 1 - x**2 - y**2 - z**2 + 2*x*y*z
N = 1 + x + y + z
lhs = ((x - y*z) + I*D) * ((y - z*x) + I*D) * ((z - x*y) + I*D)
rhs = -sp.Rational(1, 2) * (1 - x) * (1 - y) * (1 - z) * (N + I*D)**2
diff = sp.expand(lhs - rhs)
red = sp.expand(sp.rem(sp.Poly(diff, D), sp.Poly(D**2 - G, D)).as_expr())
print('identity 1 remainder:', red)
red2 = sp.expand(sp.rem(sp.Poly(sp.expand(N**2 + D**2 - 2*(1+x)*(1+y)*(1+z)), D), sp.Poly(D**2 - G, D)).as_expr())
print('identity 2 remainder:', red2)
rng = np.random.default_rng(1)
worst = 0; nneg = 0
for _ in range(20000):
    a, b, c = (v / np.linalg.norm(v) for v in rng.normal(size=(3, 3)))
    d = np.linalg.det(np.array([a, b, c]))
    if abs(d) < 1e-6: continue
    if d < 0: b, c = c, b; d = -d
    def ang(p, q, r):  # angle at p between arcs p->q and p->r
        tq = q - (p @ q) * p; tr = r - (p @ r) * p
        return math.acos(np.clip(tq @ tr / np.linalg.norm(tq) / np.linalg.norm(tr), -1, 1))
    E = ang(a, b, c) + ang(b, c, a) + ang(c, a, b) - math.pi
    n = 1 + a @ b + b @ c + c @ a
    E2 = 2 * math.atan2(d, n)
    worst = max(worst, abs(E - E2)); nneg += n < 0
print(f'float: max |Girard - 2 atan2(D, N)| = {worst:.2e}; samples with N < 0: {nneg}')
