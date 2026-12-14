"""Small independent rational checks for numerical.md. No cover calls."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import re
import runpy

A = Path(__file__).resolve().parents[1]
C = A / "five/src"
U = F(1, 2**53)
ETA = F(1, 2**1074)
I = F(1.0 + 1e-10)
J = F(1.0 + 1e-12)
D = F(1.0 + 1e-9)
Z = F(1, 2**250)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def reject(control, label):
    try:
        control()
    except ValueError:
        return
    raise ValueError("missed control " + label)


def gamma(n):
    return n * U / (1 - n * U)


def atan_near_zero(x):
    check(-F(1, 2) <= x <= F(1, 2), "atan radius")
    x2 = x*x
    term = x
    s = term
    for j in range(1, 64):
        term *= -x2
        s += term / (2*j+1)
    t = s - term * x2 / 129
    return min(s, t), max(s, t)


def atan_grid(k):
    check(type(k) is int and 0 <= k <= 64, "grid")
    # atan(x) = atan(1/2) + atan((2x-1)/(x+2)).
    x = F(k, 64)
    a, b = atan_near_zero(F(1, 2))
    c, d = atan_near_zero((2*x-1)/(x+2))
    return (a+c, b+d) if k else (F(0), F(0))


def numeric(s):
    s = s.strip()
    return F(float.fromhex(s) if "0x" in s else float(s))


def constant(text, key):
    xs = re.findall(r"^(?:inline )?(?:constexpr|const) double " + key + r" = ([^;]+);", text, re.M)
    check(len(xs) == 1, "lost or duplicate constant " + key)
    return numeric(xs[0])


def table(text, key):
    arr = re.findall(r"^inline constexpr double ATAN_" + key + r"\[65\] = \{([^}]+)\};", text, re.M)
    check(len(arr) == 1, "lost or duplicate table")
    vals = [numeric(s) for s in arr[0].split(",") if s.strip()]
    check(len(vals) == 65, "table width")
    return vals


def tables():
    # The guarded files already contain the shared inline constants.
    lo, hi = atan_grid(64)
    p, q = 4*lo, 4*hi
    ct = 0
    for f in (A/"four/fp.hpp", C/"l5n/tm2/fp2.hpp"):
        text = f.read_text()
        pl, ph, sl, sh = (constant(text, t) for t in ("PI_LO", "PI_HI", "SQ2_LO", "SQ2_HI"))
        check(3 < pl < p < q < ph < 4 and ph-pl == 4*U, "pi")
        check(1 < sl < sh < 2 and sl**2 < 2 < sh**2 and sh-sl == 4*U, "sqrt(2)")
        check((sl+U)**2 < 2 < (sh-U)**2, "nearest sqrt")
        af = f.with_name(f.name.replace("fp", "atan_table"))
        h = af.read_text()
        low, high = table(h, "LO"), table(h, "HI")
        for i, (l, r) in enumerate(zip(low, high, strict=True)):
            a, b = atan_grid(i)
            check(l <= a <= b <= r, "grid enclosure")
            ct += 1
        reject(lambda: table(h.replace("ATAN_HI[65]", "ATAN_HI[64]"), "HI"), "width")
    t = (C / "l5/tm/tm4.cpp").read_text()
    for lit in ("PI_LO = 3.141592653589793", "PI_HI = std::nextafter(3.141592653589793, INFINITY)",
                "SQ2_LO = std::nextafter(1.4142135623730951, -INFINITY)",
                "SQ2_HI = std::nextafter(1.4142135623730951, INFINITY)"):
        check(t.count(lit) == 1, "degree four literal")
    check(F(3.141592653589793) == pl and F(1.4142135623730951) == (sl+sh)/2, "same constants")
    check(2*p*F(0.1591549431) > 1, "upper 1/(2 pi)")
    reject(lambda: check(2*p*F(0.1591549430) > 1, "lowered"), "1/(2 pi)")
    reject(lambda: atan_grid(F(3, 2)), "fractional index")
    v = F(1, 127)
    check((1+F(1, 2**46))*(1+gamma(12))/128+4*ETA < v, "v width")
    s = v*v*(F(1,3)+v*v*(F(1,5)+v*v/7))
    check(gamma(16)*s + U*(1+(1+gamma(16))*s) + U/(1-U) + v**8/9 < 3*U, "table error")
    check(F(0.0986)**21/21 < F(1e-22), "half-angle tail")
    print(f"PASS {ct} grid enclosures, pi, sqrt(2), mag constant, two atan bounds")


def margins():
    check(I*(1-gamma(4096)) > 1 + F(8, 10**11), "relative reserve")
    check(D*(1-U) > J*(1+gamma(2))/(1-F(1,2**31)), "tau margin")
    check(J*(1-U)**2 > 1, "tau inflation")
    check(min(J*(1-gamma(200)), 1/(F(1-1e-12)*(1+gamma(200)))) > 1, "direct reserve")
    check(32*2**11*U < F(1,10**10), "triangle absolute")
    for r, n, slack, terms in [(F(1e-15), 4, F(1e-13), 96), (F(4e-15), 16, F(1e-12), 1056)]:
        check(r > max(gamma(n), gamma(6), 2*U), "products and linear combinations")
        check(4*r > U/(1-U) + U, "reciprocal and scale")
        check(8*r > 40*U > gamma(24)+(1+gamma(24))*gamma(4), "atan expansion")
        check(slack*(1-gamma(terms))/100*99 > gamma(terms), "endpoint slack")
        check(slack*2**52 > 400, "subnormal slack")
    for k in (3, 24, 48):
        c = F(1.0/k)
        check(0 < 1/(k*c)-1 < U, "inexact scalar")
    check(2**30 * 2**100 * 2**300 * 2**140 * 16 * ETA < Z/2, "underflow reserve")
    check((2**180)**5 == 2**900 and 2**901 < 2**1023, "degree four spread")
    check((2**80)**3 == 2**240, "degree two spread")
    # Old jscale error, data represented by exact rationals. A binade 2^-30 has ulp 2^-82.
    a, c = F(2**1000)*(1+F(1,2**40)), F(1,2**1030)*(1+F(1,2**40))
    b = F(1,2**30)*(1+F(1,2**39))
    check(a*c-b == F(1,2**110) and Z < a*c-b < F(1,2**83), "small scale error")
    check(F(1e-15)*c < ETA/2 and 0 < c < F(1,2**900), "scale guard")
    check((F(1,2**11)/16) == F(1,2**15), "angle floor")
    check(F(1,2**11)/6 > F(1,2**14) and F(3, 8*2**28) > F(1, 2**30), "derivative floor")
    print("PASS ordinary, underflow, tau, spread, direct, endpoint margins and old scale rejection")


def rows():
    v = range(10)
    lists = [list(combinations_with_replacement(v, k)) for k in range(5)]
    check(list(map(len, lists)) == [1, 10, 55, 220, 715], "degrees")
    m = sum(lists, [])
    codes = {sum((a+1)*11**k for k, a in enumerate(t[::-1])) for t in m}
    check(len(codes) == 1001 and min(codes) == 0 and max(codes) == 14640, "row codes")
    cnt = Counter(tuple(sorted(x+y)) for a in range(5) for b in range(5-a) for x in lists[a] for y in lists[b])
    check(set(cnt) == set(m) and sum(cnt.values()) == 10626 and max(cnt.values()) == 16, "pairs")
    check(all(cnt[t] == prod(t.count(k)+1 for k in set(t)) for t in m), "partitions")
    print("PASS 1001 row codes, 10626 ordered products, multiplicity 16")


def prod(seq):
    p = 1
    for x in seq:
        p *= x
    return p


def geometry():
    # Each monomial is a tuple of sorted pair indices in K4.
    v = range(4)
    edges = list(combinations(v, 2))
    def m(*pairs):
        return tuple(sorted(edges.index(tuple(sorted(z))) for z in pairs))
    def sgn(p):
        return (-1)**sum(p[i] > p[j] for i, j in edges)
    det = Counter()
    for p in permutations(v):
        det[m(*[(i, p[i]) for i in v if i != p[i]])] += sgn(p)
    goal = Counter({():1})
    for e in edges:
        goal[m(e,e)] -= 1
    for i, j, k in combinations(v, 3):
        goal[m((i,j),(j,k),(k,i))] += 2
    for i, j, k, l in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        goal[m((i,j),(i,j),(k,l),(k,l))] += 1
    for i, j, k, l in [(0,1,2,3),(0,1,3,2),(0,2,1,3)]:
        goal[m((i,j),(j,k),(k,l),(l,i))] -= 2
    check(det == goal, "determinant")
    for i, j in edges:
        k, l = sorted(set(v)-{i,j})
        def mul(a,b):
            out = Counter()
            for e, f in a.items():
                for g, h in b.items():
                    out[tuple(sorted(e+g))] += f*h
            return out
        om = Counter({():1, m((i,j),(i,j)):-1})
        def schur(k,l):
            z = mul(om,Counter({() if k == l else m((k,l)):1}))
            for a,b in [(i,j),(j,i)]:
                z[m((a,k),(a,l))] -= 1
                z[m((a,b),(a,k),(b,l))] += 1
            return z
        c = schur(k,l)
        left = mul(schur(k,k),schur(l,l))
        left.subtract(mul(c,c))
        check(left == mul(om,det), "Schur")
    for n in (2,3,4):
        for z in range(n+1):
            s = [int(i == z) for i in range(n+1)]
            for i in range(n):
                for k in range(n-1,i-1,-1):
                    s[k] += s[k+1]
            from math import comb
            check(s == [comb(z,k) for k in range(n+1)], "shift")
    print("PASS determinant monomials, six exact Schur identities and all shift coefficients")


if __name__ == "__main__":
    tables()
    margins()
    rows()
    geometry()
