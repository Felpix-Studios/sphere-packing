"""Check the signed prices in section 7.6 and the allowance in section 7.9.

Use exact Sturm sequences for the five price bounds, independently of
the Bernstein subdivision in the main checker. The residual errors are
inputs from the printed table. The full expansions certify those inputs.
Read the printed bounds from the bundled LaTeX sources and the rational
coefficients from the original witnesses. No compiled replay is needed.
"""
import argparse
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SECTIONS = ROOT / "latex/sections"
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "data/verify"))
from common import DATA, need, read, verify_files


def chebyshev(coefficients):
    """Expand a first-kind series in the mapped coordinate."""
    # Expand by Clenshaw's recurrence in ascending powers of the mapped variable.
    u = v = []
    for a in coefficients[:0:-1]:
        w = [a] + [2 * x for x in u]
        for j, x in enumerate(v):
            w[j] -= x
        v, u = u, w
    p = [coefficients[0]] + u
    for j, x in enumerate(v):
        p[j] -= x
    need(len(p) == 17 and p[-1] != 0, "expected a degree-16 polynomial")
    for x in (-1, 1):
        need(sum(c * x**i for i, c in enumerate(p)) ==
             sum(c * x**i for i, c in enumerate(coefficients)), "Chebyshev endpoint mismatch")
    return p


def sturm(p):
    """Check strict endpoint signs and count variations at -1 and 1."""
    need(len(p) > 1 and p[-1] and all(type(q) is Q for q in p), "rational polynomial")
    chain = [p, [j * p[j] for j in range(1, len(p))]]
    while len(chain[-1]) > 1:
        r, divisor = chain[-2].copy(), chain[-1]
        while len(r) >= len(divisor):
            q = r[-1] / divisor[-1]
            offset = len(r) - len(divisor)
            for i, x in enumerate(divisor):
                r[i + offset] -= q * x
            while r and not r[-1]:
                r.pop()
        need(r, "zero remainder before the constant term")
        # Scaling the negative remainder by a positive constant preserves signs.
        chain.append([-x / abs(r[-1]) for x in r])

    def at(x):
        values = [sum(c * x**i for i, c in enumerate(f)) for f in chain]
        need(values[0] > 0, "nonpositive endpoint")
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return at(-1), at(1)


def variations(coefficients, limit):
    p = [-x for x in chebyshev(coefficients)]
    p[0] += limit
    return sturm(p)


def marked_polynomial(price, rho, c, floor):
    """276 times the residual price on [-1,c], less the printed sum bound."""
    need(len(price) == 17 and len(rho) == 24 and all(r >= 0 for r in rho)
         and 0 < c < 1 and floor < 0, "marked price inputs")
    # x = xi_c(t), so 2t = c-1 + (c+1)x. Generate U_j(t) by recurrence.
    p = chebyshev(price) + [Q(0)] * 8
    p[0] -= sum(rho) / 23 + floor / 276
    prev, curr = [], [Q(1)]
    for j, r in enumerate(rho, 1):
        nxt = [Q(0)] * (j + 1)
        for k, a in enumerate(curr):
            nxt[k] += (c - 1) * a
            nxt[k + 1] += (c + 1) * a
        for k, a in enumerate(prev):
            nxt[k] -= a
        prev, curr = curr, nxt
        for k, a in enumerate(curr):
            p[k] -= r * a / (j + 1)
    while p and not p[-1]:
        p.pop()
    p = [276 * a for a in p]
    # At both ends use the explicit second-kind formula as a separate check.
    for x, t in ((-1, Q(-1)), (1, c)):
        def kernel(j):
            return sum((-1)**k * comb(j-k, k) * (2*t)**(j-2*k)
                       for k in range(j//2+1)) / (j+1)
        residual = sum(a * x**i for i, a in enumerate(price))
        residual -= sum(r * (kernel(j) + Q(1, 23)) for j, r in enumerate(rho, 1))
        need(sum(a * x**i for i, a in enumerate(p)) == 276 * residual - floor,
             "marked endpoint mismatch")
    return p


def check_marked(jobs):
    text = (SECTIONS / "stars.tex").read_text()
    text = text.split(r"\label{stars:marked}", 1)[1].split(r"\label{stars:harmonic}", 1)[0]
    m, = map(Q, re.findall(r"Put \$M=(\d+\.\d+)\$", text))
    need(m > 0 and m*m > 54, "Cauchy bound")
    objectives, = re.findall(r"\\lambda&\s*(\.\d+)&(\.\d+)", text)
    errors = re.findall(r"10\^\{?(\d+)\}?e_([234AB])&(\d*\.\d+)&(\d*\.\d+)", text)
    need([(power, key) for power, key, _, _ in errors] ==
         [("12", "2"), ("6", "3"), ("11", "4"), ("8", "A"), ("8", "B")], "error scales")
    costs = (Q(276), Q(92), Q(10626), 276*m, 12*(m*m-1))
    bounds, = re.findall(r"\\sum V\s*&(-\.\d+)&(-\.\d+)", text)
    rows = re.findall(r"\\mathrm (I|\{II\})&(\.\d+)&(\.\d+)&(\.\d+)&(\.\d+)&(-\.\d+)", text)
    sources = [("I", "s2al4", "s2aq4", "s2axp1/interval.json"),
               ("II", "s2cl3", "s2cq3", "s2cp3/split.json")]
    for i, (row, floor, source) in enumerate(zip(rows, map(Q, bounds), sources, strict=True)):
        name, low, quartet, path = source
        c, b0, b1, objective, v0 = map(Q, row[1:])
        doc = read(jobs / low / "low.json")
        minorant = read(jobs / path)
        need(row[0].strip("{}") == name and minorant["lower"] == low and minorant["quartet"] == quartet
             and type(minorant["index"]) is int and minorant["index"] == 3
             and doc["version"] == "AX16-1", "marked linkage")
        need(all(type(minorant[k]) is str for k in ("c", "b", "bmin")) and
             [Q(minorant[k]) for k in ("c", "b", "bmin")] == [c, b0, b1] and
             0 < b1 < b0 < 1 and objective > 0 and v0 < floor, "marked row")
        need(all(type(d["v"]) is list and all(type(v) is str for v in d["v"])
                 for d in (doc, minorant)), "rational prices")
        # Each of the five absolute errors enters once with its own multiplicity.
        cost = sum(w * Q(e[i + 2]) / 10**int(e[0]) for w, e in zip(costs, errors, strict=True))
        need(type(doc["u"]) is str and Q(doc["u"]) >= Q(objectives[i]) > objective + cost,
             "marked objective after paying for residuals")
        p = marked_polynomial(list(map(Q, doc["v"])), list(map(Q, minorant["v"])), c, floor)
        left, right = sturm(p)
        need(left == right, ("marked price bound has a root", name, left, right))
        need((len(p) - 1, left) == [(16, 8), (21, 11)][i],
             ("unexpected degree or Sturm count", name, len(p) - 1, left))
        print("MARKED", name, "degree", len(p) - 1, "variations", left, right)


def check():
    text = (SECTIONS / "radial.tex").read_text()
    fields = re.findall(r"(\\gamma|[AMF])\\le\s*([0-9]*\.[0-9]+)", text)
    need([k for k, _ in fields] == [r"\gamma", "A", "M", "F"], "printed bounds")
    gamma, A, M, F = [Q(s) for _, s in fields]
    jobs = DATA / "star/sharp-count/jobs"
    whole = read(jobs / "s2tdl2/direct.json")["whole"]
    face = read(jobs / "s2tdq2/face.json")
    lower = whole["lower"]
    count, = lower["gram"]["count"]
    need(type(count) is int and 0 <= count and type(lower["shift"]) is type(face["scale"]) is int
         and lower["shift"] == face["scale"] == 192,
         "count or scale")
    need(len(face["h"]) == 147 and type(face["degree"]) is int and face["degree"] == 14 and
         all(type(v) is int for v in face["h"]), "face data")
    need(len(whole["alpha"]) == 10 and len(lower["r"]) == 51 and
         all(isinstance(x, str) for x in whole["alpha"] + lower["r"]), "rational coefficients")
    need(Q(count, 2**192) <= gamma and max(map(Q, whole["alpha"])) <= A and
         Q(sum(map(abs, face["h"])), 2**192) <= F, "insufficient allowance")
    # The endpoints alone would miss all 16 interior roots of 1/2 + T_16.
    a, b = variations([Q(0)] * 16 + [Q(-1)], Q(1, 2))
    need(a - b == 16, "Sturm control")
    check_marked(jobs)
    for i in range(3):
        coeffs = list(map(Q, lower["r"][17*i:17*i+17]))
        left, right = variations(coeffs, M)
        need(left == right, ("price bound has a root", i, left, right))
        need(left == 8, ("unexpected Sturm count", i, left))
        print("PRICE", i, "variations", left, right)
    C = 78 * gamma / 24 + 24 * A + 288 * M / 22 + 2304 * F
    need(C < Q("47922.528") and Q(".254675") + C / 10**6 < Q(".302598"),
         "shortfall cost")
    print("PASS_RADIAL marked=2 prices=3 face=147 cost_upper=" + str(C))


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    verify_files()
    check()
