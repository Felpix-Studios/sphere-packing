"""Exact exterior Gram verifier for the 24-site Half A energy bound.

exterior(path) -> (tuple of 5 Fractions, effective Gain as a Fraction).
Use a full.py .npz for proposal conversion or a solver-independent JSON file.
On a valid payload, sum_j mu_j ||sum_i Y_j(u_i)||^2 >= Gain * sum_e h_e^2.
Only the optional .npz importer depends on NumPy.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, gcd, lcm
from pathlib import Path
import json
import re

D = Q(17, 625)
FORMAT = "d4-exterior-gram-v1"
A_LO = Q(7071067811865475, 10**16)
A_HI = A_LO + Q(1, 10**16)
# q_j^2, f_j^2 and q_j*f_j/a for a = 1/sqrt(2).
QQ = tuple(Q(n, 512) for n in (2, 9, 32, 25, 18))
FF = tuple(Q(n, 256) for n in (128, 225, 128, 25, 0))
QF = tuple(Q(n, 256) for n in (16, 45, 64, 25, 0))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def encode(x):
    return [x.numerator, x.denominator]


def decode(pair):
    require(type(pair) is list and len(pair) == 2, "rational width")
    n, d = pair
    require(type(n) is int and type(d) is int, "nonintegral rational fields")
    require(d > 0 and gcd(n, d) == 1, "noncanonical rational")
    return Q(n, d)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def from_npz(path):
    """Propose exact rational data. Only verify() can accept a proposal."""
    import numpy as np

    with np.load(path, allow_pickle=False) as raw:
        require(len(raw.files) == len(set(raw.files)), "duplicate NPZ key")
        names = [k for k in raw.files if re.fullmatch(r"O[0-9]+", k)]
        g = len(names)
        require(5 <= g <= 64 and set(names) == {f"O{i}" for i in range(g)}, "harmonic inventory")
        tau = raw["tau"]
        require(tau.shape == () and tau.dtype == np.float64 and np.isfinite(tau), "tau format")
        mu, lower = [], []
        for i in range(g):
            block = raw[f"O{i}"]
            n = 3 if i < 5 else 2
            require(block.shape == (n, n) and block.dtype == np.float64, "matrix shape or type")
            require(np.isfinite(block).all(), "nonfinite matrix")
            if i < 5:
                mu.append(encode(Q(float(block[0, 0]))))
            # Cross entries with the inner row will be set by the proof.
            aa = Q(float(block[-2, -2]))
            ab = (Q(float(block[-2, -1])) + Q(float(block[-1, -2]))) / 2
            bb = Q(float(block[-1, -1]))
            pad = Q(1, 10**7)
            lower.append([encode(aa + pad), encode(ab), encode(bb + pad)])
    return dict(format=FORMAT, degree=g, tau=encode(Q(float(tau))), mu=mu,
                lower=lower, eta=encode(Q(1, 10**5)))


def positive(tau, mu, lower):
    """Check the two-dimensional Schur complement before any sign test."""
    require(tau > 0 and all(x > 0 for x in mu), "nonpositive leading scalar")
    require(A_LO**2 < Q(1, 2) < A_HI**2, "radical bracket")
    for j, (aa, ab, bb) in enumerate(lower):
        if j < 5:
            m = mu[j]
            aa = m*aa - tau**2*QQ[j]
            bb = m*bb - tau**2*D**2*FF[j]
            cross = max((m*ab - tau**2*D*QF[j]*a)**2 for a in (A_LO, A_HI))
        else:
            cross = ab**2
        require(aa > 0 and bb > 0 and aa*bb > cross, f"indefinite harmonic {j+1}")


def power(weights):
    """Ascending coefficients of sum weights[j-1]*U_j(t)/(j+1)."""
    p = [Q()] * (len(weights)+1)
    for j, w in enumerate(weights, 1):
        for k in range(j//2+1):
            p[j-2*k] += w * (-1)**k * comb(j-k, k) * 2**(j-2*k) / (j+1)
    # Independent identity at n+1 rational arguments.
    n = len(weights)
    for i in range(n+1):
        t = -1 + Q(7*i, 4*n)
        a, b, y = Q(), Q(1), Q()
        for j, w in enumerate(weights, 1):
            a, b = b, 2*t*b-a
            y += w*b/(j+1)
        require(y == sum(x*t**k for k,x in enumerate(p)), "zonal expansion")
    return p


def bernstein(p):
    """Convert on [-1,3/4], including endpoints, clearing a common positive factor."""
    n = len(p)-1
    a = [Q(7,4)**k * sum(comb(j,k)*(-1)**(j-k)*p[j] for j in range(k,n+1))
         for k in range(n+1)]
    b = [sum(Q(comb(i,k),comb(n,k))*a[k] for k in range(i+1)) for i in range(n+1)]
    for k in range(n+1):
        inverse = sum(b[i]*comb(n,i)*comb(n-i,k-i)*(-1)**(k-i) for i in range(k+1))
        require(inverse == a[k], "inverse Bernstein conversion")
    denom = lcm(*(x.denominator for x in b))
    return [x.numerator*(denom//x.denominator) for x in b]


def halve(row):
    n = len(row)-1
    left, right = [], []
    # The new rows are scaled by the same positive factor 2^n.
    for k in range(n+1):
        left.append(row[0] << (n-k))
        right.append(row[-1] << (n-k))
        row = [x+y for x,y in zip(row,row[1:])]
    return left, right[::-1]


def sign(p):
    stack = [(bernstein(p), 0)]
    nodes = leaves = deepest = 0
    while stack:
        row, depth = stack.pop()
        nodes += 1
        deepest = max(deepest, depth)
        require(row[0] < 0 and row[-1] < 0, "failed off-diagonal cap")
        if max(row) < 0:
            leaves += 1
            continue
        require(depth < 36 and nodes < 50000, "inconclusive sign tree")
        for half in halve(row):
            stack.append((half, depth+1))
    require(nodes == 2*leaves-1, "incomplete sign tree")
    return nodes, leaves, deepest


def verify(obj, verbose=False):
    fields = {"format", "degree", "tau", "mu", "lower", "eta"}
    require(type(obj) is dict and set(obj) == fields and obj["format"] == FORMAT, "schema")
    g = obj["degree"]
    require(type(g) is int and 5 <= g <= 64, "degree")
    require(type(obj["mu"]) is list and len(obj["mu"]) == 5, "inner count")
    require(type(obj["lower"]) is list and len(obj["lower"]) == g, "outer count")
    require(all(type(row) is list and len(row)==3 for row in obj["lower"]), "block width")
    eta, tau = decode(obj["eta"]), decode(obj["tau"])
    mu = tuple(map(decode, obj["mu"]))
    lower = [tuple(map(decode, row)) for row in obj["lower"]]
    require(eta >= 0, "negative pair allowance")
    positive(tau, mu, lower)
    # Use only the elementary volume bound m <= 190.
    # Charge at most 28*eta in total, hence 4*eta/27 per ordered neighbour.
    off_cap = Q(4,27)*eta
    diag = []
    for x,y in ((0,0), (0,1), (1,1)):
        w = [aa+(x+y)*ab+x*y*bb for aa,ab,bb in lower]
        if x == y:
            diag.append(sum(w))
        p = power(w)
        p[0] -= off_cap
        nodes, leaves, depth = sign(p)
        if verbose:
            print("corner",x,y,"nodes",nodes,"leaves",leaves,"depth",depth)
    c = max(diag)+189*off_cap
    gain = 12*tau-c
    require(gain > 0, "nonpositive Gain")
    if verbose:
        print("degree",g,"positive blocks",g,"tau",tau,"eta",eta)
        print("mu",*(str(x) for x in mu))
        print("C",c,"effective Gain",gain,float(gain))
    return mu, gain


def read(path):
    path = Path(path)
    if path.suffix == ".npz":
        return from_npz(path)
    require(path.suffix == ".json", "expected .json or .npz")
    return json.loads(path.read_text(), object_pairs_hook=unique)


def exterior(path):
    """Return ((mu_1,...,mu_5), gain) as exact fractions, or raise ValueError."""
    return verify(read(path))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path)
    ap.add_argument("--export", type=Path)
    args = ap.parse_args()
    obj = read(args.source)
    result = verify(obj, True)
    if args.export is not None:
        require(args.export.suffix == ".json", "export extension")
        with args.export.open("x") as f:
            json.dump(obj, f, sort_keys=True, indent=2)
            f.write("\n")
        require(result == exterior(args.export), "export replay mismatch")
    print("PASS exterior Gram only")


if __name__ == "__main__":
    main()
