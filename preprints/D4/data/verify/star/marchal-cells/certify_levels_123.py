"""Standalone 224-bit Arb proof of pointwise Marchal cell positivity (Levels 1, 2, and 3)
for smooth covering-radius Marchal cells in R^4:
    lambda_p(h) = ((sqrt(2) - h) / (sqrt(2) - 1))_+^p,   b = 1/6,   a = 6 / pi^2,   p in {2, 3}.

Certifies:
  - Level 1 (1-cell K({v}) = B_{sqrt(2)}(v)): gamma = 2*pi^2 - 12 > 0.
  - Level 2 (2-cell K(e), all h in [1, sqrt(2))): gamma(K(e)) > 0.
  - Level 3 (3-cell K(F), all legal triangles F with r(F) < sqrt(2)):
    via the exact edge-additive decomposition gamma(K(F)) = sum_{k=1}^3 q_p(r, h_k),
    certifies q_p(r, h) > 0 for ALL 1 <= h < r < sqrt(2)!
"""
import time
from flint import arb, fmpq, ctx


def need(cond, msg):
    """Fail closed, also under python -O (review R1, 2026-12-03: the checks were assert statements)."""
    if not cond:
        raise SystemExit('FAILED: ' + msg)


def certify_level_1():
    pi = arb.pi()
    val = 2 * pi * pi - 12
    need(val > 0, f"Level 1: {val}")
    print(f"[LEVEL 1 PASS] 1-cell gamma = {val.lower().str(12)} > 0", flush=True)


def certify_level_2(p=2):
    pi = arb.pi()
    s2 = arb(2).sqrt()
    t_cut = fmpq(1, 2)
    lhs_coeff = (1 - t_cut * t_cut / 2) * ((1 - t_cut * t_cut / 6) ** 3)
    need(lhs_coeff > fmpq(3, 4), 'Level 2: lhs_coeff')
    c_t3 = (8 * pi / 3) * lhs_coeff - 16 / pi
    need(c_t3 > 0, 'Level 2: c_t3')
    stack = [(arb(t_cut), pi / 4)]
    boxes = 0
    while stack:
        lo, hi = stack.pop()
        tb = lo.union(hi)
        vol = (8 * pi / 3) * tb.cos() * (tb.sin() ** 3)
        sol = (2 / pi) * (tb - tb.sin() * tb.cos())
        h = s2 * tb.cos()
        lam = ((s2 - h) / (s2 - 1)) ** p
        if vol - 12 * sol + lam / 3 > 0:
            boxes += 1
            continue
        mid = (lo + hi) / 2
        stack.append((lo, mid))
        stack.append((mid, hi))
    print(f"[LEVEL 2 PASS] (p={p}) t in (0, 1/2]: (vol-12*sol)/t^3 >= {c_t3.lower().str(10)} > 0; [1/2, pi/4]: {boxes} Arb boxes", flush=True)


def certify_level_3(p=2):
    """Certify q_p(r, h) > 0 for ALL 1 <= h < r < sqrt(2).
    Coordinates: h = sqrt(2)*cos(alpha), r = sqrt(2)*cos(beta), 0 < beta < alpha <= pi/4,
    u = sin(beta)/sin(alpha) in (0, 1), w = sqrt(1 - u^2) in (0, 1), u^2 = 1 - w^2.
    1. On alpha in (0, 1/4], all u in (0, 1):
       Since arcsin is convex on [0,1] with arcsin(0)=0 and w/cos(beta) <= 1,
       phi - w*alpha <= w*alpha*(1/cos(beta) - 1) = w*alpha*u^2*sin^2(alpha)/(cos(beta)*(1+cos(beta))),
       giving (vol - sol) / (u^2 * w * sin^2(alpha) * alpha) >= margin_small > 0 analytically (zero edge credit needed!).
    2. On (alpha, w) in [1/4, pi/4] x [0, 1]:
       Divide q_p by u^2 = 1 - w^2.
       - For w >= 0.99 (the code's switch; the bound holds for every w): use the exact derivative-integral bound
           (phi - w*alpha) / u^2 <= (alpha - sin(alpha)*cos(alpha)) / (1 + w),
         proved by d/dx[arccos(cos(a)/sqrt(1-x*sin^2(a))) - sqrt(1-x)*a] = (a - sin(a)cos(a)/(1-x*sin^2(a)))/(2*sqrt(1-x)) <= (a - sin(a)cos(a))/(2*sqrt(1-x)).
       - For w < 0.99: u^2 >= 1 - 0.99^2 = 0.0199 is bounded away from 0, so evaluate exact (arcsin(sa*w/cb) - w*a)/u^2 directly!
    """
    pi = arb.pi()
    s2 = arb(2).sqrt()
    a_cut = fmpq(1, 4)
    c_min = arb(a_cut).cos()
    sinc_min = arb(a_cut).sin() / a_cut
    margin_small = (2 * pi / 3) * sinc_min * c_min - (12 / pi) / (c_min * (1 + c_min))
    need(margin_small > 0, 'Level 3: margin_small')

    stack = [(arb(a_cut), pi / 4, arb(0), arb(1))]
    boxes = 0
    while stack:
        a0, a1, w0, w1 = stack.pop()
        ab = a0.union(a1)
        wb = w0.union(w1)
        u2 = 1 - wb * wb
        sa = ab.sin()
        ca = ab.cos()
        cb = (1 - u2 * sa * sa).sqrt()
        vol_div_u2 = (2 * pi / 3) * (sa ** 3) * ca * wb
        h = s2 * ca
        lam = ((s2 - h) / (s2 - 1)) ** p
        cred_div_u2 = lam / (6 * (1 + wb))
        if float(w0.mid()) >= 0.99:
            sol_div_u2 = (12 / pi) * (ab - sa * ca) / (1 + wb)
        else:
            phi = (sa * wb / cb).asin()
            sol_div_u2 = (12 / pi) * (phi - wb * ab) / u2
        if vol_div_u2 - sol_div_u2 + cred_div_u2 > 0:
            boxes += 1
            continue
        if float((a1 - a0).mid()) >= float((w1 - w0).mid()):
            am = (a0 + a1) / 2
            stack.append((a0, am, w0, w1))
            stack.append((am, a1, w0, w1))
        else:
            wm = (w0 + w1) / 2
            stack.append((a0, a1, w0, wm))
            stack.append((a0, a1, wm, w1))
    print(f"[LEVEL 3 PASS] (p={p}) alpha in (0, 1/4]: margin >= {margin_small.lower().str(10)} > 0; [1/4, pi/4] x [0, 1]: {boxes} Arb boxes!!", flush=True)


if __name__ == '__main__':
    ctx.prec = 224
    t0 = time.time()
    certify_level_1()
    for p in (2, 3):
        certify_level_2(p=p)
        certify_level_3(p=p)
    print(f"ALL LEVELS 1-3 CERTIFIED IN 224-BIT ARB in {time.time()-t0:.3f}s!!", flush=True)
