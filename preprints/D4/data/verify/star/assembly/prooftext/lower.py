"""Exact coefficient check for the divided lower-level sign. Two-variable polynomials."""
from fractions import Fraction as Q
from math import comb


def need(c, gap):
    if not c:
        raise ValueError(gap)


def poly(p):
    if isinstance(p, Poly):
        return p
    need(type(p) in (int, Q), "expected rational coefficient")
    return Poly({(0, 0): Q(p)})


class Poly(dict):
    def __init__(self, terms):
        for pair, a in terms.items():
            need(len(pair) == 2 and all(type(i) is int and i >= 0 for i in pair), "power")
            need(type(a) in (int, Q), "coefficient")
            if a:
                self[pair] = a

    def __add__(self, right):
        m = dict(self)
        for k, t in poly(right).items():
            m[k] = m.get(k, 0) + t
        return Poly(m)

    __radd__ = __add__

    def __sub__(self, right):
        return self + (-1) * poly(right)

    def __rsub__(self, left):
        return poly(left) + (-1) * self

    def __mul__(self, right):
        m = {}
        for (i, j), a in self.items():
            for (k, l), b in poly(right).items():
                ix = (i+k, j+l)
                m[ix] = m.get(ix, 0) + a*b
        return Poly(m)

    __rmul__ = __mul__

    def __pow__(self, n):
        need(type(n) is int and 0 <= n <= 32, "integral power")
        p = poly(1)
        for _ in range(n):
            p *= self
        return p

    def scale(self, m, n):
        """Scale x=1/(1+u), b=1/(1+v) by the positive factors (1+u)^m (1+v)^n."""
        out = {}
        for (i, j), c in self.items():
            need(i <= m and j <= n, "degree")
            for e in range(m-i+1):
                for f in range(n-j+1):
                    out[e,f] = out.get((e,f), 0) + c*comb(m-i,e)*comb(n-j,f)
        return Poly(out)

    def value(self, u, v):
        return sum(a*u**i*v**j for (i,j),a in self.items())


def target(a=Q(157,50)):
    x, b = Poly({(1,0):1}), Poly({(0,1):1})
    t, y = x*x, x*x*b*b
    c = (1+Q(5,9)*t)*(1+Q(5,9)*y)
    d = c*(1+y)
    q = (Q(16,525)*d+Q(81,350)*(1+y))*(1+t)**2 + Q(1,14)*(1+t)*c
    return b*(1+b)*(a*a*d - 18*q) + a*x**3*d


def derivative():
    u,v = Poly({(1,0):1}), Poly({(0,1):1})
    k=Q(5,9)
    d=lambda t:(1+t*u)*(1+t*v)
    r=lambda t:3+t*(u+v)-t*t*u*v
    err = 3*Q(16,525)*d(k)**2*d(1)**2 + Q(81,350)*r(k)*d(1)**2
    err += Q(1,14)*r(1)*d(k)**2 - d(1)*d(k)**2
    need(len(err)==15 and min(err.values())>0, "derivative numerator")
    need(set(err)=={(i,j) for i in range(5) for j in range(5) if i+j>=4}, "support")
    print("Derivative",len(err),"positive terms, minimum",min(err.values()))


def check():
    derivative()
    p=target()
    u,v=Poly({(1,0):1}), Poly({(0,1):1})
    t=p.scale(10,6)
    residual=28*(v**2-Q(1,2))**2+8*(v-Q(9,16))**2+Q(15,32)
    need(residual==10-9*v-20*v**2+28*v**4,"sum of squares")
    h=t-residual
    need(len(h)==74 and min(h.values())>0,"residual sign")
    need(t==sum((a*(1+u)**(10-i)*(1+v)**(6-j) for (i,j),a in p.items()),poly(0)),
         "inverse transform")
    print("Residual",len(h),"positive terms, minimum",min(h.values()))
    for x in (Q(1,4),Q(1,2),Q(1)):
        for b in (Q(0),Q(1,4),Q(5,8),Q(1)):
            y,z=x*x,b*b*x*x
            q=Q(16,525)+Q(81,350)/((1+5*y/9)*(1+5*z/9))+Q(1,14)/((1+y)*(1+z))
            pi=Q(157,50)
            d=(1+5*y/9)*(1+5*z/9)*(1+z)
            need(d*(b*(1+b)*(pi**2-18*(1+y)**2*q)+pi*x**3)==p.value(x,b)>0,
                 "positive clearing, endpoint")
    need(target(Q(31,10)).value(Q(1),Q(5,8))<0,"insufficient pi bound")
    need(min(t.values())<0,"raw coefficient sign is insufficient")
    for bad in (Q(3,2),-1):
        try:
            u**bad
        except ValueError:
            continue
        raise ValueError("power input accepted")
    print("PASS exact cubic weight lower-level signs, 12 sample identities, 4 negative controls")


if __name__=="__main__":
    check()
