"""Exact pair and triple checks for the local 24-site angular certificate.

verify(payload, kernel, mu) checks from rationals alone. The kernel is a
dictionary of full ordinary power coefficients K2, K3. The exterior checker
supplies five positive Fractions mu. The returned (L, err2, err3) are
Fractions. The remaining quartet identity and all input links are separate.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, lcm
from pathlib import Path
import json
import re

from flint import fmpq as Q, fmpq_mpoly_ctx, fmpz_mat

FORMAT = 'd4-angular-lower-v1'
CAP = Q(503, 1000)
LOW = Q(-1)
MID = Q(1, 2)
C = fmpq_mpoly_ctx.get(('x', 'y', 'z'))
X, Y, Z = C.gens()
ONE = C.constant(1)
ZERO = C.constant(0)
TRIPLE = (X, Y, Z)
IRREPS = {'triv': 1, 'sign': 1, 'std': 2}
MULT = {8: (41, 16, 54), 7: (31, 11, 39), 6: (23, 7, 27), 5: (16, 4, 18)}
DEGREE = {'one': 8, 'e1': 7, 'e2': 6, 'e3': 5, 'det': 6}
SIZES = {f'F{g}': 9-g for g in range(9)}
SIZES.update({'U15': 1, 'U16': 1})
SIZES.update({f'S2_{i}_{j}': 9-j for i in range(2) for j in range(2)})
for _w, _d in DEGREE.items():
    SIZES.update({f'S3_{_w}_{_r}': _m for _r, _m in zip(IRREPS, MULT[_d], strict=True)})
H_EXP = tuple(e for e in combinations_with_replacement(range(15), 3) if sum(e) <= 14)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(rows):
    d = dict(rows)
    require(len(d) == len(rows), 'duplicate JSON field')
    return d


def read(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def rational(s, dyadic=True):
    require(type(s) is str and 0 < len(s) <= 1500 and
            re.fullmatch(r'-?[0-9]+(?:/[1-9][0-9]*)?',s), 'rational type or size')
    q = Fraction(s)
    require(str(q) == s, 'noncanonical rational')
    if dyadic:
        d = q.denominator
        require(d & (d-1) == 0 and d.bit_length() <= 1076 and abs(q) <= 2**128,
                'expected bounded dyadic')
    return Q(q.numerator, q.denominator)


def py(q):
    return Fraction(int(q.numerator), int(q.denominator))


def vector(v, n):
    require(type(v) is list and len(v) == n, 'wrong vector size')
    return [rational(s) for s in v]


def positive(v, n, name):
    """Positive scalar multiple of each rational Gram is an integer matrix."""
    q = vector(v, n*(n+1)//2)
    scale = max(x.denominator for x in q)  # dyadic denominators
    m = [[Q(0)]*n for _ in range(n)]
    a = fmpz_mat(n, n)
    t = 0
    for i in range(n):
        for j in range(i,n):
            x = q[t]
            t += 1
            m[i][j] = m[j][i] = x
            a[i,j] = a[j,i] = -x.numerator * (scale // x.denominator)
    # det(tI + scale*m) has positive coefficients iff the real symmetric m is PD.
    co = a.charpoly().coeffs()
    require(len(co) == n+1 and co[-1] == 1 and min(co) > 0,
            f'Gram is not positive definite: {name}')
    return m


def sparse(rows, width, degree, dyadic):
    require(type(rows) is list and len(rows) <= comb(degree+width, width), 'sparse row count')
    out = {}
    for row in rows:
        require(type(row) is list and len(row) == width+1, 'sparse row width')
        exp = tuple(row[:-1])
        require(all(type(k) is int and k >= 0 for k in exp) and sum(exp) <= degree,
                'nonintegral or invalid exponent')
        require(exp not in out, 'duplicate exponent')
        out[exp] = rational(row[-1], dyadic)
    return out


def sym(poly):
    """Average all six relabelings. This is exact even for a rounded basis."""
    a = {}
    for exp, c in poly.terms():
        key = tuple(sorted(exp))
        a[key] = a.get(key, Q(0)) + c
    return C.from_dict({e: c/len(orbit) for k, c in a.items()
                        for orbit in [set(permutations(k))] for e in orbit})


def kernels(kernel):
    require(type(kernel) is dict and set(kernel) == {'K2','K3'}, 'kernel fields')
    k2 = C.from_dict({(i,0,0): c for (i,), c in sparse(kernel['K2'], 1, 16, False).items()})
    k3 = C.from_dict(sparse(kernel['K3'], 3, 16, False))
    require(k3 == sym(k3), 'K3 is not invariant')
    return k2, k3


def check_face(payload, face):
    """Check the same 147 orbit means are used by quartet/residual.py."""
    require(type(face) is dict and set(face)=={'degree','scale','h'}, 'face fields')
    require(type(face['degree']) is int and face['degree']==14 and
            type(face['scale']) is int and face['scale']==192, 'face degree or precision')
    h = vector(payload['h'], len(H_EXP))
    rows = face['h']
    require(type(rows) is list and len(rows)==len(h) and
            all(type(x) is int and x.bit_length()<=300 for x in rows), 'face coefficients')
    require(all(q == Q(x,1<<192) for q,x in zip(h,rows,strict=True)), 'face transfer mismatch')


def unit(x):
    return 2*(x-LOW)/(CAP-LOW) - 1


def polys(x, kind, n):
    """Chebyshev T, dimension-four U (unnormalized) or Legendre P."""
    require(kind in ('T','U','P') and n >= 1, 'polynomial type')
    p = [ONE, 2*x if kind == 'U' else x]
    for j in range(2,n+1):
        if kind == 'P':
            p.append(((2*j-1)*x*p[-1] - (j-1)*p[-2])/j)
        else:
            p.append(2*x*p[-1] - p[-2])
    return p


def bilinear(A, left, right):
    require(len(A) == len(left) == len(right), 'bilinear dimensions')
    return sum((u*sum((b*c for b,c in zip(right,row,strict=True)), ZERO)
                for u,row in zip(left,A,strict=True)), ZERO)


def scalar(coef, basis):
    return sum((p*a for p,a in zip(basis,coef,strict=True)), ZERO)


def pair(gram, r, L, mu, i):
    """Return the error polynomial in one normalized interval coordinate X."""
    a,b = [(LOW,MID), (MID,CAP)][i]
    t = (a+b+(b-a)*X)/2
    p = scalar(r, polys(unit(t), 'T', 16))
    h = polys(t, 'U', 5)
    metric = sum((2*w*(h[j]/(j+1)+Q(1,23)) for j,w in enumerate(mu,1)), ZERO)
    v = polys(X, 'T', 8)
    slack = bilinear(gram[f'S2_{i}_0'], v, v)
    slack += (1-X*X)*bilinear(gram[f'S2_{i}_1'], v[:-1], v[:-1])
    return p + (t-MID if i else ZERO) - metric - L/276 - slack


def angular(gram):
    """One ordered choice of pivot. Take three times its permutation average."""
    p = [polys(unit(t), 'P', 8) for t in (X,Y)]
    r, s = 1-X*X, 1-Y*Y
    H = [ONE, Z-X*Y]
    for j in range(2,9):
        H.append(((2*j-1)*H[1]*H[-1]-(j-1)*r*s*H[-2])/j)
    a = ZERO
    for j in range(9):
        f = gram[f'F{j}']
        v, w = p[0][:9-j], p[1][:9-j]
        a += 22*H[j]*bilinear(f,v,w) + r**j*bilinear(f,v,v)
    u = polys(X, 'U', 16)
    for j in (15,16):
        a += (u[j]/(j+1) + Q(1,23))*gram[f'U{j}'][0][0]
    return 3*sym(a)


def transfer(h, tables):
    """One copy per sorted exponent. Symmetrization gives the orbit mean."""
    a,b,c = tables
    return sym(sum((a[i]*b[j]*c[k]*w for (i,j,k),w in zip(H_EXP,h,strict=True)), ZERO))


def slack3(gram, basis, tables):
    """Positive polynomial on the Gram domain, averaged over all labelings."""
    require(type(basis) is dict and set(basis)==set(IRREPS), 'basis inventory')
    s,t,u = [(x+1)*(CAP-x) for x in TRIPLE]
    weights = {'one': ONE, 'e1': s+t+u, 'e2': s*t+t*u+u*s, 'e3': s*t*u,
               'det': 1 + 2*X*Y*Z - X*X-Y*Y-Z*Z}
    mon = {}
    out = ZERO
    for index,(rep,d) in enumerate(IRREPS.items()):
        rows = basis[rep]
        require(type(rows) is list and len(rows)==d, 'basis component count')
        for component in rows:
            require(type(component) is list and len(component)==MULT[8][index], 'basis width')
            v = []
            for j, terms in enumerate(component):
                degree = min(k for k in MULT if j < MULT[k][index])
                p = ZERO
                for exp, value in sparse(terms,3,degree,True).items():
                    if exp not in mon:
                        i1,i2,i3 = exp
                        mon[exp] = tables[0][i1]*tables[1][i2]*tables[2][i3]
                    p += mon[exp]*value
                v.append(p)
            for w, degree in DEGREE.items():
                vs = v[:MULT[degree][index]]
                out += weights[w]*bilinear(gram[f'S3_{w}_{rep}'], vs, vs)
    return sym(out)


def triple(gram, basis, h, r, k2, k3):
    tables = [polys(unit(t), 'T', 16) for t in TRIPLE]
    edge = k2 + scalar(r, tables[0])
    a = 22*k3 + 3*sym(edge) + angular(gram) + 462*transfer(h,tables)
    return a + slack3(gram, basis, tables)


def cheb_coefficients(poly):
    """Convert x^n to 2^-n sum_j binom(n,j) T_|n-2j|(x) in each variable."""
    require(poly.total_degree() <= 16, 'degree overflow')
    rows = poly.to_dict()
    for axis in range(3):
        nxt = {}
        for exp,c in rows.items():
            n = exp[axis]
            for j in range(n//2+1):
                k = n-2*j
                dest = exp[:axis]+(k,)+exp[axis+1:]
                value = c*Q((2 if k else 1)*comb(n,j), 1<<n)
                nxt[dest] = nxt.get(dest,Q(0))+value
        rows = nxt
    return {k:c for k,c in rows.items() if c}


def norm(poly):
    return sum(map(abs,cheb_coefficients(poly).values()),Q(0))


def tensor_axis(matrix, coeff):
    """Transform the first axis. Rotate (i,j,k) to (j,k,i)."""
    return fmpz_mat(17, 17*17, (matrix*coeff).transpose().entries())


def root_box(poly):
    """Integer tensor of degree-(16,16,16) Bernstein coefficients on [-1,cap]^3."""
    require(poly.total_degree() <= 16 and sym(poly) == poly, 'expected symmetric degree <=16')
    q = poly.compose(*(LOW+(CAP-LOW)*x for x in TRIPLE))
    denom = lcm(*(int(v.denominator) for v in q.to_dict().values()))
    coeff = fmpz_mat(17,17*17)
    for (i,j,k),value in q.terms():
        coeff[i,17*j+k] = value.numerator*(denom//value.denominator)
    # t^j has Bernstein coefficients binom(i,j)/binom(16,j).
    mult = lcm(*(comb(16,j) for j in range(17)))
    transform = fmpz_mat([[comb(i,j)*(mult//comb(16,j)) for j in range(17)] for i in range(17)])
    for _ in TRIPLE:
        coeff = tensor_axis(transform,coeff)
        denom *= mult
    return coeff,denom


def impossible(cell,depth):
    """Bound det by replacing each -x^2 with its tangent at the interval midpoint."""
    # Endpoints in units of 1/d. Use 4*d^3 as the common positive denominator.
    d = 1000 << depth
    intervals = [(-d+1503*i, -d+1503*(i+1)) for i in cell]
    a,b,c = [l+r for l,r in intervals]
    offset = 4*d**3 + d*(a*a+b*b+c*c)
    return all(offset + 8*x*y*z - 4*d*(a*x+b*y+c*z) < 0
               for x,y,z in product(*intervals))


def gram_bound(poly, target=Q(1,10**7), verbose=False):
    """Return an absolute upper bound restricted to feasible triples."""
    root,den = root_box(poly)
    # Half-interval de Casteljau matrices, scaled by 2^16.
    left = [[comb(i,j) << (16-i) for j in range(17)] for i in range(17)]
    split = [fmpz_mat(left), fmpz_mat([r[::-1] for r in left[::-1]])]
    stats = dict(nodes=0, excluded=0, signed=0, divided=0, depth=0)
    bound = Q(0)

    def visit(cell, depth, parent, choices):
        nonlocal bound
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'],depth)
        require(stats['nodes'] <= 4000 and depth <= 10, 'triple budget exhausted')
        if impossible(cell, depth):
            stats['excluded'] += 1
            return
        coeff = parent
        for bit in choices:
            coeff = tensor_axis(split[bit], coeff)
        largest = max(abs(min(coeff)), abs(max(coeff)))
        local = Q(largest,den << (48*depth))
        if local <= target:
            stats['signed'] += 1
            bound = max(bound,local)
            return
        stats['divided'] += 1
        for bits in product((0,1),repeat=3):
            child = tuple(2*i+b for i,b in zip(cell,bits,strict=True))
            # Ordered cosines have a nondecreasing choice of child indices,
            # including all subdivision boundaries. Symmetry covers all orders.
            if child[0] <= child[1] <= child[2]:
                visit(child,depth+1,coeff,bits)

    visit((0,0,0),0,root,())
    require(stats['nodes']==stats['excluded']+stats['signed']+stats['divided']
            and stats['signed']>0,'triple tree coverage')
    if verbose:
        print('Triple Bernstein tree', stats)
    return bound


def unpack(payload):
    fields = {'format','gram','basis','u','gain','h','r'}
    require(type(payload) is dict and set(payload)==fields and payload['format']==FORMAT,
            'payload fields')
    require(type(payload['gram']) is dict and set(payload['gram'])==set(SIZES), 'Gram inventory')
    L = rational(payload['u']) - rational(payload['gain'])*Q(227,200000)
    h = vector(payload['h'], len(H_EXP))
    r = vector(payload['r'], 17)
    gram = {k:positive(payload['gram'][k],n,k) for k,n in SIZES.items()}
    return L, h, r, gram


def residuals(payload, kernel, mu):
    """Return L, pair residues on normalized intervals, triple on original cosines."""
    require(type(mu) in (list,tuple) and len(mu)==5 and
            all(type(x) is Fraction and x>0 for x in mu), 'expected five positive rational weights')
    mu = [Q(w.numerator,w.denominator) for w in mu]
    k2,k3 = kernels(kernel)
    L, h, r, gram = unpack(payload)
    pair_res = [pair(gram,r,L,mu,i) for i in range(2)]
    tri = triple(gram,payload['basis'],h,r,k2,k3)
    require(tri.total_degree()<=16 and sym(tri)==tri, 'triple degree or symmetry')
    return L,pair_res,tri


def verify(payload, kernel, mu, *, face=None, verbose=False):
    """Return exact (L, err2, err3). The caller must charge 276*err2+92*err3."""
    if face is not None:
        check_face(payload,face)
    L, edges, tri = residuals(payload, kernel, mu)
    error2 = max(norm(p) for p in edges)
    error3 = gram_bound(tri, verbose=verbose)
    return py(L), py(error2), py(error3)


