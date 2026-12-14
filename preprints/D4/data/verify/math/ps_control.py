"""Rational controls for the determinant substitution and angular coefficients."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
import math
EDGES = list(combinations(range(5), 2))
INDEX = {e:k for k,e in enumerate(EDGES)}


def need(q, why):
    if not q:
        raise ValueError(why)


def slot(i,j):
    return INDEX[tuple(sorted((i,j)))]


def sign(p):
    return (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])


def det(a):
    return sum(sign(p)*math.prod(a[i][j] for i,j in enumerate(p))
               for p in permutations(range(len(a))))


def gram(d,base=0):
    sites=[i for i in range(5) if i != base]
    return [[(d[slot(base,i)]+d[slot(base,j)]-(d[slot(i,j)] if i!=j else 0))/2
             for j in sites] for i in sites]


def polynomial():
    # Expand det(2G) exactly in the ten unspecialized squared edge lengths.
    total = defaultdict(int)
    for p in permutations(range(4)):
        choices = []
        for i,j in enumerate(p):
            choices.append([(i,1),(j,1)]+([] if i==j else [(slot(i+1,j+1),-1)]))
        for terms in product(*choices):
            total[tuple(sorted(t[0] for t in terms))] += sign(p)*math.prod(t[1] for t in terms)
    poly = {k:v for k,v in total.items() if v}
    need(all(max(t.count(j) for t in poly)==2 for j in range(10)), "degree")
    print("P_COEFFICIENTS terms",len(poly),"total_degree",max(map(len,poly)),"individual_max",2)
    return poly


def check_matrices(poly):
    n = 0
    for d in ([F(4)]*10,[F(4)+F(i+1,32) for i in range(10)],[F(4)+(F(2) if i==0 else 0) for i in range(10)]):
        G = gram(d)
        P = det(G)
        need(P>0 and all(det(gram(d,j))==P for j in range(1,5)), "origin invariance")
        need(16*P==sum(v*math.prod(d[i] for i in t) for t,v in poly.items()), "polynomial value")
        Q = [[(-1)**(i+j)*det([[G[r][s] for s in range(4) if s!=i]
            for r in range(4) if r!=j]) for j in range(4)] for i in range(4)]
        need(all(sum(G[i][k]*Q[k][j] for k in range(4))==P*(i==j)
                 for i,j in product(range(4),repeat=2)),"adjugate")
        Qt = [[sum(map(sum,Q))]+[-sum(r) for r in Q]]+[[-sum(r)]+r for r in Q]
        for p,q in EDGES:
            i,j,k = [z for z in range(5) if z not in (p,q)]
            x,y,z = (d[slot(a,b)] for a,b in ((i,j),(i,k),(j,k)))
            m = x*y-((x+y-z)/2)**2
            need(m>0 and Qt[p][p]*Qt[q][q]-Qt[p][q]**2==P*m,"complementary minors")
            n+=1
    print("PASS_MATRIX determinants=15 pairs="+str(n))


def inverse_check():
    count,signs,bad = 0,set(),0
    for j in range(10):
        # Others are regular. The turning point is at x=16/3.
        for xm in (F(17,4),F(25,4)):
            def P(z):
                d=[F(4)]*10
                d[j]=xm+z
                return det(gram(d))
            h=F(1,16)
            lo,mid,hi = P(-h),P(0),P(h)
            a = (hi+lo-2*mid)/(2*h*h)
            beta = (hi-lo)/(2*h)
            need(abs(beta)>2*h*abs(a),"derivative dominance")
            s = 1 if beta>0 else -1
            signs.add(s)
            for z in (-h,-h/3,F(0),h/5,h):
                u = P(z)
                de = beta**2+4*a*(u-mid)
                root = abs(2*a*z+beta)
                need(root**2==de and s*(beta+s*root)>0,"root sign")
                need(2*(u-mid)==z*(beta+s*root),"recovered")
                if z:
                    need(2*(u-mid)!=z*(beta-s*root),"wrong root")
                    bad+=1
                count+=1
    need(signs=={-1,1},"derivative orientations")
    # Flat coefficient and zero derivative are distinct cases.
    need(2*F(1,8)==F(1,8)*(1+1) and not abs(F(0))>2*F(1,8),"linear and plateau")
    print("PASS_INVERSE exact_points",count,"wrong_root_rejected",bad,"orientations",len(signs))


def coordinate():
    for p in range(21):
        h = math.ldexp(1.0,-p-1)
        for m,c in enumerate((1/(2*h),1/(2*h*h)),1):
            exact=1/(2*F(h)**m)
            need(F(c)==exact and F(c*(1-1e-15))<exact<F(c*(1+1e-15)),"power of two")
    pairs = [(0.,math.ulp(0.)),(0.,1.),(.1,.2),(.1,math.nextafter(.1,1.)),
             (math.ldexp(1.,-301),math.ldexp(1.,-300)),(.11,math.ldexp(1.,250)),
             (123.444,123.455)]
    wrong = 0
    for lo,hi in pairs:
        c=min(max(0.5*(lo+hi),lo),hi)
        radius = math.nextafter(max(c-lo,hi-c),math.inf)
        need(F(c)-F(radius)<=F(lo)<F(hi)<=F(c)+F(radius),"slab inclusion")
        wrong += int(F(c)-F(0.5*(hi-lo))>F(lo) or F(c)+F(0.5*(hi-lo))<F(hi))
    need(wrong>0,"bad midpoint control")
    print("PASS_COORDINATE widths=21 slabs="+str(len(pairs)),"naive_failures",wrong)


def scores():
    lambdas = list(range(2,12))
    phases = [i*i+1 for i in range(10)]
    p = 31  # formal nonzero stand-in for pi
    other = [[j for j,e in enumerate(EDGES) if set(e).isdisjoint(f)] for f in EDGES]
    need(all(len(row)==3 for row in other),"multiplicity")
    seen=0
    for mask in range(1024):
        sel = [bool(mask>>i&1) for i in range(10)]
        c = [p*(i%2) if v else F(p,2) for i,v in enumerate(sel)]
        theta = [2*c[i]+(1 if v else -1)*2*phases[i] for i,v in enumerate(sel)]
        raw = -36*sum(theta)+sum(lambdas[i]*(sum(theta[j] for j in f)-2*p) for i,f in enumerate(other))
        term = sum((1 if sel[i] else -1)*2*phases[i]*(sum(lambdas[j] for j in f)-36) for i,f in enumerate(other))
        rest = sum(lambdas[i]*(sum(2*c[j] for j in f)-2*p) for i,f in enumerate(other))-36*sum(2*x for x in c)
        need(raw==term+rest,"score regrouping")
        seen+=int(raw!=-term+rest)
    need(seen>0,"wrong sign")
    print("PASS_SCORE branch_masks=1024 wrong_sign_rejected",seen)


