"""Coefficientwise checks of the angular formulas and the determinant variable."""
from itertools import permutations,combinations
from math import prod
from pathlib import Path
from flint import fmpq_mpoly_ctx as Ring, fmpq
import runpy,sys
def need(q,m):
    if not q:raise ValueError(m)
def det(a):
    n=len(a)
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*
               prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def rays():
    # Imposing U^2=-G means U = i sqrt(G) at the solid-angle substitution.
    x,y,z=Ring.get(('x','y','z')).gens()
    G=1-x*x-y*y-z*z+2*x*y*z
    N=1+x+y+z
    def mul(a,b):
        p,q=a;r,s=b
        return p*r-G*q*s,p*s+q*r
    a=mul(mul((x-y*z,1),(y-z*x,1)),(z-x*y,1))
    b=mul((-(1-x)*(1-y)*(1-z)*fmpq(1,2),0),mul((N,1),(N,1)))
    need(a==b and N*N+G==2*(1+x)*(1+y)*(1+z),'solid angle')
    need(a!=(b[0],-b[1]) and a!=(2*b[0],2*b[1]),'orientation and factor controls')
def minors():
    edges=list(combinations(range(5),2))
    d=Ring.get(tuple('d%d%d'%e for e in edges)).gens()
    def r(i,j):return 0 if i==j else d[edges.index(tuple(sorted((i,j))))]
    def gram(k):
        sites=[i for i in range(5) if i!=k]
        return [[(r(i,k)+r(j,k)-r(i,j))*fmpq(1,2) for j in sites] for i in sites]
    G=gram(0)
    P=det(G)
    need(len(P.to_dict())==130 and tuple(P.degrees())==(2,)*10,'degree or count')
    need(all(P==det(gram(k)) for k in range(1,5)),'origin')
    I=range(4)
    Q=[[(-1)**(i+j)*det([[G[k][l] for l in I if l!=i] for k in I if k!=j]) for j in I] for i in I]
    need(all(sum(G[i][k]*Q[k][j] for k in I)==P*int(i==j) for i in I for j in I),'adjugate')
    W=[[sum(map(sum,Q))]+[-sum(row) for row in Q]]+[[-sum(row)]+row for row in Q]
    need(all(sum(row)==0 for row in W),'gradients')
    for i,j in edges:
        a,b,c=[k for k in range(5) if k not in (i,j)]
        M=r(a,b)*r(a,c)-(r(a,b)+r(a,c)-r(b,c))**2*fmpq(1,4)
        got=W[i][i]*W[j][j]-W[i][j]**2
        need(got==P*M and got!=2*P*M,'complementary minor')
def coordinate():
    a,b,c,h,z=Ring.get(('a','b','c','h','z')).gens()
    f=lambda t:a*t*t+b*t+c
    u=f(z);sroot=2*a*z+b
    need(f(h)+f(-h)-2*c==2*a*h*h and f(h)-f(-h)==2*b*h,'three values')
    need(sroot**2==b*b-4*a*(c-u) and 2*(u-c)==z*(b+sroot) and
         2*(u-c)!=z*(b-sroot),'inverse identity')
if __name__=='__main__':
    need(len(sys.argv)==1,'arguments')
    rays();minors();coordinate()
    p=runpy.run_path(str(Path(__file__).resolve().parent/'ps_control.py'))
    p['check_matrices'](p['polynomial']())
    for key in ['inverse_check','coordinate','scores']:p[key]()
    print('PASS_SYMBOLIC solid_angle=2 origins=5 minors=10 inverse=2')
