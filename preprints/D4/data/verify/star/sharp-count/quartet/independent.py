"""Check the exact zonal expansion independently on concrete frames.
Use Gaussian integer features on raw vertex sums and differences.
All 490 P polynomials are compared on each frame test before contraction.
"""
import sys,tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import generate,k,INPUTS,R,need,tell
from flint import fmpz_mpoly_ctx as Context, fmpq
from itertools import combinations, product
from functools import lru_cache
from math import comb,prod
C=Context.get(('b','z'))
b,z=C.gens()
def times(U,V):
    x,y=U;r,s=V
    return x*r-y*s,x*s+y*r
def power(U):
    yield C.constant(1),C.constant(0)
    q=U
    for _ in range(14):
        yield q
        q=times(q,U)
def n(v):
    a,d,e,f=v
    return ((a*b+e,-d*b-f),(a-e*b,d-f*b))
def generator(frame):
    (x,y),(u,v)=map(n,frame)
    g=tuple(a-h for a,h in zip(times(x,v),times(y,u),strict=True))
    p=tuple(a+z*h for a,h in zip(x,y,strict=True))
    q=tuple(a+z*h for a,h in zip(u,v,strict=True))
    G,P,Q=map(lambda u:list(power(u)),(g,p,q))
    @lru_cache(None)
    def feature(l,m,i):
        a,d=times(G[m],times(P[l-m-i],Q[i]))
        return (a.to_dict(),d.to_dict())
    return feature
def frame(p,q,rev):
    sign=[1,1,1,-1 if rev else 1]
    return tuple(tuple((x+s*y)*r for x,y,r in zip(p,q,sign,strict=True)) for s in (1,-1))
def dot(x,y):return sum(u*v for u,v in zip(x,y,strict=True))
def entry(l,m,i,j,basis):
    L,s=l+m,l-m
    value=fmpq(0)
    for f,g in basis:
        for x,y in zip(f(l,m,i),g(l,m,j),strict=True):
            for (p,r),v in x.items():
                if (p,r) in y:
                    value+=fmpq(v*y[p,r]*(1<<s),2*(s+1)*(L+1)*comb(L,int(p))*comb(s,int(r)))
    return value
def image(A,B,l,m,i,j,terms):
    v=(dot(A[0],B[0]),dot(A[1],B[0]),dot(A[0],B[1]),dot(A[1],B[1]))
    norm=[dot(x,x) for x in A+B]
    t=fmpq(0)
    for (a,b,c,d),(_,r) in terms.items():
        e=l-i-a-c,m+i-b-d,l-j-a-b,m+j-c-d
        t+=r*prod(x**k for x,k in zip(v,(a,b,c,d),strict=True))*prod(x**(k//2) for x,k in zip(norm,e,strict=True))
    return t
def scaled(poly,den,s):
    return k.C.from_dict({a:y*s**(16-int(sum(a))) for a,y in poly.to_dict().items()}),den*s**16
def run(d):
    k.PS=generate(d)
    raw=k.read(INPUTS['z'])
    T,den=k.angular(raw)
    _,src,_=k.ps()
    H=k.check_grams(raw['grams'])
    # Points are scaled by 5, so each cosine is an integer divided by 25.
    points=[(5,0,0,0),(0,3,4,0),(1,2,-2,4),(2,-1,4,-2),(-5,0,0,0)]
    need(all(dot(x,x)==25 for x in points),'norm')
    tuples=(((0,1),(2,3)),((0,4),(1,2)),((1,3),(1,2)),((1,2),(1,2)))
    T0,D0=scaled(T,den,25)
    @lru_cache(None)
    def pair(A,B):
        s=dot(*[points[i] for i in A]);t=dot(*[points[i] for i in B])
        cross=[dot(points[i],points[j]) for i,j in product(A,B)]
        return fmpq(T0(s,t,*cross),D0)
    for A,B in tuples:
        fs=[[frame(points[i],points[j],rev) for i,j in (A,B)] for rev in (False,True)]
        basis=[tuple(map(generator,c)) for c in fs]
        rawA,rawB=fs[0]
        ta=fmpq(dot(*[points[i] for i in A]),25)
        tb=fmpq(dot(*[points[i] for i in B]),25)
        value=fmpq(0);count=0
        for name,(l,m,keys,L) in k.layout().items():
            a={}
            for i,j in product(keys,repeat=2):
                q=entry(l,m,i,j,basis)
                if i>=j:
                    q2=image(rawA,rawB,l,m,i,j,src[name,i,j])
                    count+=1
                    need(q==q2,'spinor mismatch '+str((A,B,l,m,i,j)))
                a[i,j]=q
            value+=sum(H[name][r][s]*a[i,j]*ta**g*tb**h for r,(g,i) in enumerate(L) for s,(h,j) in enumerate(L))/(25**(l+m))
        need(count==490 and value/(1<<k.ZH)==pair(A,B),'contracted pair')
        tell('exact raw columns',A,B,count,'P polynomials and 60-block contraction')
    total=0
    for i,P in enumerate(k.expand(T),2):
        K,D=scaled(P,den,25)
        for group in combinations(range(5),i):
            pairs=list(combinations(group,2))
            left=sum(pair(a,b) for a,b in product(pairs,repeat=2) if set(a+b)==set(group))
            right=fmpq(K(*(dot(points[x],points[y]) for x,y in pairs),*([0]*(6-len(pairs)))),D)
            need(left==right,'coverage')
            total+=1
    need(total==25,'set count')
    tell('PASS EXACT RAW FEATURES AND 25 ORDERED UNION TESTS')
if __name__=='__main__':
    import argparse
    argparse.ArgumentParser(description=__doc__).parse_args()
    with tempfile.TemporaryDirectory(prefix='raw-z-') as d:run(Path(d))
