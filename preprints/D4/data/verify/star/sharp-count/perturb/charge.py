"""Exact polynomial for the angular matching charge. The cap is inclusive."""
from pathlib import Path
from functools import lru_cache
from flint import fmpq as Q, fmpq_mpoly_ctx as Ctx, fmpz_mat
from itertools import permutations
import json
A=Path(__file__).resolve().parent
BASE=A.parents[2]/'d4-optimality-proof/marchal-cells/b24paths/path3a2'
C=Ctx.get(('x','y','z'))
X=C.gens();x,y,z=X;ONE=x**0;ZERO=x*0
def need(ok,msg):
    if not ok:raise ValueError(msg)
def unique(p):
    need(len(p)==len(dict(p)),'keys')
    return dict(p)
def rounded(t):
    a=Q(t)
    b=a*2**125
    v=Q(b.p//b.q,2**125)
    need(0<=a-v<Q(1,2**125),'rounding')
    return v
@lru_cache(None)
def published(n):
    need(n in [2,3],'arity')
    nv=1 if n==2 else 3
    m=15 if n==2 else 962
    f=BASE/f'p{n}_published.poly'
    w=[s.strip() for s in f.read_text().splitlines() if not s.startswith('#')]
    need(len(w)==4+m and w[:3]==[f'p{n} 1',f'nvars {nv}',f'nterms {m}'] and w[-1]=='end','export')
    out={}
    for s in w[3:-1]:
        a,*powers=s.split()
        u=tuple(map(int,powers))
        need(len(u)==nv and u not in out and min(u)>=0 and sum(u)<=16,'published terms')
        out[u]=rounded(a)
    if n==2:return sum((r*sum(t**k for t in X) for (k,),r in out.items()),ZERO)
    p=C.from_dict(out)
    for perm in permutations(X):need(p==p.compose(*perm),'triple symmetry')
    return p
def leg(t,n):
    u=[ONE,t]
    for j in range(2,n+1):u.append(((2*j-1)*t*u[-1]-(j-1)*u[-2])/j)
    return u
def hom(a,b,t,n):
    v=t-a*b;w=(1-a*a)*(1-b*b)
    u=[ONE,v]
    for g in range(2,n+1):u.append(((2*g-1)*v*u[-1]-(g-1)*w*u[-2])/g)
    return u
def inner(B,M,L):
    return sum((p*sum((M[i][j]*r for j,r in enumerate(L)),ZERO) for i,p in enumerate(B)),ZERO)
def form(M,n,deg):
    need(type(M) is list and len(M)==n and all(type(row) is list and len(row)==n and all(type(i) is int for i in row) for row in M),'factor dimensions')
    L=fmpz_mat(M)
    return [[Q(x,deg*deg) for x in row] for row in (L*L.transpose()).tolist()]
def positive(s):
    need(type(s) is str and str(Q(s))==s and Q(s)>0,'positive rational')
    return Q(s)
def expand(o):
    need(set(o)=={'d','k','scale','fac','w','cap','kind'} and o['kind']=='opposite-v1','schema')
    d,k,scale=o['d'],o['k'],o['scale']
    need(all(type(i) is int for i in [d,k,scale]) and 1<=d<=16 and 1<=k<=32 and 0<scale<=10**20,'parameters')
    w,cap=positive(o['w']),positive(o['cap'])
    need(w>=8 and Q(1,2)<cap<=Q(20001,40000),'weights')
    blocks={f'F{i}':d+1-i for i in range(d+1)}
    blocks.update({f'U{g}':1 for g in range(1,k+1) if g%2 or g in [2,4,10]})
    blocks.update(alpha=1,q=1)
    need(set(o['fac'])==set(blocks),'inventory')
    M={name:form(o['fac'][name],n,scale) for name,n in blocks.items()}
    a=M['alpha'][0][0];q=M['q'][0][0]
    need(a>0 and q>0,'nonzero')
    F=a*(22*published(3)+published(2))+3*q/23
    err=a*Q(22*962+3*15,2**125)
    L=leg(2*(x+1)/(1+cap)-1,d);J=[v.compose(y,x,z) for v in L]
    H=hom(x,y,z,d)
    D=ZERO;T=ZERO
    for g in range(d+1):
        B=M[f'F{g}'];l=L[:len(B)]
        D+=(1-x*x)**g*inner(l,B,l)
        T+=H[g]*inner(l,B,J[:len(B)])
    l=ZERO;r=ONE
    for g in range(1,k+1):
        l,r=r,2*x*r-l
        if f'U{g}' in M:D+=M[f'U{g}'][0][0]*(r/(g+1)+Q(1,23))
    for a1,a2,a3 in [(x,y,z),(y,z,x),(z,x,y)]:
        F+=D.compose(a1,a2,a3)+22*T.compose(a1,a2,a3)
    need(F==F.compose(y,x,z) and F==F.compose(z,y,x),'symmetry')
    return F,err,a,q,w,cap
