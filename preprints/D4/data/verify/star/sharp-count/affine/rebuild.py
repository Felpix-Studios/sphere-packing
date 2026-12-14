"""Independent exact B3 check. No imports of the search or the Arb verifier."""
from pathlib import Path
import argparse, itertools as it, math, subprocess, json, re
from flint import fmpq as Q, fmpq_mpoly_ctx as Ctx, fmpq_mat as Mat
from functools import reduce
A=Path(__file__).resolve().parent
C=Ctx.get(('x','y','z'))
x,y,z=C.gens()
one=x**0
def need(ok,what):
    if not ok:raise ValueError(what)
def unique(pairs):
    d=dict(pairs);need(len(d)==len(pairs),'duplicate key');return d
def rational(s):
    need(type(s) is str and re.fullmatch(r'[0-9]+(?:/[1-9][0-9]*)?',s),'rational')
    a=Q(s);need(str(a)==s,'canonical');return a
def read(path):
    d=json.loads(path.read_text(),object_pairs_hook=unique)
    need(set(d)=={'kind','m','K','scale','specs','slope','up','factors'} and
         d['kind']=='inner-b3-step-v1' and d['up'] is False,'type')
    m,K,s=d['m'],d['K'],d['scale']
    need(all(type(v) is int for v in [m,K,s]) and 1<=m<=8 and 1<=K<=24 and s>0,'sizes')
    blocks={'origin':m+1,**{f'A{i}':m for i in range(1,K+1)}}
    spec=[]
    for i,(a,b) in enumerate(d['specs']):
        u=rational(a)
        need(type(b) is int and 2<=b<=20 and (spec[-1][0] if i else 2)<u<=Q(52,25),'spec')
        spec.append((u,b))
        blocks.update({f'F{i}_{j}':b-j+1 for j in range(b+1)})
    need(0<len(spec)<=32 and spec[-1][0]==Q(52,25),'last')
    need(set(blocks)==set(d['factors']),'inventory')
    M={}
    for k,w in blocks.items():
        a=d['factors'][k]
        need(len(a)==w and all(len(row)==w and all(type(t) is int for t in row) for row in a),'factor')
        L=Mat(a)/s
        M[k]=L*L.transpose()
        need(M[k]==M[k].transpose(),'symmetry')
    return m,K,M,spec,rational(d['slope'])
def leg(n,t):
    a=[one,t*one]
    for j in range(1,n):a.append(((2*j+1)*t*a[j]-j*a[j-1])/(j+1))
    return a[:n+1]
def product(a,M,b):
    need(len(a)==M.nrows() and len(b)==M.ncols(),'dimensions')
    return sum((a[i]*sum((M[i,j]*b[j] for j in range(len(b))),0*one) for i in range(len(a))),0*one)
def pivot(i,b,c,M,u,v,w):
    # Orthogonal projection about the pivot. u,v are incident cosines.
    # Homogenized Legendre recurrence covers repeated indices and antipodes.
    d=w-u*v; t=(1-u*u)*(1-v*v)
    H=[one,d*one]
    for g in range(1,b):H.append(((2*g+1)*d*H[g]-g*t*H[g-1])/(g+1))
    def vec(g,h):return leg(b-g,h if not g else 2*(h+1)/(2-2/(c*c))-1)
    return sum((H[g]*product(vec(g,u),M[f'F{i}_{g}'],vec(g,v)) for g in range(b+1)),0*one)
def bern(f,lo,hi,ds):
    # Independent homogeneous substitution. Use a matrix product on the flattened
    # coefficient array per variable. Common positive denominator for a tensor.
    dims=[int(d)+1 for d in ds]
    v=f.to_dict()
    for axis,(l,h,n) in enumerate(zip(lo,hi,dims,strict=True)):
        # Coefficients of (l+h t)^i (1+t)^(n-1-i).
        B=Mat([[sum(math.comb(i,k)*l**(i-k)*h**k*math.comb(n-1-i,j-k)
                    for k in range(min(i,j)+1)) for i in range(n)] for j in range(n)])
        cols=list(it.product(*[range(a) for a in dims[1:]]))
        D=B*Mat([[v.get((i,)+b,0) for b in cols] for i in range(n)])
        v={b+(i,):D[i,j] for i in range(n) for j,b in enumerate(cols)}
        dims=dims[1:]+dims[:1]
    den=math.lcm(*(int(t.q) for t in v.values()))
    return ' '.join(str(int(q.p)*(den//int(q.q))) for q in
                    (v[k] for k in it.product(*[range(a) for a in dims])))
def sign(name,P,G,lo,hi):
    lo=list(map(Q,lo));hi=list(map(Q,hi))
    need(len(lo)==len(hi)==3 and all(l<h for l,h in zip(lo,hi)),'box')
    ds=[max(int(a),int(b),0) for a,b in zip(P.degrees(),G.degrees(),strict=True)]
    shape=' '.join(str(n+1) for n in ds)
    text='\n'.join([shape,bern(P,lo,hi,ds),bern(G,lo,hi,ds)])+'\n'
    r=subprocess.run([A/'sign'],text=True,input=text,capture_output=True)
    need(r.returncode==0 and not r.stderr and r.stdout.startswith('PASS '),name+' '+r.stderr)
    nodes,d,t,s,depth=map(int,r.stdout.split()[1:])
    need(nodes==2*(d+t+s)-1 and min(d,t,s,depth)>=0 and d+s and depth<90,'receipt')
    print(name,shape,':',nodes,d,t,s,depth,flush=True)
def verify(path):
    m,K,M,spec,a=read(path)
    O=M['origin']; N=O[0,0]/2
    need(a<=Q(1011,500) and N<=Q(6161,250),'objective')
    print('factors',len(M),'N',N,'a',a,flush=True)
    phi=lambda u:leg(m-1,25*u-51)
    front=[one]+[0*one]*m
    mid=lambda u:[0*one]+phi(u)
    def base(u,v,t):
        p=product(mid(u),O,mid(v))
        U=[one,2*t*one]
        for j in range(2,K+1):U.append(2*t*U[-1]-U[-2])
        return p+sum(U[g]*product(phi(u),M[f'A{g}'],phi(v))/(g+1) for g in range(1,K+1))
    D=one-a*(x-2)+product(front,O,mid(x))+base(x,x,1)/2
    P=base(x,y,z)
    edges=[Q(2)]+[r for r,_ in spec]
    n=len(spec)
    wt=lambda i,v:one if i==n-1 else (edges[i+1]-v)/(edges[i+1]-2)
    gd=x*x+y*y-2*x*y*z-4
    gt=one+2*x*y*z-x*x-y*y-z*z
    diag=[];twice=[]
    for i,(c,b) in enumerate(spec):
        k=lambda u,v,w:pivot(i,b,c,M,u,v,w)
        diag.append(k(one,one,one)/2)
        # Fix labelling i,i,j and enumerate the three distinct pivot orders.
        twice.append((k(one,z,z)+k(z,one,z)+k(z,z,one))/2)
        T=sum(k(u,v,w) for u,v,w in it.permutations([x,y,z]))/2
        need(T==T.compose(y,x,z)==T.compose(x,z,y),'permutations')
        sign('T'+str(i),T,gt,[-1]*3,[1-2/(c*c)]*3)
    for i in range(n):
        f=D+sum(diag[k]*wt(k,x)**3 for k in range(i,n))
        sign('D'+str(i),f,one,[edges[i],0,0],[edges[i+1],1,1])
        for j in range(i,n):
            h,l=edges[i+1],edges[j+1]
            f=P+sum(twice[k]*(wt(k,x)**2*wt(k,y)+wt(k,x)*wt(k,y)**2) for k in range(j,n))
            need(f==f.compose(y,x,z),'pair permutation')
            sign(f'P{i}/{j}',f,gd,[edges[i],edges[j],-1],[h,l,(h*h+l*l-4)/(2*h*l)])
    print('VERIFIED independent_integer n26 D',n,'P',n*(n+1)//2,'T',n)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    verify(p.parse_args().input)
