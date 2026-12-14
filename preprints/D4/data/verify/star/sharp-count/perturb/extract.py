"""Reconstruct the six angular quartet SOS multipliers with a uniform error certificate."""
from flint import arb,arb_mat,fmpq as Q,fmpq_mpoly_ctx as Ctx,ctx
from pathlib import Path
import sys,time,re,itertools as it,math,argparse
A=Path(__file__).resolve().parent
DATA=A.parents[2]/'d4-optimality-proof/marchal-cells/cpp/b24/archive_extracted/LasserreSphericalCodes/proofs/4_24'
ctx.prec=224
C=Ctx.get(tuple('abcdef'));X=C.gens();U=X[0]**0;ZERO=0*U
D=2**120
def need(b,m):
    if not b:raise ValueError(m)
def read(path):
    text=path.read_text()
    need(text.endswith('\n'),'end')
    return text.splitlines()
def rat(t):
    need(re.fullmatch(r'-?\d+(?://\d+)?',t),'rational')
    return Q(t.replace('//','/'))
def readmat(path):
    lines=read(path)
    r,c=map(int,lines[0].split())
    need(0<r<=500 and 0<c<=500 and len(lines)==1+r,'matrix')
    a=[]
    for l in lines[1:]:
        x=[arb(rat(t)) for t in l.split()]
        need(len(x)==c,'row width')
        a.append(x)
    return arb_mat(a)
def polys(path):
    lines=iter(read(path))
    m,w=map(int,next(lines).split())
    need(0<m<=10 and 0<w<=500,'poly dimensions')
    items=[];cur={}
    for s in lines:
        row=s.split()
        if not row:items.append(C.from_dict(cur));cur={};continue
        need(len(row)==7,'term')
        v=tuple(map(int,row[1:]))
        need(min(v)>=0 and sum(v)<=16 and v not in cur,'exponents')
        cur[v]=rat(row[0])
    if cur:items.append(C.from_dict(cur))
    need(len(items)==m*(1+w),'poly count')
    return items[:m],[items[m+i*w:m+(i+1)*w] for i in range(m)]
def mono_weight(j):
    s=[(1+x)*(Q(1,2)-x) for x in X]
    return sum((math.prod(t) for t in it.combinations(s,j)),ZERO)
def build(j):
    wt=mono_weight(j)
    a=ZERO;E=Q(0);tot=0
    for r in range(1,6):
        name=f'sos4_{j+2}_{r}.txt'
        dense=DATA/('dense_'+name)
        if j>3 and r==1:
            need(not dense.exists(),'absent block')
            continue
        T=readmat(DATA/('transform_'+name))
        V=readmat(dense)
        need(V.nrows()==V.ncols()==T.ncols(),'matrix dimensions')
        mat=(T*V)*T.transpose()
        n=mat.nrows()
        pf,vecs=polys(DATA/('poly_4_'+name))
        need(len(vecs[0])==n,'basis')
        print('block',j,r,'n',n,'vecs',len(pf),flush=True)
        # Round the upper triangle. All quadratic form coefficients are enclosed,
        # checking the opposite entry too so symmetry is not needed for rounding.
        R=[]
        for i in range(n):
            row=[]
            for k in range(i,n):
                y=mat[i,k]*D
                v=(y.mid()+Q(1,2)).floor().unique_fmpz()
                need(v is not None and abs(y-v)<1 and abs(mat[k,i]*D-v)<1,'enclosure')
                row.append(v if i==k else 2*v)
            R.append(row)
        for b,p in zip(pf,vecs,strict=True):
            t=b.leading_coefficient()/wt.leading_coefficient()
            need(t>0 and t*wt==b and max(u.total_degree() for u in p)<=8-j,'weight or basis degree')
            E+=t*sum(sum(abs(v) for v in u.coeffs()) for u in p)**2/D
            for i,u in enumerate(p):
                if u==0:continue
                a+=t*u*sum((v*p[k] for k,v in enumerate(R[i],start=i) if v),ZERO)
        tot+=1
    need(tot==(5 if j<=3 else 4) and 0<=E<Q(1,10**19) and a.total_degree()<=16-2*j,'multiplier range')
    return a/D,E
def write(path,j,a,E):
    terms=a.to_dict()
    with path.open('x') as f:
        print(j,len(terms),E,file=f)
        for e,v in sorted(terms.items()):print(v,*e,file=f)
    print('ENCLOSED',j,len(terms),'degree',a.total_degree(),'E',E,'one-norm',float(sum(abs(y) for y in terms.values())),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    p.add_argument('--which',nargs='+',type=int,choices=range(1,7),default=list(range(6,0,-1)))
    o=p.parse_args()
    for j in o.which:write(o.out/f'a{j}.txt',j,*build(j))
    print('EXTRACTION_COMPLETE')
