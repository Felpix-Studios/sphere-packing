"""Exact rational boxes for the excess of the published four-point polynomial."""
from boxes import Q,C,X,U,ZERO,Path,read,cases,edges,triples,comb,need,it
from flint import fmpq_mat as Mat
from collections import Counter
import argparse,math
h=Q(1,2600)
cap=Q(20001,40000)
w=Q(1,3800)
r3=Q(1501,1000)
def facts():
    mu=(1+cap)*(cap-Q(1,2))
    need(mu*10<h and w*(Q(3,2)-w)>h and w>cap-Q(1,2),'width')
    need(1-4*w>cap and (1-2*w)**2>2*w,'triangles')
    for n in range(1,7):
        for k in range(1,n+1):
            need(sum(Q(comb(k,l)*comb(n-k,l))*(-mu/h)**l for l in range(min(k,n-k)+1))>0,'monotonicity')
def possible(tag):
    for tri in triples:
        v=[tag[k] for k in tri]
        if v.count(-1)>=2 or (v.count(-1)==1 and v.count(1)==2):return False
    return True
def compress(tag,poly):
    ids=[i for i,t in enumerate(tag) if t==0]
    tight=[i for i,t in enumerate(tag) if t!=0]
    shift=[X[i]+(Q(1,2) if t==1 else t) for i,t in enumerate(tag)]
    v=poly.compose(*shift)
    main={};err=Q(0);slices={}
    for a,c in v.to_dict().items():
        s=sum(a[i] for i in tight)
        if s and len(ids)==1:
            key=tuple(int(a[i]) for i in tight)
            slices.setdefault(key,{})[(int(a[ids[0]]),)]=c
        elif s:err+=abs(c)*w**int(s)
        else:main[a]=c
    for key,slice_ in slices.items():
        deg=max(m[0] for m in slice_)
        err+=w**sum(key)*max(abs(t) for t in bern(slice_,[deg+1]))
    r=len(ids);m=5-r
    weight=math.prod(((1+X[i])*(Q(1,2)-X[i])+m*h for i in ids),start=U)
    rem=r3*err*(Q(9,16)+m*h)**r
    f=r3*C.from_dict(main)*weight
    v={tuple(int(e[i]) for i in ids):c for e,c in f.to_dict().items()}
    dims=[int(f.degrees()[i])+1 for i in ids]
    need(len(v)==len(f.to_dict()),'compression')
    return v,dims,rem
def bern(v,dims):
    for n in dims:
        # Bernstein on [-1,cap], monomial degree elevated to n-1.
        B=Mat([[sum(Q(comb(k,i)*comb(n-1-k,j-i),comb(n-1,j))*(-1)**(k-i)*cap**i
                    for i in range(min(k,j)+1)) for k in range(n)] for j in range(n)])
        cols=list(it.product(*[range(a) for a in dims[1:]]))
        T=B*Mat([[v.get((i,)+b,0) for b in cols] for i in range(n)])
        v={b+(i,):T[i,j] for i in range(n) for j,b in enumerate(cols)}
        dims=dims[1:]+dims[:1]
    return [v.get(e,0) for e in it.product(*[range(n) for n in dims])]
def halves(x,dims,i):
    n=dims[i]
    cols=math.prod(dims[i+1:]);rows=math.prod(dims[:i])
    a=[None]*len(x);b=list(a)
    # Subdivide Bernstein nets by de Casteljau. Integer ceiling after each average.
    for r in range(rows):
        for j in range(cols):
            s=r*n*cols+j
            v=x[s:s+n*cols:cols]
            for k in range(n):
                a[s+k*cols]=v[0];b[s+(n-1-k)*cols]=v[-1]
                v=[(p+q+1)//2 for p,q in zip(v,v[1:])]
    return a,b
def certify(v,dims,bound,depth=0):
    m=max(v)
    if m<=bound:return 1,m
    need(depth<19 and dims,'box undecided')
    a,b=halves(v,dims,depth%len(dims))
    n1,m1=certify(a,dims,bound,depth+1)
    n2,m2=certify(b,dims,bound,depth+1)
    return n1+n2,max(m1,m2)
def solve(src,goal):
    facts()
    polys={j:read(src,j) for j in range(1,7)}
    scale=2**130
    covered=skipped=nodes=0;best=Q(0)
    for tag in cases():
        label=''.join('m' if i==-1 else 'p' if i else '_' for i in tag)
        if not possible(tag):skipped+=1;continue
        r=tag.count(0)
        poly=sum((comb(5-r,j-r-1)*h**(j-r-1)*(polys[j][0]+polys[j][1]) for j in range(r+1,7)),ZERO)
        v,dims,rem=compress(tag,poly)
        need(rem<goal,label+' large remainder '+str(float(rem)))
        upper=[math.ceil(Q(t)*scale) for t in bern(v,dims)]
        leaves,m=certify(upper,dims,math.floor((goal-rem)*scale))
        M=Q(m,scale)+rem
        print(label,dims,'remainder %.8g bound %.8g'%(float(rem),float(M)),'leaves',leaves,flush=True)
        need(M<=goal,'price')
        best=max(best,M);nodes+=leaves;covered+=1
    need(sum(1 for t in it.product([-1,0,1],repeat=6) if 1 in t)==665,'total')
    print('VERIFIED p4',goal,'cases',covered,'excluded',skipped,'leaves',nodes,'worst',best,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path)
    ap.add_argument('--goal',default='1/1000')
    opt=ap.parse_args()
    solve(opt.source,Q(opt.goal))
