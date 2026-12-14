"""Representatives for a chosen number of loose cosines. Exact input parsing."""
from extract import U,X,C,Q,ZERO,it,need,Path
from math import comb
import sys
edges=list(it.combinations(range(4),2))
perms=[[edges.index(tuple(sorted([p[i],p[j]]))) for i,j in edges] for p in it.permutations(range(4))]
triples=[[edges.index(e) for e in it.combinations(t,2)] for t in it.combinations(range(4),3)]
def canon(a):return min(tuple(a[j] for j in p) for p in perms)
def cases():
    # -1 near -1, 1 near +1/2, 0 unrestricted. A positive excess needs a 1.
    return sorted({canon(x) for x in it.product([-1,0,1],repeat=6) if 1 in x},key=lambda x:(x.count(0),x))
def read(d,j):
    with (d/f'a{j}.txt').open() as f:
        a,n,b=next(f).split();E=Q(b)
        need(int(a)==j and 0<=E<Q(1,10**19),'extraction')
        terms={}
        for s in f:
            v,*e=s.split()
            e=tuple(map(int,e))
            need(len(e)==6 and min(e)>=0 and sum(e)<=16-2*j and e not in terms,'term')
            terms[e]=Q(v)
        need(len(terms)==int(n)>0,'count')
        A=C.from_dict(terms)
    # Adjacent transpositions generate S4.
    for p in [perms[1],perms[2],perms[6]]:
        need(A==A.compose(*(X[i] for i in p)),'angular symmetry')
    return A,E
def loose_sample(src):
    import numpy as np
    from scipy.stats import qmc
    polys=dict((j,read(src,j)[0]) for j in range(1,7))
    for tag in cases():
        r=tag.count(0)
        poor=any(tag[i]==-1 and tag[k]==-1 and tag[j]==1 for i,j,k in it.permutations(range(6),3) if sorted([i,j,k]) in triples)
        if poor:continue
        t=[u if not s else U*(Q(1,2) if s==1 else -1) for s,u in zip(tag,X)]
        ids=[i for i,s in enumerate(tag) if not s]
        a=polys[r+1].compose(*t)
        V=np.tile(np.array(tag,dtype=float),(16384 if r else 1,1))
        V[V==1.]=.5
        if r:V[:,ids]=qmc.Sobol(r,seed=31).random_base2(14)*1.5-1
        Z=np.stack([V**i for i in range(15)])
        F=np.zeros(len(V))
        for idx,v in a.to_dict().items():
            s=float(v)
            for i in ids:
                if idx[i]:s=s*Z[int(idx[i]),:,i]
            F+=s
        F*=1.501*np.prod((V[:,ids]+1)*(.5-V[:,ids]),axis=1)
        G=np.broadcast_to(np.eye(4),(len(V),4,4)).copy()
        for i,(l,h) in enumerate(edges):G[:,l,h]=G[:,h,l]=V[:,i]
        g=np.linalg.eigvalsh(G)[:,0]
        print(r,''.join('m' if s==-1 else 'p' if s else '_' for s in tag),'%.7f %.7f %.7f'%(F.max(),F[g>=-.05].max(initial=0),g.max()),flush=True)
if __name__=='__main__':loose_sample(Path(sys.argv[1]))
