"""Assemble K4+S4-sum_faces D exactly. Power and mapped Chebyshev forms."""
import kernel as k,sos
from kernel import Path,need,tell,time,itertools,math,C,X,ONE,ZERO,fmpq,fmpz,A,W,json
from functools import lru_cache
from collections import defaultdict
import argparse
CAP=fmpq(503,1000)
BASIS=fmpq(20161**2-10000**2,20161**2) # half width, Chebyshev interval starts at -1
def weight4(cap):
    v=int(cap.p);d=int(cap.q)
    G=[[ONE if i==j else X[sos.EDGES.index(tuple(sorted((i,j))))] for i in range(4)] for j in range(4)]
    def det(ids):
        r=ZERO
        for p in itertools.permutations(ids):
            a=math.prod(G[i][j] for i,j in zip(ids,p,strict=True))
            inv=sum(x>y for x,y in itertools.combinations(p,2))
            r=r+(-1)**inv*a
        return r
    z={'one':(ONE,1),'det4':(det(range(4)),1)}
    for name,base,den in (('es',[(x+1)*(v-d*x) for x in X],d),('em',[det(a) for a in itertools.combinations(range(4),3)],1)):
        e=[ONE]+[ZERO]*len(base)
        for i,a in enumerate(base):
            for j in reversed(range(1,i+2)):e[j]=e[j]+a*e[j-1]
        for i in range(1,len(e)):z[name+str(i)]=(e[i],den**i)
    need(set(z)==set(sos.GROUPS),'weight names')
    return z
def basis_rows(d,a,b,q,incheb,outcheb):
    # Q^i times univariate T_i((a*x+b)/q) or ((a*x+b)/q)^i.
    # When outcheb is true take (2Q)^i to clear x^k -> Chebyshev.
    e=[ONE,b+a*X[0]]
    for i in range(2,d+1):
        e.append(2*e[1]*e[-1]-q*q*e[-2] if incheb else e[1]*e[-1])
    result=[]
    for i,t in enumerate(e):
        v=[0]*(i+1)
        for u,r in t.to_dict().items():
            m=int(u[0])
            if outcheb:
                for j in range(m+1):v[abs(m-2*j)]+=int(r)*(1<<(i-m))*math.comb(m,j)
            else:v[m]+=int(r)
        result.append([(j,fmpz(x)) for j,x in enumerate(v) if x])
    return result,2*q if outcheb else q
def change(P,d,coeff,den):
    # Use the total degree, so the common denominator is den^d.
    need(P.total_degree()<=d,'input degree')
    powers=[fmpz(den)**i for i in range(d+1)]
    src={tuple(map(int,e)):v*powers[d-int(sum(e))] for e,v in P.to_dict().items()}
    for i in range(6):
        dest=defaultdict(fmpz)
        for e,v in src.items():
            if e[i]==0:
                dest[e]+=v
                continue
            x=e[:i];y=e[i+1:]
            for j,z in coeff[e[i]]:dest[x+(j,)+y]+=v*z
        src=dest
    return C.from_dict(src),den**d
def from_cheb(P,d,half):
    need(0<half<=1,'basis')
    a,b=int(half.p),int(half.q)
    return change(P,d,*basis_rows(d,b,b-a,a,True,False))
def to_cheb(P,d,cap):
    a,b=int(cap.p),int(cap.q)
    return change(P,d,*basis_rows(d,b+a,a-b,2*b,False,True))
def pack_face(job):
    import numpy as np
    with np.load(W/'jobs'/job/'out.npz') as f:
        n=f['h']
    return {'degree':14,'scale':192,'h':[int(float(v)*(1<<192)) for v in n]}
def transfer(face,cap):
    need(set(face)=={'degree','scale','h'} and type(face['degree']) is int and type(face['scale']) is int and face['degree']==14 and face['scale']==192,'face')
    n=face['degree'];hs=face['h']
    indices=[c for c in itertools.combinations_with_replacement(range(n+1),3) if sum(c)<=n]
    need(type(hs) is list and len(hs)==len(indices) and all(type(v) is int and v.bit_length()<=300 for v in hs),'face coefficients')
    tab=defaultdict(int)
    for c,h in zip(indices,hs,strict=True):
        keys=set(itertools.permutations(c))
        for key in keys:tab[(*key,0,0,0)]+=h*(6//len(keys))
    D,den=from_cheb(C.from_dict(tab),n,(cap+1)/2)
    def sel(i,j,l):return D.compose(X[i],X[j],X[l],*X[3:])
    # All four three-vertex subsets of the edge order 12 13 14 23 24 34.
    faces=[tuple(sos.EDGES.index(e) for e in itertools.combinations(I,2)) for I in itertools.combinations(range(4),3)]
    need(faces==[(0,1,3),(0,2,4),(1,2,5),(3,4,5)],'face order')
    return sum(sel(*tri) for tri in faces),den*(6<<192)
def combine(P,Q):
    d=math.lcm(int(P[1]),int(Q[1]))
    return P[0]*(d//P[1])+Q[0]*(d//Q[1]),d
def fixed(z,face,cap):
    T,D=k.angular(z)
    K2,K3,K4=k.expand(T)
    F,E=transfer(face,cap)
    return combine((K4,D),(-F,E)),k.k23(K2,K3,D)
def assemble(fixed,doc,cap):
    start=time.monotonic()
    sos.validate(doc)
    tables=sos.generate(doc,list(sos.GROUPS))
    W4=weight4(cap)
    total=fixed
    for name,d in sos.GROUPS.items():
        p,D=from_cheb(tables[name],2*d,BASIS)
        w,E=W4[name]
        term=p*w
        total=combine(total,(term,D*E*sos.common_den()))
    need(total[0].total_degree()<=16,'size of residual')
    a,b,c,d,e,f=X
    need(all(total[0]==total[0].compose(*perm) for perm in [(a,d,e,b,c,f),(b,a,c,d,f,e),(a,c,b,e,d,f)]),'residual symmetry')
    tell('exact assembly seconds',round(time.monotonic()-start,3),'terms',len(total[0]),'den bits',int(total[1]).bit_length())
    return total
def save_power(p,P):
    num,den=P
    with p.open('w') as f:
        print(den,file=f)
        for e,v in num.to_dict().items():print(*map(int,e),v,file=f)
def read_power(p):
    with p.open() as f:
        den=int(f.readline());need(den>0,'denominator')
        v={}
        for line in f:
            *e,q=map(int,line.split());e=tuple(e)
            need(len(e)==6 and min(e)>=0 and sum(e)<=16 and e not in v and q!=0,'numerator')
            v[e]=q
        return C.from_dict(v),den
def measure(P,cap):
    T,d=to_cheb(P[0],16,cap)
    den=d*P[1]
    values=T.coeffs()
    mod=fmpq(sum(map(abs,values)),den)
    tell('Chebyshev residual',float(mod),'constant',float(fmpq(T.to_dict().get((0,)*6,0),den)),'charge',float(10626*mod))
    return (T,den),mod
def control(P):
    import random
    r=random.Random(72)
    # integer points of the ambient polynomial support, and x_i=0
    vals=[]
    for i in range(8):
        a=[r.choice([-1,0]) for _ in range(6)] if i else [0]*6
        vals.append(float(fmpq(P[0](*a),P[1])))
    tell('exact values',vals)
def main(c):
    face=pack_face(c.job)
    (c.out/'face.json').write_text(json.dumps(face,separators=(',',':'))+'\n')
    data=k.read(c.z)
    base,small=fixed(data,face,CAP)
    s=sos.read_pack(c.pack)
    P=assemble(base,s,CAP)
    save_power(c.out/'R4.txt',P)
    control(P)
    _,norm=measure(P,CAP)
    tell('EXACT_RESIDUAL_ONLY',float(norm))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path);p.add_argument('job');p.add_argument('z',type=Path);p.add_argument('pack',type=Path)
    main(p.parse_args())
