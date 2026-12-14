"""Replay a complete variable-amplitude angular interval from rational files only."""
import sys,argparse,json,math
from pathlib import Path
from fractions import Fraction as F
import axlower as lo
from axlower import r,Q,read,need,tell,W,X,polys,unit,scalar,l
from flint import ctx
from math import comb
def minorant(p,c):
    """Build only. Columns are dimension-four Gegenbauer polynomials plus 1/23."""
    import numpy as np
    from scipy.optimize import linprog
    t=np.unique(np.r_[np.linspace(-1,float(c),8001),[-1.,-.5,0.,.5]])
    price=np.polynomial.chebyshev.chebval(2*(t+1)/(1+float(c))-1,[float(F(x)) for x in p['v']])
    a,b=np.zeros_like(t),np.ones_like(t)
    mat=[]
    for j in range(24):
        a,b=b,2*t*b-a
        mat.append(b/(j+2)+1/23)
    sol=linprog([0]*24+[-1],np.column_stack([*mat,t*0+1/276]),price,bounds=[(0,None)]*24+[(None,None)],method='highs-ds',
                options={'threads':1,'dual_feasibility_tolerance':1.e-10,'primal_feasibility_tolerance':1.e-10})
    need(sol.success,'price proposal')
    return [str(F(float(max(0.,z)))) for z in sol.x[:24]]
def verify_price(p,c,v):
    coeff=l.vector(v,24)
    need(min(coeff)>=0,'LP positivity')
    V=scalar(l.vector(p['v'],17),polys(unit(X,c),'T',16))
    U=polys(X,'U',24)
    f=V-sum(a*(U[j]/(j+1)+Q(1,23)) for j,a in enumerate(coeff,1))
    groups=500
    g=f.compose(-1+(1+c)*X,l.Y,l.Z)
    need(g.total_degree()<=24,'degree')
    power=[g.to_dict().get((j,0,0),Q(0)) for j in range(25)]
    # Bernstein coefficients on the whole unit interval.
    t=[sum(power[j]*Q(comb(i,j),comb(24,j)) for j in range(i+1)) for i in range(25)]
    def visit(v,d):
        if d==0:return min(v)
        start=[v[0]];end=[v[-1]]
        for _ in range(24):
            v=[(x+y)/2 for x,y in zip(v,v[1:])]
            start.append(v[0]);end.append(v[-1])
        return min(visit(start,d-1),visit(end[::-1],d-1))
    value=276*visit(t,8)
    d4=sum(m*V(x,0,0) for m,x in zip([12,96,72,96],[-1,Q(-1,2),0,Q(1,2)],strict=True))
    need(value<=d4,'24-cell test')
    tell('V lower',float(value),'control D4',float(d4))
    return value
def cbrtlo(q):
    need(0<=q<=1,'cube')
    a=0;b=10**24
    end=b
    while b>a+1:
        x=(a+b)//2
        if x**3*q.q<=q.p*end**3:a=x
        else:b=x
    y=Q(a,end)
    need(y**3<=q and (y+Q(1,end))**3>=q,'root')
    return y
den=10**24
rlo=Q(math.isqrt(8*den**2),den)
rhi=rlo+Q(1,den)
def s(a,b):return (a*a+b*b-4)/(2*a*b)
def radius(w):return rhi-(rlo-2)*cbrtlo(w)
def envelope(q,c,b,bmin):
    need(rlo**2<8<rhi**2 and 0<q<1 and Q(1,2)<c<=Q(259,500),'envelope inputs')
    C=2+4*(c-Q(1,2))
    # The rational arguments are pushed just beyond R for the upper bound.
    # s(C,r) increases there for C <= 2.072.
    need(C<=Q(2072,1000) and s(C,rhi)<=b and s(C,radius(q))<=bmin<b,'mixed envelope')
    z=(4*c-1)/3
    a0=Q(18,25)-(Q(11,15)+Q(9,25))*z
    a1=Q(9,25)-Q(39,25)*z+Q(3,5)*(Q(11,5)-z)
    a2=Q(2,3)*(Q(39,25)-Q(11,5)*z)+Q(4,7)
    a3=Q(2,5)*(Q(11,5)-z)
    a4=Q(8,35)
    need(c*c<Q(1,2) and min(a0,a1,a2,a3,a4)>0 and sum([a0,a1,a2,a3,a4])==Q(128,25)*(1-z)<10*a0,'projected bound')
    return C
def interval(ql,qh,q,c,b,bmin,L,V,n=100):
    C=envelope(q,c,b,bmin)
    need(type(n) is int and 0<n<=10000 and 0<ql<qh<1 and radius(1-qh)<=C,'cell domain')
    delta=(qh-ql)/n
    margin=None
    for j in range(n):
        low=ql+j*delta;high=low+delta
        N=Q(1) if low>=q else cbrtlo((low/q)**2)
        top=Q(9,4)*(radius(1-high)-2)
        base=L+(1-N)*min(Q(0),V)
        gap=base-top
        need(gap>0,('upper physical excess exceeds lower bound',j,float(low),float(base),float(top)))
        if margin is None or gap<margin:margin=gap
    tell('interval',str(ql),str(qh),'pieces',n,'least margin',float(margin))
    return margin
def pack(a):
    def file(d,name):return W/'jobs'/d/name
    cfg=read(file(a.quartet,'summary.json'));c=Q(cfg['cap'])
    p=read(file(a.lower,'low.json'))
    coeff=minorant(p,c)
    m={'format':'d4-marked-v1','lower':a.lower,'quartet':a.quartet,'index':cfg['index'],'c':str(c),'v':coeff}
    for k in ['start','end','q','b','bmin']:m[k]=str(getattr(a,k))
    with (a.out/'interval.json').open('x') as f:json.dump(m,f,separators=(',',':'));f.write('\n')
    return a.out/'interval.json'
def verify(path,*,extra=None):
    import re
    m=read(path)
    keys=['start','end','q','c','b','bmin']
    need(type(m) is dict and set(m)=={'format','lower','quartet','index','v',*keys} and m['format']=='d4-marked-v1','manifest')
    need(all(type(m[t]) is str and re.fullmatch(r's2[a-z0-9]{1,20}',m[t]) for t in ['lower','quartet']),'paths')
    need(type(m['index']) is int and 0<=m['index']<=9,'index')
    a,z,q,c,b,b1=(l.rational(m[k],False) for k in keys)
    C=envelope(q,c,b,b1)
    need(0<a<z<1 and radius(1-z)<=C,'radial caps')
    four=W/'jobs'/m['quartet']
    p=read(W/'jobs'/m['lower']/'low.json')
    face=read(four/'face.json')
    raw,kern=r.fixed(read(four/'Z.json'),face,c)
    net=lo.verify(p,kern,face,c,b,b1)
    price=verify_price(p,c,m['v'])
    dg=r.sos.read_pack(four/f"S4-{m['index']}.json.zst")
    P=r.assemble(raw,dg,c)
    _,e4=r.measure(P,c)
    margin=interval(a,z,q,c,b,b1,net-10626*e4,price)
    if extra is not None:extra(a,z,q,c,b,b1,net-10626*e4,price)
    tell('PASS AX16 local 224 bits',a,z,'minimum gap',float(margin))
    return a,z
if __name__=='__main__':
    ctx.prec=224;ctx.threads=1
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    cmd=ap.add_subparsers(required=True,dest='cmd')
    t=cmd.add_parser('build')
    t.add_argument('lower');t.add_argument('quartet')
    for nm in ['start','end','q','b','bmin']:t.add_argument(nm,type=F)
    t=cmd.add_parser('verify');t.add_argument('path',type=Path)
    a=ap.parse_args()
    verify(pack(a) if a.cmd=='build' else a.path)
