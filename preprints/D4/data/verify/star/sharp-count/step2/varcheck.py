"""Exact rational replay of angular loss certificates using variance recovery."""
from berncheck import *
from axverify import radius,s
from itertools import combinations_with_replacement
ORB=tuple(combinations_with_replacement(range(3),2))
def tcindices(d,g):
    return [(i,j,k) for i in range(d+1) for j in range(d+1-i) for k in range(j+g,d+1-i-j)]
def tcprice(G,t,bits,cc,d,tilt=1):
    P=ZERO
    for a,z in enumerate(bits):
        y=t[a:]+t[:a]
        diag=ZERO
        for g in (0,1):
            v=[]
            for i,j,k in tcindices(d,g):
                h=y[1][j]*y[2][k]
                if k!=j:h+=(1-2*g)*y[1][k]*y[2][j]
                v.append(y[0][i]*h)
            diag+=bilinear(G[f'TC{g}_{z}'],v,v)
        P+=(1+TRIPLE[a])*(cc[sum(bits)-z]-TRIPLE[a])*diag*Q(1,tilt**(sum(bits)-z))
    return P
def varinv(d=0):
    inv={k:v for k,v in inventory().items() if not k.startswith(('S2_','price'))}
    for h in range(3):
        for g in (0,1):
            for j in range(6):inv[f'S2_{h}_{j}_{g}']=9-g
            for j in range(4):inv[f'price{h}_{j}_{g}']=8-g
    need(type(d) is int and (d==0 or 2<=d<=7),'charge degree')
    if d:
        for g in (0,1):
            for b in (0,1):inv[f'TC{g}_{b}']=len(tcindices(d,g))
    return inv
def domain(n,C,budget,c):
    need(type(n) is int and 24<=n<=29 and rlo**2<8<rhi**2 and Q(2)<C<rlo and 0<budget<n,'inputs')
    delta=1-((rhi-C)/(rlo-2))**3
    high=1-((rlo-C)/(rhi-2))**3
    need(0<delta<high<1,'positive loss')
    S=budget/delta
    cc=(Q(1,2),C/4,1-2/(C*C))
    need(1<S<n and cc[1]<c<=cc[2],'loss target or cap')
    alt=cc[2] if S>=2 else s(C,radius(1-(S-1)*high))
    need(c>=min(alt,cc[2]),('cap',float(alt)))
    return delta,S,cc
def coefficients(n,C,cc):
    z=Q(0);o=Q(1);h=Q(1,2)
    tr=[[o,z,z],[-h,2*o,-h],[z,z,o]]
    red=((C-2)/(rhi-2)-((C-2)/(rlo-2))**2/3)*(cc[2]-cc[1])
    need(red>0,'improvement')
    def values(p,q):
        m=[(1-p)*(1-q),p+q-2*p*q,p*q]
        mx=sum(x*y for x,y in zip(m,cc,strict=True))
        a,b=p*(1-p),q*(1-q)
        return [*m,*[(j-p-q)*m[j] for j in range(3)],
          ((1-p)*b+(1-q)*a)/2,(p*b+q*a)/2,p+q,(a+b)/(2*(n-1)),
          *m,*[x*mx for x in m],o,mx-red*(a+b)]
    data=[[values(x,y) for y in (z,h,o)] for x in (z,h,o)]
    def coeff(u,v):
        return [sum(tr[u][i]*tr[v][j]*data[i][j][k] for i in range(3) for j in range(3)) for k in range(18)]
    result=[coeff(u,v) for u,v in ORB]
    need(result==[coeff(v,u) for u,v in ORB],'symmetry')
    return result
def varpair(G,c,cc,n,L,R,V,weights,h):
    a,b=[-1,cc[0],cc[1],c][h:h+2]
    t=(a+b+(b-a)*X)/2
    U=polys(X,'T',8)
    def sos(key,d):
        w=U[:d+1]
        return bilinear(G[key+'0'],w,w)+(1-X*X)*bilinear(G[key+'1'],w[:-1],w[:-1])
    T=polys(unit(t,c),'T',16)
    prices=[scalar(v[j*17:(j+1)*17],T) for v in [R,V] for j in range(3)]
    leg=polys(unit(t,c),'P',8)
    for r0 in range(2):
        p=ZERO
        for g in range(9):
            w=leg[:9-g];d=w+[-x for x in w]
            p+=(1-t*t)**g*bilinear(G[f'F{r0}_{g}'],d,d)
        prices.append(p)
    uvar=sum(a[0][0]-2*a[0][1]+a[1][1] for a in [G['U'+str(g)] for g in range(1,17)])
    charge=[sos(f'price{h}_{i}_',7) for i in range(4)]
    result=[]
    for j,v in enumerate(weights):
        r=sum(a*b for a,b in zip(prices,v[:8],strict=True))
        r+=v[8]/(n-1)+uvar*v[9]-L/math.comb(n,2)-sos(f'S2_{h}_{j}_',8)
        r-=sum((v[13+i]-t*v[10+i])*charge[i] for i in range(3))
        r-=(v[17]-t*v[16])*charge[3]
        result.append(norm(r))
    return max(result)
def varproof(p,kern,face,n,C,budget,c,bt,d=0):
    start=time.monotonic()
    delta,S,cc=domain(n,C,budget,c)
    need(0<bt<Q(1,2),'triple error')
    l.CAP=c
    k2,k3=l.kernels(kern);G=checkgrams(p,varinv(d))
    R=l.vector(p['r'],51);V=l.vector(p['v'],51);L=l.rational(p['u'])
    h=[Q(a,1<<192) for a in face['h']]
    l.check_face({'h':[str(x) for x in h]},face)
    weights=coefficients(n,C,cc)
    e2=max(varpair(G,c,cc,n,L,R,V,weights,i) for i in range(3))
    tell('label budget',float(S),'proposed',float(L),'raw loss',float(L*delta),'pair error',float(e2))
    t=table(c,c);e3=Q(0)
    pure=(n-2)*k3+3*sym(k2)+(n-2)*(n-3)*l.transfer(h,t)
    for j,bits in enumerate(BITS):
        pp=pure+angular(G,bits,c,n)
        if d:pp+=tcprice(G,t,bits,cc,d)
        for bit,T in zip(bits,t,strict=True):
            b=sum(bits)-bit
            pp+=scalar(R[17*b:17*(b+1)],T)+((n-2)*bit+b-S)*scalar(V[17*b:17*(b+1)],T)
        if j in (0,3):
            H={key[1:]:val for key,val in G.items() if key.startswith(str(j)+'S3_')}
            pp+=l.slack3(H,p['base'],t)
        else:pp+=simple(G,p['mixed'],t,'SL'+str(j),c,c)
        err=box_bound(pp,c,c,bt,j in (0,3))
        tell('bits',bits,'error',float(err))
        e3=max(e3,err)
    E=math.comb(n,2)*e2+Q(math.comb(n,3),n-2)*e3
    tell('cost',float(E),'prequartet loss',float((L-E)*delta),'seconds',round(time.monotonic()-start,1))
    return L-E,delta
def run(a):
    ctx.prec=224;ctx.threads=1
    n=a.n;C=Q(str(a.C));c=Q(str(a.cap));budget=Q(str(a.budget))
    domain(n,C,budget,c)
    degree=getattr(a,'charge',0)
    if a.cmd=='build':
        with (a.out/'loss.json').open('x') as f:json.dump(convert(a.job,varinv(degree),51),f,separators=(',',':'));f.write('\n')
        z=r.k.payload(a.job);face=r.pack_face(a.job)
        p=read(a.out/'loss.json')
    else:
        p=read(index(a.lower)/'loss.json');d=index(a.quartet)
        z=read(d/'Z.json');face=read(d/'face.json')
    raw,kern=r.fixed(z,face,c)
    lower,dlt=varproof(p,kern,face,n,C,budget,c,Q(str(a.triple)),degree)
    if a.cmd=='build':return
    idx=read(d/'summary.json')['index']
    need(type(idx) is int and 0<=idx<=9,'index')
    dg=r.sos.read_pack(d/f'S4-{idx}.json.zst')
    _,e4=r.measure(r.assemble(raw,dg,c),c)
    gap=dlt*(lower-math.comb(n,4)*e4)-budget
    need(gap>0,('budget margin',float(gap)))
    tell('PASS variance loss exclusion',n,C,budget,'margin',float(gap),'224 bits')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build');t.add_argument('job')
    t=sub.add_parser('replay');t.add_argument('lower');t.add_argument('quartet')
    for t in sub.choices.values():
        t.add_argument('n',type=int);t.add_argument('C',type=Fraction);t.add_argument('budget',type=Fraction)
        t.add_argument('cap',type=Fraction)
        t.add_argument('--charge',type=int,default=0)
        t.add_argument('--triple',type=Fraction,default=Fraction(1,2000))
    run(ap.parse_args())
