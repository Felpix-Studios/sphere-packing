"""Exact radial dispersion signs attached to a common corrected angular quadruple."""
from varcheck import *
from math import comb
from functools import lru_cache
ZP=Q(0);OP=Q(1);CAP=Q(3,4)
def pairs(n):
    return tuple(combinations_with_replacement(range(n+1),2))
def winv(d,g):
    need(type(g) is int and (g==0 or 2<=g<=9),'global degree')
    inn={k:v for k,v in varinv(d).items() if not k.startswith(('S2_','price'))}
    if g:
        for j in range(1,17):inn[f'U{j}']=g+1
        inn.update(count=1,S1_0=max(8,3+g)+1,S1_1=max(8,3+g))
    else:inn.update(S1_0=2,S1_1=2)
    for h in range(2):
        for z in (0,1):
            for i in range(55):inn[f'S2_{h}_{i}_{z}']=9-z
            for i in range(36):inn[f'c{h}_{i}_{z}']=8-z
    return inn
def pack(job,d,g):
    import numpy as np
    n=10 if g else 3
    with np.load(index(job)/'out.npz',allow_pickle=False) as v:
        need(v['v'].shape in ((0,),(51,)),'signed price size')
        size=len(v['v'])
    z=convert(job,winv(d,g),size)
    with np.load(index(job)/'out.npz',allow_pickle=False) as v:
        x=v['alpha']
        need(x.shape==(n,) and x.dtype==np.float64 and np.isfinite(x).all(),'allowance')
        a=[str(Fraction(float(t))) for t in x]
    return {'version':'whole-v1','degree':g,'charge':d,'lower':z,'alpha':a}
def weighted_kernel(z,face):
    T,D=r.k.angular(z)
    k2,k3,k4=r.k.expand(T)
    u,v,t,*rest=r.k.X
    j=2*T.compose(v,t,r.k.ONE,t,v,u)
    a,b,c=[l.C.from_dict({tuple(map(int,k[:3])):Q(x,D) for k,x in poly.to_dict().items()}) for poly in (k2,k3,j)]
    need(a.total_degree()<=16 and b==3*sym(c),'overlap')
    F,E=r.transfer(face,CAP)
    return r.combine((k4,D),(-F,E)),a,c
def tri(G,p,d,t,bits,c=CAP,tilt=1):
    P=ZERO
    for i,u in enumerate(bits):
        t0,x,y=TRIPLE[i],TRIPLE[(i+2)%3],TRIPLE[(i+1)%3]
        v,w=bits[(i+1)%3],bits[(i+2)%3]
        a=polys(unit(x,c),'P',8);b=polys(unit(y,c),'P',8)
        for h,H0 in enumerate(polar(t0,x,y)):
            m=9-h
            F=[row[w*m:(w+1)*m] for row in G[f'F{u}_{h}'][v*m:(v+1)*m]]
            P+=22*H0*bilinear(F,a[:m],b[:m])
    if d:P+=tcprice(G,t,bits,[Q(1,2),rhi/4,c],d,tilt)
    return P
def allowance(g,A,G,L,joint=None):
    p=(1+X)/2
    if g:
        w=(1-p)**3;u=1-w
        v=[comb(g,j)*p**j*(1-p)**(g-j) for j in range(g+1)]
        a=scalar(A,[comb(9,j)*p**j*(1-p)**(9-j) for j in range(10)])
        T=polys(X,'T',max(8,g+3))
        S=bilinear(G['S1_0'],T,T)+(1-X*X)*bilinear(G['S1_1'],T[:-1],T[:-1])
    else:
        u=p;w=1-p;v=[w,p]
        a=scalar(A,[w*w,2*w*p,p*p])
        S=w*bilinear(G['S1_0'],v,v)+p*bilinear(G['S1_1'],v,v)
    diag=sum(bilinear(G[f'U{j}'],v,v) for j in range(1,17))
    h=(24-w)*a-w*diag/2-u+L/24
    if g:h=w*h-(78*w/24-1)*G['count'][0][0]
    if joint is not None:h-=joint.single(w)
    e=h-S
    need(e.total_degree()<=max(16,6+2*g),'singleton degree')
    r=[Q(0)]*25
    for (i,j,k),a in e.to_dict().items():
        need(j==k==0 and 0<=i<=24,'singleton variable')
        for z in range(i+1):r[abs(i-2*z)]+=Q(comb(i,z),1<<i)*a
    return sum(map(abs,r))
@lru_cache(None)
def parts(i,d,a,b):
    # coefficient of w^a(1-w)^b in degree d with h=(r-2)/g
    need(3*(a+b)<=d,'power')
    return sum(Q((-1)**l*comb(b,l)*comb(d-i,3*(a+l)),comb(d,3*(a+l))) for l in range(b+1))
def weights(i,j):
    A=lambda a,b:parts(i,9,a,b)
    B=lambda a,b:parts(j,9,a,b)
    v=[A(1,0),A(0,1)];w=[B(1,0),B(0,1)]
    z=[v[0]*w[0],v[0]*w[1]+v[1]*w[0],v[1]*w[1]]
    M=[Q(0)]*3
    F=[[[Q(0)]*2 for _ in range(2)] for _ in range(2)]
    for r0 in (0,1):
        for s0 in (0,1):
            b=r0+s0
            M[b]+=A(1-r0,r0+1)*w[s0]+v[r0]*B(1-s0,s0+1)
            for e in (0,1):
                F[e][r0][s0]=(v[e]*B(3-b,b)+w[e]*A(3-b,b))/2
    return [z[i]+M[i]/22 for i in range(3)],F,z[0]
def gapweights(i,j):
    # Slight constant enlargement for the upper endpoint substituted for R.
    err=16*(rhi-rlo)
    def e(i,a):
        h=i-a
        if not 0<=h<=2:return (ZP,ZP,ZP)
        u=Q(comb(7,a)*comb(2,h),comb(9,i))
        return u,u*(2+(rhi-2)*h/2),u*[4,2*rhi,rhi*rhi][h]
    def m(a,b):
        h,x,X0=e(i,a);k,y,Y0=e(j,b)
        return [(X0*k+h*Y0-(4-err)*h*k)/8,x*y/4]
    for a,b in pairs(7):
        x,y=m(a,b)
        if a!=b:
            u,v=m(b,a)
            x+=u;y+=v
        yield x,y
def signed(i,j,D):
    A=lambda r,s:parts(i,9,r,s)
    B=lambda r,s:parts(j,9,r,s)
    C=[Q(0)]*3
    for e in (0,1):
        for f in (0,1):
            C[e+f]+=(D*A(1-e,e)*B(1-f,f)-A(2-e,e+1)*B(1-f,f)-A(1-e,e)*B(2-f,f+1))/22
    return C
def floors(V,z=Q(2936,1000)):
    from chebmin import floor16
    w=[floor16(scalar(V[17*i:17*(i+1)],polys(X,'T',16))) for i in range(3)]
    a,b,c=[max(Q(0),-x) for x in w]
    f=288*a+24*z*max(Q(0),b-a)+(z*z/2)*max(Q(0),c-a)
    tell('price floors',*[float(x) for x in w],'total lower',-float(f))
    need(f<22,'weighted transfer slope')
    return f
def pairchi(G,g,alpha,K2,M,h,V0=None,D=None,fine=False,front=None):
    a,b=[-1,Q(1,2),CAP][h:h+2]
    t=(a+b+(b-a)*X)/2
    T=polys(X,'T',8)
    def sos(key,d):
        V=T[:d+1]
        return bilinear(G[key+'0'],V,V)+(1-X*X)*bilinear(G[key+'1'],V[:-1],V[:-1])
    H=polys(unit(t,CAP),'T',16)
    m=[scalar(M[17*i:17*(i+1)],H) for i in range(3)]
    if V0:p0=[scalar(V0[17*i:17*(i+1)],H) for i in range(3)]
    k2=K2.compose(t,Y,Z)
    U=polys(t,'U',16)
    V=polys(unit(t,CAP),'P',8)
    F=[[[ZERO for _ in (0,1)] for _ in (0,1)] for _ in (0,1)]
    for r in (0,1):
        for s in range(9):
            d=9-s;v=V[:d]
            for o in (0,1):
                for z in (0,1):
                    F[r][o][z]+=(1-t*t)**s*bilinear([x[z*d:(z+1)*d] for x in G[f'F{r}_{s}'][o*d:(o+1)*d]],v,v)
    pay=[sos(f'c{h}_{j}_',7) for j in range(36)]
    def node(i):
        if g:
            return alpha[i],[Q(comb(i,k)*comb(9-i,g-k),comb(9,g)) for k in range(g+1)]
        z=lambda a,b:parts(i,9,a,b)
        return sum(alpha[j]*comb(2,j)*z(2-j,j) for j in range(3)),[z(1,0),z(0,1)]
    R=Q(0);r0=Q(0)
    for b,(i,j) in enumerate(pairs(9)):
        a,x=node(i);p,y=node(j)
        v,f,k=weights(i,j)
        T0=scalar(v,m)-a-p-k*k2
        if V0:T0+=scalar(signed(i,j,D),p0)
        if front is not None:T0+=front.pair(i,j,G)
        if getattr(front,'joint',None) is not None:T0-=front.joint.pair(i,j,t)
        for s in range(1,17):
            K=G[f'U{s}']
            q=sum(x[j]*y[k]*w for j,row in enumerate(K) for k,w in enumerate(row))
            T0-=q*U[s]/(s+1)
        T0-=sum(f[u][v][s]*F[u][v][s] for u in (0,1) for v in (0,1) for s in (0,1))
        pure=sos(f'S2_{h}_{b}_',8)
        T0-=pure
        for w,(A,B) in zip(pay,gapweights(i,j),strict=True):
            if A or B:T0-=(A-B*t)*w
        err=norm(T0)
        if fine and err>Q(1,10**9):
            from chebmin import floor16
            err=min(err,max(Q(0),-floor16(T0)))
            if front is not None and err>Q(1,10**7):
                # Removing a whole univariate SOS is a legal choice of zero slack.
                err=min(err,max(Q(0),-floor16(T0+pure)))
        R=max(R,err)
        if not b:r0=err
    return R,r0
def lower(z,face,b,bt,fine=False,front=None,trace=None):
    need(set(b)=={'version','degree','charge','lower','alpha'} and b['version']=='whole-v1','wrapper')
    g=b['degree'];d=b['charge'];p=b['lower']
    fixed,k2,k3=weighted_kernel(z,face)
    inv=winv(d,g) if front is None else front.inventory(d,g)
    need(type(p) is dict and type(p['gram']) is dict and set(p['gram'])==set(inv),'whole inventory')
    G={}
    for start in range(0,len(inv),210):
        part=dict(list(inv.items())[start:start+210])
        G.update(checkgrams(dict(p,gram={k:p['gram'][k] for k in part}),part))
    need(set(G)==set(inv),'missing batch')
    a=l.vector(b['alpha'],10 if g else 3)
    L=l.rational(p['u']);M=l.vector(p['r'],51)
    V0=[] if p['v']==[] else l.vector(p['v'],51)
    D=Q(406528,1000000) if front is None else front.target
    need(-1<L<6 and 0<bt<1,'free')
    flo=floors(V0,Q(2936,1000) if front is None else Q(578,1000)) if V0 else Q(0)
    tilt=getattr(front,"tilt",1)
    need(type(tilt) is int and tilt in (1,3),"tilt")
    l.CAP=CAP
    h=[Q(x,1<<192) for x in face['h']]
    l.check_face({'h':[str(x) for x in h]},face)
    e1=allowance(g,a,G,L) if front is None else front.allowance(g,a,G,L)
    checks=[pairchi(G,g,a,k2,M,y,V0,D,fine,front) for y in (0,1)]
    e2=max(x for x,y in checks);first=max(y for x,y in checks)
    tell('first Bernstein pair error',float(first))
    tell('global upper',float(L),'singleton',float(e1),'pair',float(e2))
    t=table(CAP,CAP);cost=l.transfer(h,t)
    e3=Q(0);e30=Q(0)
    for j,bits in enumerate(BITS):
        pp=tri(G,p,d,t,bits,tilt=tilt)+22*(21+sum(bits))*cost
        if getattr(front,"joint",None) is not None:pp+=front.joint.triple(bits)
        for i,u in enumerate(bits):
            B=sum(bits)-u
            pp+=scalar(M[17*B:17*(B+1)],t[i])
            if V0 and u:pp+=scalar(V0[17*B:17*(B+1)],t[i])
            if u==0:pp+=22*k3.compose(*(TRIPLE[i:]+TRIPLE[:i]))
        if j in (0,3):
            H={key[1:]:val for key,val in G.items() if key.startswith(str(j)+'S3_')}
            pp+=l.slack3(H,p['base'],t)
        else:pp+=simple(G,p['mixed'],t,'SL'+str(j),CAP,CAP)
        err=box_bound(pp,CAP,CAP,bt,j in (0,3))
        tell('bits',bits,'error',float(err))
        e3=max(e3,err)
        if not j:e30=err
    E=L+(78 if g else 24)*e1+288*e2+Q(2304,22)*e3
    slope=Q(0)
    if fine:
        E=L+(78 if g else 24)*e1+288*first+Q(2304,22)*e30
        slope=72*(e2-first)+Q(288,22)*(e3-e30)
        need(0<=slope<1,'error slope')
        if V0 and front is None:
            E+=Q(626,1000)*slope
            slope=Q(0)
    tell('prequartet Z upper',float(E/(1-slope)),'charge slope',float(slope))
    if trace is not None:trace.extend([L,e1,first,e2-first,e30,e3-e30,flo])
    return fixed,E,slope
def run(a):
    ctx.prec=224;ctx.threads=1
    if a.cmd=='build':
        with (a.out/'whole.json').open('x') as f:json.dump(pack(a.job,a.charge,a.degree),f,separators=(',',':'));f.write('\n')
        z=r.k.payload(a.job);face=r.pack_face(a.job);b=read(a.out/'whole.json')
    else:
        b=read(index(a.lower)/'whole.json');d=index(a.quartet)
        z=read(d/'Z.json');face=read(d/'face.json')
    fixed,E,slope=lower(z,face,b,Q(str(a.triple)),a.fine)
    if b['lower']['v']:
        need(E<Q(406528,1000000),'conditional lower target')
        if a.cmd=='replay':need(Q(str(a.bound))<=Q(406528,1000000),'conditional target')
    if a.cmd=='build':return
    idx=read(d/'summary.json')['index']
    need(type(idx) is int and 0<=idx<=9,'index')
    dg=r.sos.read_pack(d/f'S4-{idx}.json.zst')
    if a.fresh:r.BASIS=Q(7,8)
    _,e4=r.measure(r.assemble(fixed,dg,CAP),CAP)
    total=(E+13824*e4)/(1-slope)
    need(total<Q(str(a.bound))<=Q(2936,1000),('Z',float(total)))
    tell('PASS weighted dispersion',float(total),'below',a.bound,'224 bits')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build');t.add_argument('job');t.add_argument('charge',type=int);t.add_argument('degree',type=int)
    t=sub.add_parser('replay');t.add_argument('lower');t.add_argument('quartet');t.add_argument('bound',type=Fraction)
    t.add_argument('--fresh',action='store_true')
    for t in sub.choices.values():
        t.add_argument('--fine',action='store_true')
        t.add_argument('--triple',type=Fraction,default=Fraction(1,1000))
    run(ap.parse_args())
