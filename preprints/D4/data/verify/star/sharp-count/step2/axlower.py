"""Rational conversion and replay for a simultaneous angular certificate.
Only build() uses numpy. Use the same face transfer as the quartic replay.
"""
from pathlib import Path
import sys,json,subprocess,time
from fractions import Fraction
from flint import fmpq as Q
A=Path(__file__).resolve().parent
W=A.parent
sys.path[:0]=[str(W/'team/flags'),str(W/'quartet')]
import lower as l
from axbox import box_bound
import residual as r
from lower import X,Y,Z,ONE,ZERO,sym,polys,bilinear,scalar,TRIPLE,norm
from kernel import need,tell,read,unpack,sympack
SHIFT=192
AS={'one':8,'edge':7,'s':7,'p':6,'gram':6}
MULT={8:(95,70),7:(70,50),6:(50,34)}
def sizes():
    d={n:v for n,v in l.SIZES.items() if n.startswith('S')}
    d.update({f'U{i}':2 for i in range(1,17)})
    for i in range(9):
        for k in 'ABF':d[k+str(i)]=(9-i)*(2 if k=='F' else 1)
    d.update({'SX':120,'eta':1,'zeta':1})
    for tag in ('SA0','SA1','SB'):
        for w,g in AS.items():
            for rep,m in zip(('triv','sign'),MULT[g],strict=True):d[f'{tag}_{w}_{rep}']=m
    return d
def build(path):
    import numpy as np
    import four_mix as fm
    def exact(x):return str(Fraction(float(x)))
    def basis(G):
        b=fm.Y.SymBasis(G,8)
        return {name:[[[[*b.mons[j],exact(t)] for j,t in zip(ids,rows[a],strict=True) if t]
                       for _,ids,rows in b.elems[name]] for a in range(d)] for name,d in b.dims.items()}
    p={'version':'AX16-1','shift':SHIFT,'gram':{}}
    with np.load(path,allow_pickle=False) as f:
        need(len(f.files)==len(set(f.files)),'keys')
        for k,n in sizes().items():
            a=f[k]
            need(a.shape==(n,n) and a.dtype==np.float64 and np.isfinite(a).all(),'data '+k)
            p['gram'][k]=sympack(a,SHIFT)
        for k in ['r','v']:p[k]=[exact(x) for x in f[k]]
        need(f['u'].shape==(),'objective')
        p['u']=exact(f['u'].item())
    g=fm.Y.s3_group();gx,_=fm.Y.point_stabilizer_s3(g,0)
    p.update(base=basis(g),mixed=basis(gx),tensor=[list(x) for x in fm.Y.SymBasis(gx,7).mons])
    return p
def grams(p):
    need(type(p) is dict and set(p)=={'version','shift','gram','r','v','u','base','mixed','tensor'}
         and p['version']=='AX16-1' and type(p['shift']) is int and p['shift']==SHIFT,'schema')
    inv=sizes()
    G=p['gram']
    need(type(G) is dict and set(G)==set(inv),'inventory')
    inputs=['v1','1','2','0',str(len(G))]
    ans={}
    for name,n in inv.items():
        m=unpack(G[name],n)
        inputs += [str(n),'1','0',*map(str,G[name])]
        ans[name]=[[Q(x,1<<SHIFT) for x in v] for v in m]
    a=subprocess.run([r.sos.A/'cheb'],input=' '.join(inputs),text=True,capture_output=True)
    need(a.returncode==0 and not a.stderr and a.stdout.split()==['POLY','1','0','1','0','1','0','END_POLY','PASS','1',str(len(G)),'224'],'lower PSD '+a.stderr)
    tell('lower Gram checks',len(G),'positive definite at 224 bits')
    return ans
def unit(x,b):return 2*(1+x)/(1+b)-1
def mapped(x,b):return (x*(1+b)+b-1)/2
def polar(t,x,y):
    v=[ONE,t-x*y];s=(1-x*x)*(1-y*y)
    for g in range(2,9):v.append(((2*g-1)*v[1]*v[-1]-(g-1)*s*v[-2])/g)
    return v
def mixed_sym(p):
    return (p+p.compose(X,Z,Y))/2
def ppq(G,c,b,u):
    t,x,y=TRIPLE
    T=polys(unit(t,c),'P',8);V=polys(unit(x,b),'P',8);U=polys(unit(y,b),'P',8)
    out=ZERO
    for g,(a,h,j) in enumerate(zip(polar(t,x,y),polar(y,t,x),polar(x,t,y),strict=True)):
        m=9-g;v=V[:m];w=U[:m];s=T[:m]
        J=G[('A' if not u else 'B')+str(g)]
        F=G[f'F{g}'];D=[row[m:] for row in F[m:]];E=[row[m:] for row in F[:m]]
        def diag(M):return ((1-x*x)**g*bilinear(M,v,v)+(1-y*y)**g*bilinear(M,w,w))/46
        out+=a*bilinear(J,v,w)+diag(J)+h*bilinear(E,s,v)+j*bilinear(E,s,w)+u*diag(D)
    p,q=polys(x,'U',16),polys(y,'U',16)
    for g in range(1,17):
        H=G['U'+str(g)]
        out+=H[0][1]*(p[g]+q[g])/(23*(g+1))+u*H[1][1]/552
    return out
def pqq(G,b):
    t,x,y=TRIPLE
    V=polys(unit(x,b),'P',8);U=polys(unit(y,b),'P',8)
    out=ZERO
    for g,a in enumerate(polar(t,x,y)):
        m=9-g;F=G['F'+str(g)]
        out+=a*bilinear([row[m:] for row in F[m:]],V[:m],U[:m])
    p=polys(t,'U',16)
    for g in range(1,17):out+=G['U'+str(g)][1][1]*p[g]/(24*(g+1))
    return out
def pure(G,c):
    v=polys(unit(X,c),'P',8);w=polys(unit(Y,c),'P',8)
    out=ZERO
    for g,a in enumerate(polar(Z,X,Y)):
        m=9-g;F=[row[:m] for row in G[f'F{g}'][:m]]
        out+=22*a*bilinear(F,v[:m],w[:m])+(1-X*X)**g*bilinear(F,v[:m],v[:m])
    p=polys(X,'U',16)
    for g in range(1,17):out+=G['U'+str(g)][0][0]*(p[g]/(g+1)+Q(1,23))
    return 3*sym(out)
def table(c,b):
    return [polys(unit(x,k),'T',16) for x,k in zip(TRIPLE,(c,b,b),strict=True)]
def mon(tables,e):
    i,j,k=e
    return tables[0][i]*tables[1][j]*tables[2][k]
def simple(G,p,tables,tag,c,b):
    need(type(p) is dict and set(p)=={'triv','sign'},'mixed basis keys')
    s,t,u=[(x+1)*(k-x) for x,k in zip(TRIPLE,(c,b,b),strict=True)]
    weights={'one':ONE,'edge':s,'s':t+u,'p':t*u,'gram':1-X*X-Y*Y-Z*Z+2*X*Y*Z}
    out=ZERO
    for index,name in enumerate(('triv','sign')):
        comp=p[name]
        need(type(comp) is list and len(comp)==1 and type(comp[0]) is list and len(comp[0])==MULT[8][index],'component')
        v=[]
        for j,row in enumerate(comp[0]):
            g=min(d for d in MULT if j<MULT[d][index])
            v.append(sum((mon(tables,e)*a for e,a in l.sparse(row,3,g,True).items()),ZERO))
        for w,g in AS.items():
            vs=v[:MULT[g][index]]
            out+=weights[w]*bilinear(G[f'{tag}_{w}_{name}'],vs,vs)
    return mixed_sym(out)
def moving(G,p,tables):
    need(type(p) is list and len(p)==120 and all(type(e) is list and len(e)==3 and all(type(k) is int and k>=0 for k in e) and sum(e)<=7 for e in p)
         and len({tuple(e) for e in p})==120,'SX')
    v=[mon(tables,e) for e in p]
    return bilinear(G['SX'],v,v)
def mixed_norm(poly,c,b):
    need(poly.compose(X,Z,Y)==poly,'invariance')
    return norm(poly.compose(mapped(X,c),mapped(Y,b),mapped(Z,b)))
def verify(p,kern,face,c,b,bmin,N=Q(1),M=Q(734847,100000),single=False,bt=Q(1,500000),cross=None,latitude=None):
    need(Q(1,2)<c<Q(3,4) and Q(1,2)<bmin<b<1 and N>0 and M>=N and (N==1 if single else M*M>=54*N),'parameters')
    l.CAP=c
    start=time.monotonic()
    k2,k3=l.kernels(kern)
    G=grams(p)
    R=l.vector(p['r'],17);V=l.vector(p['v'],17);L=l.rational(p['u'])
    h=[Q(a,1<<192) for a in face['h']]
    l.check_face({'h':[str(x) for x in h]},face)
    eta=G['eta'][0][0];zeta=G['zeta'][0][0]
    cost=M*eta+(M*M-N)*zeta/23
    if latitude is not None:cost+=latitude[0]/276
    rv=[a-N*b0 for a,b0 in zip(R,V,strict=True)]
    e2=max(norm(l.pair(G,rv,L+276*cost,[Q(0)]*5,i)) for i in range(2))
    t=table(c,c)
    r3=22*k3+3*sym(k2+scalar(R,t[0]))+pure(G,c)+462*l.transfer(h,t)+l.slack3(G,p['base'],t)
    need(sym(r3)==r3,'PPP symmetry')
    e3=box_bound(r3,c,c,bt,True)
    tell('L',float(L),'cost',float(cost),'err2',float(e2),'PPP',float(e3))
    t=table(c,b)
    sx=moving(G,p['tensor'],t)
    eA=Q(0)
    for i in range(2):
        ra=ppq(G,c,b,i)-eta-i*scalar(V,t[0])+2*mixed_sym((1+Y)*((bmin if i else b)-Y)*sx)
        if cross is not None:ra+=cross[0]+i*cross[1]/276
        if latitude is not None:
            _,w,h0,h1=latitude
            ra+=2*mixed_sym(((h1 if i else h0)-Y)*w)/23
        ra+=simple(G,p['mixed'],t,'SA'+str(i),c,b)
        e=box_bound(ra,c,b,Q(1,10000000))
        eA=max(eA,e)
        tell('PPQ',i,float(e))
    d=Q(3,4)
    rb=pqq(G,b)-zeta+simple(G,p['mixed'],table(d,b),'SB',d,b)
    if cross is not None:rb+=cross[2]/12
    eB=box_bound(rb,d,b,Q(1,10000000))
    loss=276*e2+92*e3+276*M*eA+12*(M*M-N)*eB
    tell('PQQ',float(eB),'lower cost',float(loss),'net before quartic',float(L-loss),'sec',round(time.monotonic()-start,2))
    return L-loss
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path);ap.add_argument('job')
    ap.add_argument('cap',type=Fraction);ap.add_argument('b',type=Fraction);ap.add_argument('bmin',type=Fraction)
    ap.add_argument('--M',type=Fraction,default=Fraction(734847,100000))
    ap.add_argument('--N',type=Fraction,default=Fraction(1))
    ap.add_argument('--triple',type=Fraction,default=Fraction(1,500000))
    ap.add_argument('--single',action='store_true')
    a=ap.parse_args()
    z=r.k.payload(a.job);face=r.pack_face(a.job)
    _,K=r.fixed(z,face,Q(str(a.cap)))
    j=a.out/'low.json'
    with j.open('x') as f:json.dump(build(W/'jobs'/a.job/'out.npz'),f,separators=(',',':'));f.write('\n')
    v=verify(read(j),K,face,*[Q(str(q)) for q in (a.cap,a.b,a.bmin,a.N,a.M)],single=a.single,bt=Q(str(a.triple)))
    tell('LOWER_ONLY',float(v))
