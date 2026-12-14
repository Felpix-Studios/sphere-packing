"""Fixed-population loss certificates with exact Bernoulli label interpolation."""
from axlower import *
import math,argparse,re
from flint import ctx
from axverify import rlo,rhi
from splitax import index
BITS=((0,0,0),(1,0,0),(0,1,1),(1,1,1))
def inventory():
    d={str(j)+n:v for j in (0,3) for n,v in l.SIZES.items() if n.startswith('S3_')}
    d.update({f'U{i}':2 for i in range(1,17)})
    for i in range(9):
        for k in range(2):d[f'F{k}_{i}']=(9-i)*2
    for tag in ('SL1','SL2'):
        for w,g in AS.items():
            for rep,m in zip(('triv','sign'),MULT[g],strict=True):d[f'{tag}_{w}_{rep}']=m
    for h in range(3):
        for g in (0,1):
            d[f'price{h}_{g}']=8-g
            for j in range(3):d[f'S2_{h}_{j}_{g}']=9-g
    return d
def convert(job,inv=None,nv=17):
    import four_mix as fm
    import numpy as np
    if inv is None:inv=inventory()
    def exact(x):return str(Fraction(float(x)))
    def basis(G):
        b=fm.Y.SymBasis(G,8)
        return {name:[[[[*b.mons[j],exact(t)] for j,t in zip(ids,rows[a],strict=True) if t]
                       for _,ids,rows in b.elems[name]] for a in range(d)] for name,d in b.dims.items()}
    p={'version':'Bern16-1','shift':SHIFT,'gram':{}}
    with np.load(index(job)/'out.npz',allow_pickle=False) as f:
        need(len(f.files)==len(set(f.files)),'keys')
        for k,n in inv.items():
            v=f[k]
            need(v.shape==(n,n) and v.dtype==np.float64 and np.isfinite(v).all(),'data '+k)
            p['gram'][k]=sympack(v,SHIFT)
        for k,n in [('r',51),('v',nv)]:
            need(f[k].shape==(n,) and f[k].dtype==np.float64 and np.isfinite(f[k]).all(),k)
            p[k]=[exact(x) for x in f[k]]
        need(f['u'].shape==(),'objective')
        p['u']=exact(f['u'].item())
    g=fm.Y.s3_group();gx,_=fm.Y.point_stabilizer_s3(g,0)
    p.update(base=basis(g),mixed=basis(gx))
    return p
def checkgrams(p,inv=None):
    need(type(p) is dict and set(p)=={'version','shift','gram','r','v','u','base','mixed'}
         and p['version']=='Bern16-1' and type(p['shift']) is int and p['shift']==SHIFT,'schema')
    if inv is None:inv=inventory()
    G=p['gram']
    need(type(G) is dict and set(G)==set(inv),'inventory')
    inputs=['v1','1','2','0',str(len(G))]
    out={}
    for name,n in inv.items():
        m=unpack(G[name],n)
        inputs += [str(n),'1','0',*map(str,G[name])]
        out[name]=[[Q(x,1<<SHIFT) for x in v] for v in m]
    a=subprocess.run([r.sos.A/'cheb'],input=' '.join(inputs),text=True,capture_output=True)
    need(a.returncode==0 and not a.stderr and a.stdout.split()==['POLY','1','0','1','0','1','0','END_POLY','PASS','1',str(len(G)),'224'],'lower PSD '+a.stderr)
    tell('Bernoulli Gram checks',len(G),'positive definite at 224 bits')
    return out
def pair(G,c,cc,n,L,R,h,j):
    a,b=[-1,*cc][h:h+2]
    t=(a+b+(b-a)*X)/2
    U=polys(X,'T',8)
    def sos(key,d):
        V=U[:d+1]
        return bilinear(G[key+'0'],V,V)+(1-X*X)*bilinear(G[key+'1'],V[:-1],V[:-1])
    M=scalar(R[j*17:(j+1)*17],polys(unit(t,c),'T',16))
    return M+Q(j,n-1)-L/math.comb(n,2)-sos(f'S2_{h}_{j}_',8)-(cc[j]-t)*sos(f'price{h}_',7)
def angular(G,bits,c,n):
    total=ZERO
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        t,x,y=TRIPLE[i],TRIPLE[k],TRIPLE[j]
        z,v,w=bits[i],bits[j],bits[k]
        V=polys(unit(x,c),'P',8);W0=polys(unit(y,c),'P',8)
        for g,a in enumerate(polar(t,x,y)):
            m=9-g;F=G[f'F{z}_{g}']
            def piece(r,s):return [row[s*m:(s+1)*m] for row in F[r*m:(r+1)*m]]
            total+=(n-2)*a*bilinear(piece(v,w),V[:m],W0[:m])
            total+=((1-x*x)**g*bilinear(piece(v,v),V[:m],V[:m])+(1-y*y)**g*bilinear(piece(w,w),W0[:m],W0[:m]))/2
        P=polys(t,'U',16)
        for g in range(1,17):
            B=G['U'+str(g)]
            total+=B[v][w]*P[g]/(g+1)+(B[v][v]+B[w][w])/(2*(n-1))
    return total
def proof(p,kern,face,n,C,budget,bt):
    need(type(n) is int and 24<=n<=27 and Q(2)<C<rlo and 0<budget<5 and 0<bt<Q(1,2),'inputs')
    start=time.monotonic()
    delta=1-((rhi-C)/(rlo-2))**3
    S=budget/delta
    need(0<S<n,'loss target')
    c=1-2/(C*C);cc=[Q(1,2),C/4,c]
    l.CAP=c
    k2,k3=l.kernels(kern);G=checkgrams(p)
    R=l.vector(p['r'],51);V=l.vector(p['v'],17);L=l.rational(p['u'])
    h=[Q(a,1<<192) for a in face['h']]
    l.check_face({'h':[str(x) for x in h]},face)
    e2=max(norm(pair(G,c,cc,n,L,R,i,j)) for i in range(3) for j in range(3))
    tell('label budget',float(S),'proposed',float(L),'raw loss',float(L*delta),'pair error',float(e2))
    t=table(c,c);e3=Q(0)
    pure=(n-2)*k3+3*sym(k2)+(n-2)*(n-3)*l.transfer(h,t)
    for j,bits in enumerate(BITS):
        pp=pure+angular(G,bits,c,n)
        for bit,T in zip(bits,t,strict=True):
            b=sum(bits)-bit
            pp+=scalar(R[17*b:17*(b+1)],T)+((n-2)*bit+b-S)*scalar(V,T)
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
    n=a.n;C=Q(str(a.C));c=1-2/(C*C);budget=Q(str(a.budget))
    if a.cmd=='build':
        with (a.out/'loss.json').open('x') as f:json.dump(convert(a.job),f,separators=(',',':'));f.write('\n')
        z=r.k.payload(a.job);face=r.pack_face(a.job)
        p=read(a.out/'loss.json')
    else:
        p=read(index(a.lower)/'loss.json');d=index(a.quartet)
        z=read(d/'Z.json');face=read(d/'face.json')
    raw,kern=r.fixed(z,face,c)
    lower,dlt=proof(p,kern,face,n,C,budget,Q(str(a.triple)))
    if a.cmd=='build':return
    idx=read(d/'summary.json')['index']
    need(type(idx) is int and 0<=idx<=9,'index')
    dg=r.sos.read_pack(d/f'S4-{idx}.json.zst')
    _,e4=r.measure(r.assemble(raw,dg,c),c)
    gap=dlt*(lower-math.comb(n,4)*e4)-budget
    need(gap>0,('budget margin',float(gap)))
    tell('PASS Bernoulli loss exclusion',n,C,budget,'margin',float(gap),'224 bits')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build');t.add_argument('job')
    t=sub.add_parser('replay');t.add_argument('lower');t.add_argument('quartet')
    for t in sub.choices.values():
        t.add_argument('n',type=int);t.add_argument('C',type=Fraction);t.add_argument('budget',type=Fraction)
        t.add_argument('--triple',type=Fraction,default=Fraction(1,2000))
    run(ap.parse_args())
