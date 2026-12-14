"""Exact angular level-two pair kernel in dimension four, d1=14, d2=16."""
from pathlib import Path
from flint import fmpz_mpoly_ctx, fmpq, fmpz
import argparse,itertools,json,hashlib,math,time,subprocess,sys
from functools import lru_cache
A=Path(__file__).resolve().parent
W=A.parent
PS=A.parents[2]/'d4-optimality-proof/marchal-cells/cpp/b24/zonal/build/ps14'
C=fmpz_mpoly_ctx.get(tuple('abcdef'))
X=C.gens()
ONE=C.constant(1)
ZERO=C.constant(0)
ZH=192
def tell(*args):print(*args,flush=True)
def need(ok,msg):
    if not ok:raise ValueError(msg)
def unique(items):
    d=dict(items);need(len(d)==len(items),'duplicate key');return d
def read(path):
    return json.loads(Path(path).read_text(),object_pairs_hook=unique)
def layout():
    rows={}
    for l in range(15):
        for m in range(min(l,14-l)+1):
            keys=[k for k in range(l-m+1) if (m+k)%2==0]
            if not keys:continue
            entries=[(j,k) for j in range(1+(16-l-m)//2) for k in keys]
            rows[f'Z{l}_{m}']=(l,m,keys,entries)
    need(len(rows)==60,'zonal inventory')
    return rows
def ps():
    stamp=hashlib.sha256()
    D=1;data={}
    for name,(l,m,ks,_) in layout().items():
        for i in ks:
            for j in ks:
                if i<j:continue
                f=PS/f'P_{l}_{m}_{i}_{j}.txt'
                raw=f.read_bytes()
                stamp.update(f.name.encode()+b'\x00'+raw)
                lines=raw.decode('ascii').splitlines()
                need(raw.endswith(b'\n') and lines[-1]=='# end '+str(len(lines)-1),'P file')
                entries={}
                for line in lines[:-1]:
                    a,b,c,d,v=line.split()
                    e=tuple(map(int,(a,b,c,d)));a,b,c,d=e
                    h=(l-i-a-c,m+i-b-d,l-j-a-b,m+j-c-d)
                    need(min(e)>=0 and e not in entries and all(x>=0 and x%2==0 for x in h),'P indices')
                    val=fmpq(v.replace('//','/'))
                    need(val!=0,'unexpected zero entry')
                    D=math.lcm(D,int(val.q))
                    entries[e]=(tuple(x//2 for x in h),val)
                data[name,i,j]=entries
    need(len(data)==490,'P count')
    return D,data,stamp.hexdigest()
def sympack(a,shift):
    # An exact dyadic average of both orientations of the computed float matrix.
    n=len(a)
    def z(v):
        u,d=float(v).as_integer_ratio()
        q,r=divmod(u<<shift,d)
        need(r==0,'dyadic precision')
        return q
    t=[]
    for i in range(n):
        for j in range(i+1):
            q,r=divmod(z(a[i,j])+z(a[j,i]),2)
            need(r==0,'dyadic average')
            t.append(q)
    return t
def unpack(t,n):
    need(type(t) is list and len(t)==n*(n+1)//2 and all(type(v) is int and v.bit_length()<=420 for v in t),'Gram')
    return [[t[max(i,j)*(max(i,j)+1)//2+min(i,j)] for j in range(n)] for i in range(n)]
def check_grams(grams):
    need(set(grams)==set(layout()),'Gram inventory')
    inputs=['v1','1','2','0',str(len(grams))]
    H={}
    for key,(_,_,_,L) in layout().items():
        H[key]=unpack(grams[key],len(L))
        inputs+= [str(len(L)),'1','0',*map(str,grams[key])]
    p=subprocess.run([A/'cheb'],input=' '.join(inputs),text=True,capture_output=True)
    need(p.returncode==0 and not p.stderr and p.stdout.split()==['POLY','1','0','1','0','1','0','END_POLY','PASS','1','60','224'],'Z PSD '+p.stderr)
    return H
def payload(job):
    import numpy as np
    with np.load(W/'jobs'/job/'out.npz',allow_pickle=False) as o:
        z={k:sympack(o[k],ZH) for k in o.files if k.startswith('Z')}
    return dict(kind='K4-degree16-v1',shift=ZH,grams=z)
def hadamard(p,i,j):
    # Send variables (x_i,x_j) to (x_i+x_j,x_i-x_j).
    @lru_cache(None)
    def row(a,b):
        arr=[0]*(a+b+1)
        for v in range(a+1):
            for w in range(b+1):arr[v+w]+=(-1)**w*math.comb(a,v)*math.comb(b,w)
        return [(a+b-u,u,s) for u,s in enumerate(arr) if s]
    values={}
    for key,q in p.to_dict().items():
        k=list(map(int,key))
        for m,n,x in row(k[i],k[j]):
            k[i]=m;k[j]=n
            a=tuple(k)
            values[a]=values.get(a,0)+x*q
    return C.from_dict(values)
def angular(data):
    start=time.monotonic()
    need(set(data)=={'kind','shift','grams'} and data['kind']=='K4-degree16-v1' and type(data['shift']) is int and data['shift']==ZH,'Z schema')
    H=check_grams(data['grams'])
    den,source,stamp=ps()
    tell('Z PSD 60 at 224 bits. P inventory',len(source),stamp,'LCM',den)
    u,v,s1,s2,s3,s4=X
    P=(2*(1+u),2*(1-u),2*(1+v),2*(1-v))
    @lru_cache(None)
    def norms(h):
        return (P[0]**h[0])*(P[1]**h[1])*(P[2]**h[2])*(P[3]**h[3])
    T=C.constant(0)
    for name,(l,m,ks,L) in layout().items():
        G=H[name]
        for i in ks:
            for j in ks:
                if i<j:continue
                raw={}
                for e,(h,c) in source[name,i,j].items():
                    a=int(c.p)*(den//int(c.q))
                    for b,val in norms(h).to_dict().items():
                        raw[(int(b[0]),int(b[1]),*e)]=val*a
                U=C.from_dict(raw)
                Y=C.from_dict({(a,b,0,0,0,0):G[r][k] for r,(a,ip) in enumerate(L) if ip==i for k,(b,jp) in enumerate(L) if jp==j})
                Z=Y*U
                T+=Z
                if i!=j:T+=Z.compose(v,u,s1,s3,s2,s4)
    need(T.total_degree()<=16,'cross degree')
    tell('Walsh input',len(T),'seconds',round(time.monotonic()-start,2))
    # S=(a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d)
    for r,k in ((2,3),(4,5),(2,4),(3,5)):T=hadamard(T,r,k)
    # The two butterflies give rows (++ ++), (+- +-), (++ --), (+- -+).
    # Transpose the 2 by 2 cross table to put S21 before S12.
    T=T.compose(u,v,s1,s3,s2,s4)
    need(T.total_degree()<=16 and T==T.compose(v,u,s1,s3,s2,s4) and T==T.compose(u,v,s3,s4,s1,s2) and T==T.compose(u,v,s2,s1,s4,s3),'kernel symmetry')
    tell('pair kernel',len(T),'seconds',round(time.monotonic()-start,2))
    return T,den<<ZH
def expand(T):
    a,b,c,d,e,f=X
    K2=T.compose(a,a,ONE,a,a,ONE)
    R=T.compose(a,b,ONE,b,a,c)
    K3=2*(R+R.compose(a,c,b,d,e,f)+R.compose(b,c,a,d,e,f))
    K4=2*(T.compose(a,f,b,c,d,e)+T.compose(b,e,a,c,d,f)+T.compose(c,d,a,b,e,f))
    for u,n in [(K2,1),(K3,3),(K4,6)]:
        need(u.total_degree()<=16 and all(i==0 for i in u.degrees()[n:]),'joint degree')
    return K2,K3,K4
def k23(K2,K3,D):
    return {k:[[*map(int,t[:d]),str(fmpq(v,D))] for t,v in x.to_dict().items()] for k,x,d in [('K2',K2,1),('K3',K3,3)]}
def evaluate(K,D,vals):
    from flint import fmpq_mpoly_ctx
    Kq=fmpq_mpoly_ctx.get(tuple('abcdef')).from_dict(K.to_dict())
    return Kq(*[fmpq(v) for v in vals],*([fmpq(0)]*(6-len(vals))))/D
def controls(job,ks,D):
    import numpy as np
    sys.path.insert(0,str(W/'faces'))
    from faces import las
    mats=las.rows4.Model(14,16,las.PS14,maxi=2)
    mats.reference=True
    rng=np.random.default_rng(241216)
    with np.load(W/'jobs'/job/'out.npz') as source:
        for q,K in enumerate(ks,2):
            n=q*(q-1)//2
            y=rng.integers(-15,9,size=(12,n));y[0]=0;y[1,:]=8
            if q==4:y[2]=[8,-8,0,0,-8,8]
            B=mats.matrices(q,y/16.)
            F=np.zeros(len(y))
            for block,v in zip(mats.blocks,B,strict=True):
                i=block['byi'][2][0]
                if len(i):
                    name='Z%d_%d'%block['lam']
                    F+=np.einsum('ijk,jk->i',v[:,i][:,:,i],source[name])
            ref=np.array([float(evaluate(K,D,[fmpq(int(i),16) for i in u])) for u in y])
            err=(abs(ref-F)/(1+abs(ref))).max()
            tell('control',q,len(K),err)
            need(err<1e-9,'cross expansion disagreement')
def main(cfg):
    if cfg.job:
        p=cfg.out/'Z.json'
        p.write_text(json.dumps(payload(cfg.job),separators=(',',':'))+'\n')
    else:p=cfg.payload
    T,D=angular(read(p))
    ks=expand(T)
    (cfg.out/'K23.json').write_text(json.dumps(k23(*ks[:2],D),separators=(',',':'))+'\n')
    if cfg.job:controls(cfg.job,ks,D)
    tell('PASS_ZONAL_EXPANSION 224',*[len(x) for x in ks])
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('out',type=Path)
    g=a.add_mutually_exclusive_group(required=True)
    g.add_argument('--job');g.add_argument('--payload',type=Path)
    main(a.parse_args())
