"""Rational replay of dispersion products. Only build uses the search payload."""
from wholecheck import *
from frontcheck import chebnorm
LO=Q(406528,10**6);HI=Q(578,1000)
def productlim(lo=LO):
    return ((HI,1),(lo,-1))
def inventory(d,g):
    need(g==6,'global rank')
    inv=winv(d,g)
    inv.update({f'prod{j}_{k}':1 for j in range(2) for k in range(10)})
    return inv
def packprod(job,d,g):
    import axquad
    import numpy as np
    c,v=axquad.load(job)
    need(not c.left and c.limit in (0,2) and c.grade in (1,2) and g==c.unit and 220+d==c.count and c.tag==3,'parameters')
    need(not c.extra or c.grade==2 or abs(c.D-float(LO))<1.e-12,'bottom')
    gr=convert(job,inventory(d,g),51*c.extra)
    x=v['alpha']
    need(x.shape==(10,) and x.dtype==np.float64 and np.isfinite(x).all(),'allowance')
    alpha=[str(Fraction(float(t))) for t in x]
    w={'version':'whole-v1','degree':g,'charge':d,'lower':gr,'alpha':alpha}
    if c.grade==2:return {'version':'prod-v2','tilt':c.tilt,'target':str(Fraction(str(c.D))),'radial':w}
    return {'version':'prod-v1','radial':w}
class Prices:
    inventory=staticmethod(inventory)
    def __init__(self,p):
        need(type(p) is dict,'header')
        if p['version']=='prod-v1':
            need(set(p)=={'version','radial'},'version')
            self.target=LO
        else:
            need(set(p) in ({'version','target','radial'},{'version','target','radial','tilt'}) and p['version']=='prod-v2','extended')
            self.target=l.rational(p['target'],False)
            need(LO<=self.target<=Q(11,25),'threshold range')
        self.tilt=p.get('tilt',1)
        self.w=p['radial']
    def pair(self,i,j,G):
        return sum(s*(parts(i,9,0,1)*G[f'prod{k}_{j}'][0][0]+parts(j,9,0,1)*G[f'prod{k}_{i}'][0][0])
                   for k,(_,s) in enumerate(productlim(self.target)))
    def allowance(self,g,A,G,L):
        d=9
        T=polys(X,'T',d)
        h=(1+X)/2;w=(1-h)**3
        vec=lambda n:[comb(n,k)*h**k*(1-h)**(n-k) for k in range(n+1)]
        V=vec(g);Y=vec(9)
        H=sum(bilinear(G[f'U{j}'],V,V) for j in range(1,17))
        val=w*((24-w)*scalar(A,Y)-w*H/2-(1-w)+L/24)-G['count'][0][0]*(78*w/24-1)
        for k,(lim,s) in enumerate(productlim(self.target)):
            co=[G[f'prod{k}_{j}'][0][0] for j in range(10)]
            tell('product',k,'max coefficient',float(max(co)))
            val-=s*scalar(co,Y)*w*(lim-w*(1-w))
        if getattr(self,'joint',None) is not None:val-=self.joint.single(w)
        S=bilinear(G['S1_0'],T,T)+(1-X*X)*bilinear(G['S1_1'],T[:-1],T[:-1])
        return chebnorm(val-S,d)
def run(a):
    ctx.prec=224;ctx.threads=1
    if a.cmd=='build':
        p=packprod(a.job,a.charge,a.degree)
        import axquad
        c,_=axquad.load(a.job)
        if c.limit==2:
            import fullcross
            _,p['joint']=fullcross.principal(r.k.payload(a.job))
        with (a.out/'prod.json').open('x') as f1:json.dump(p,f1,separators=(',',':'));f1.write('\n')
        z=r.k.payload(a.job);face=r.pack_face(a.job);p=read(a.out/'prod.json')
    else:
        p=read(index(a.lower)/'prod.json');d=index(a.quartet)
        z=read(d/'Z.json');face=read(d/'face.json')
    if 'joint' in p:
        import fullcross
        if a.cmd=='build':z,_=fullcross.principal(z)
        joint=fullcross.Joint(z,p.pop('joint'))
    else:joint=None
    m=Prices(p)
    m.joint=joint
    fixed,E,beta=lower(z,face,m.w,Q(str(a.triple)),True,m)
    E+=HI*beta
    tell('prequartet products',float(E),'margin',float(m.target-E))
    if a.cmd=='build':return
    idx=read(d/'summary.json')['index']
    need(type(idx) is int and 0<=idx<=9,'index')
    dg=r.sos.read_pack(d/f'S4-{idx}.json.zst')
    r.BASIS=Q(7,8)
    _,e4=r.measure(r.assemble(fixed,dg,CAP),CAP)
    total=E+13824*e4
    need(total<m.target,('product',float(total),float(m.target)))
    tell('PASS conditional moment exclusion',float(total),'below',float(m.target),'margin',float(m.target-total),'224 bits')
    return total
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build');t.add_argument('job');t.add_argument('charge',type=int);t.add_argument('degree',type=int)
    t=sub.add_parser('replay');t.add_argument('lower');t.add_argument('quartet')
    for t in sub.choices.values():t.add_argument('--triple',type=Fraction,default=Fraction(3,100000))
    run(ap.parse_args())
