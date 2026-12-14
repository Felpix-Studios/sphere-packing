"""Exact rational rank interval signs in the two true ranges at mass 24."""
from wholecheck import *
def f(x):return x*(1-x)
def floor(x):return f(x)+f(x-Q(1,25))+f(Q(1,25))
def slope(a,b):return Q(52,25)-2*(a+b)
def inventory(d,g,grade=0,power=False):
    need(type(g) is int and 2<=g<=9,'global rank')
    inv={k:v for k,v in winv(d,g).items() if not k.startswith('S1_')}
    for r0 in (0,1):
        for k in (0,1):inv[f'RS{r0}_{k}']=max(8,3+g)+1-k
    need(type(grade) is int and grade in (0,1,2),'rank grade')
    if grade:
        need(g==6,'degree')
        inv.update({f'prod{j}_{k}':1 for j in range(2) for k in range(10)})
    if power:
        need(grade==2 and g==6,'power test')
        import powers
        inv.update({name:1 for name,_ in powers.rows(Q(33,125),Q(53,100),Q(1),1,Q(1,25))})
    inv.update(lo=1,hi=1)
    return inv
def packfront(job,d,g):
    import axquad,rankfront
    import numpy as np
    c,v=axquad.load(job)
    need(c.left and c.limit in (0,2) and (not c.extra or c.grade==2 and c.rankmode==1 and c.D==.44) and g==c.unit and 220+d==c.count and c.tag==3,'front parameters')
    limits=[str(Fraction(str(x))) for x in rankfront.ranges(c)]
    gr=convert(job,inventory(d,g,c.grade,c.powers),51*c.extra)
    x=v['alpha'];u=v['tau']
    need(x.shape==(10,) and x.dtype==np.float64 and np.isfinite(x).all(),'allowance')
    need(u.shape==() and u.dtype==np.float64 and np.isfinite(u),'count dual')
    alpha=[str(Fraction(float(t))) for t in x]
    w={'version':'whole-v1','degree':g,'charge':d,'lower':gr,'alpha':alpha}
    return {'version':('rank-v1','rank-prod-v1','rank-prod-v2')[c.grade],'tilt':c.tilt,'powers':c.powers,'limits':limits,'tau':str(Fraction(float(u))),'radial':w}
def chebnorm(e,d):
    need(e.total_degree()<=2*d<=24,'singleton degree')
    coef=[Q(0)]*(2*d+1)
    for (i,j,k),a in e.to_dict().items():
        need(j==k==0 and 0<=i<=2*d,'singleton variable')
        for z in range(i+1):coef[abs(i-2*z)]+=Q(comb(i,z),1<<i)*a
    return sum(map(abs,coef))
class Front:
    def inventory(self,d,g):return inventory(d,g,self.grade,self.power)
    def __init__(self,p):
        need(type(p) is dict and set(p)-{'tilt','powers'}=={'version','limits','tau','radial'} and p['version'] in ('rank-v1','rank-prod-v1','rank-prod-v2'),'version')
        self.tilt=p.get('tilt',1)
        self.power=p.get('powers',0)
        need(type(self.power) is int and self.power in (0,1),'powers')
        self.grade=('rank-v1','rank-prod-v1','rank-prod-v2').index(p['version'])
        need(type(p['limits']) is list and len(p['limits'])==4,'limits')
        a,b,u,v=[l.rational(t,False) for t in p['limits']]
        need(Q(33,125)<=a<b<=Q(53,100) and 0<u<v<1,'two ranges')
        need((1-u)**3<=1-b and (1-v)**3>=min(Q(437,1000),b-Q(1,25)),'coverage')
        self.lim=a,b,u,v
        self.tau=l.rational(p['tau'])
        self.target=Q(11,25) if self.grade==2 else floor(a)
        self.lo=Q(11,25) if self.grade==2 else Q(406528,10**6)
        self.slope=0 if self.grade==2 else slope(a,b)
        need(floor(b)==floor(a)+slope(a,b)*(b-a),'chord')
        self.w=p['radial']
        need(self.grade==2 or self.w['lower']['v']==[],'no price')
    def pair(self,i,j,G):
        if not self.grade:return Q(0)
        import prodcheck
        return sum(s*(parts(i,9,0,1)*G[f"prod{k}_{j}"][0][0]+parts(j,9,0,1)*G[f"prod{k}_{i}"][0][0]) for k,(_,s) in enumerate(prodcheck.productlim(self.lo)))
    def allowance(self,g,A,G,L):
        a,b,u,v=self.lim
        d=max(8,3+g)
        T=polys(X,'T',d)
        err=[]
        for r0,h in enumerate([(1+X)*u/2,v+(1-v)*(1+X)/2]):
            w=(1-h)**3
            vec=lambda n:[comb(n,k)*h**k*(1-h)**(n-k) for k in range(n+1)]
            V=vec(g)
            H=sum(bilinear(G[f'U{j}'],V,V) for j in range(1,17))
            D=r0*w
            val=w*((24-w)*scalar(A,vec(9))-w*H/2-(1-w)+L/24)+self.slope*(D-a*w/24)
            val-=self.tau*(1-r0-w)
            for name,term in [('count',78*w/24-1),('lo',D-a*w/24),('hi',b*w/24-D)]:val-=G[name][0][0]*term
            if self.grade:
                from prodcheck import productlim
                for k,(lim,s) in enumerate(productlim(self.lo)):
                    co=[G[f'prod{k}_{j}'][0][0] for j in range(10)]
                    val-=s*scalar(co,vec(9))*w*(lim-w*(1-w))
            if self.power:
                import powers
                for name,z in powers.rows(a,b,w,1-r0,Q(1,25)):
                    val-=G[name][0][0]*z
            if getattr(self,'joint',None) is not None:val-=self.joint.single(w)
            S=bilinear(G[f'RS{r0}_0'],T,T)+(1-X*X)*bilinear(G[f'RS{r0}_1'],T[:-1],T[:-1])
            err.append(chebnorm(val-S,d))
        tell('singleton errors',*map(float,err),'tau',float(self.tau),'lo/hi',float(G['lo'][0][0]),float(G['hi'][0][0]))
        return (24*err[0]+54*err[1])/78
def run(a):
    ctx.prec=224;ctx.threads=1
    if a.cmd=='build':
        p=packfront(a.job,a.charge,a.degree)
        import axquad
        c,_=axquad.load(a.job)
        if c.limit==2:
            import fullcross
            _,p['joint']=fullcross.principal(r.k.payload(a.job))
        with (a.out/'rank.json').open('x') as f1:json.dump(p,f1,separators=(',',':'));f1.write('\n')
        z=r.k.payload(a.job);face=r.pack_face(a.job);p=read(a.out/'rank.json')
    else:
        p=read(index(a.lower)/'rank.json');d=index(a.quartet)
        z=read(d/'Z.json');face=read(d/'face.json')
    if 'joint' in p:
        import fullcross
        if a.cmd=='build':z,_=fullcross.principal(z)
        joint=fullcross.Joint(z,p.pop('joint'))
    else:joint=None
    m=Front(p)
    tell('front',*m.lim,'threshold',float(m.target))
    m.joint=joint
    fixed,E,beta=lower(z,face,m.w,Q(str(a.triple)),True,m)
    E+=Q(578,1000)*beta
    tell('prequartet corrected',float(E),'margin',float(m.target-E))
    if a.cmd=='build':return
    idx=read(d/'summary.json')['index']
    need(type(idx) is int and 0<=idx<=9,'index')
    dg=r.sos.read_pack(d/f'S4-{idx}.json.zst')
    r.BASIS=Q(7,8)
    _,e4=r.measure(r.assemble(fixed,dg,CAP),CAP)
    total=E+13824*e4
    need(total<m.target,('rank',float(total),float(m.target)))
    tell('PASS fixed-rank exclusion',*m.lim[:2],float(total),'below',float(m.target),'margin',float(m.target-total),'224 bits')
    return m.lim[:2]
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build');t.add_argument('job');t.add_argument('charge',type=int);t.add_argument('degree',type=int)
    t=sub.add_parser('replay');t.add_argument('lower');t.add_argument('quartet')
    for t in sub.choices.values():t.add_argument('--triple',type=Fraction,default=Fraction(3,100000))
    run(ap.parse_args())
