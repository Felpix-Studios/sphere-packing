"""Replay coupled singleton and pair inequalities with a cap on the largest omitted mass."""
from splitax import *
import crosslower
def envelope24(q,c,b,b1,one):
    need(rlo**2<8<rhi**2 and 0<q<1 and Q(1,2)<c<=Q(11,20),'cap')
    C=4*c
    need(Q(1,2)<b1<b<1 and (one or s(C,rhi)<=b) and s(C,radius(q))<=b1,'radii')
    if c<=Q(259,500):
        need(C==envelope(q,c,max(b,Q(74,100)) if one else b,b1),'projection')
    else:
        # Use only the cited Tammes-10 lower barrier 2/5 on S^2, memo 24.
        need(c*c<Q(1,2) and (4*c-1)/3<=Q(2,5),'Tammes cutoff')
        tell('Projected degree nine by Tammes-10, projected cosine at most',(4*c-1)/3)
    return C
def checkjoint(path,lat=False):
    m=read(path)
    keys=['start','end','maximum','q','c','b','bmin','N','M','triple']
    need(type(m) is dict and set(m)=={'format','lower','quartet','mode','index','v',*keys} and m['format']=='splitAX1','manifest')
    need(m['mode'] in ['large','small'] and type(m['index']) is int and 0<=m['index']<=9,'branch')
    one=m['mode']=='large'
    a,z,maximum,q,c,b,b1,N,M,bt=(l.rational(m[k],False) for k in keys)
    need(0<a<z<1 and 0<maximum<1 and 0<q<1 and N>=1 and M>=N and 0<bt<1,'input')
    C=envelope24(q,c,b,b1,one)
    need(radius(1-z)<=C,'cap coverage')
    if one:need(N==1 and q==maximum and m['v']==[],'pole')
    else:need(M*M>=54*N,'Cauchy')
    four=index(m['quartet']);low=index(m['lower'])
    p=read(low/'low.json')
    face=read(four/'face.json');gram=read(four/'Z.json')
    raw,kern=r.fixed(gram,face,c)
    ext=crosslower.additions(gram,read(low/'extras.json'))
    cost=None
    if lat:
        import latitude
        cost=latitude.price(read(low/'latitude.json'),c,b,q,N,M,one)
    net=lo.verify(p,kern,face,c,b,b1,N,M,single=one,bt=bt,cross=ext,latitude=cost)
    price=Q(0) if one else verify_price(p,c,m['v'])
    dg=r.sos.read_pack(four/f"S4-{m['index']}.json.zst")
    P=r.assemble(raw,dg,c)
    _,e4=r.measure(P,c)
    gap=split_bounds(a,z,maximum,q,N,net-10626*e4,price,one,credit=(cost[0],C-2) if lat else None)
    tell('PASS cross AX16 branch 224 bits',m['mode'],a,z,'margin',float(gap))
    return m['mode'],a,z,maximum
def universal(t):
    mode,a,z,m=t
    need(mode=='small' and m>=z,'partial branch')
    return a,z
if __name__=='__main__':
    ctx.threads=1;ctx.prec=224
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build')
    t.add_argument('lower');t.add_argument('quartet');t.add_argument('mode',choices=['large','small'])
    for k in ['start','end','maximum','q','b','bmin','N','M']:t.add_argument(k,type=F)
    t.add_argument('--triple',type=F,default=F(1,500000))
    t=sub.add_parser('replay');t.add_argument('path',type=Path)
    for t in sub.choices.values():t.add_argument('--latitude',action='store_true')
    a=ap.parse_args()
    x=checkjoint(proposal(a) if a.cmd=='build' else a.path,lat=a.latitude)
    if x[0]=='small' and x[3]>=x[2]:tell('PASS complete interval',*universal(x))
