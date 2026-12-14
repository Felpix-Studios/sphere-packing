"""A split by the largest omitted weight. Both branches allow ties."""
from axverify import *
import re
def index(j):
    need(type(j) is str and re.fullmatch(r's2[a-z0-9]{1,20}',j),'job path')
    return W/'jobs'/j
def proposal(a):
    p=read(index(a.lower)/'low.json')
    cfg=read(index(a.quartet)/'summary.json')
    c=Q(cfg['cap'])
    vec=[] if a.mode=='large' else minorant(p,c)
    d={'format':'splitAX1','c':str(c),'index':cfg['index'],'v':vec}
    for k in ['lower','quartet','mode','start','end','maximum','q','b','bmin','N','M','triple']:d[k]=str(getattr(a,k))
    f=a.out/'split.json'
    with f.open('x') as s:json.dump(d,s,separators=(',',':'));s.write('\n')
    return f
def phi(x,q):return Q(1) if x>=q else cbrtlo((x/q)**2)
def attainable(D,a,q):
    # Concave saturating mark-square function. Concentrate residual weights at a.
    k=int((D/a).p)//int((D/a).q)
    t=D-k*a
    need(0<=t<a,'mass remainder')
    return k*phi(a,q)+phi(t,q)
def split_bounds(low,hi,maximum,q,N,net,v,one,credit=None):
    need(0<low<hi<1 and 0<maximum<1 and 0<q<1 and N>=1,'radii')
    pieces=300
    gap=None
    for j in range(pieces):
        d=low+(hi-low)*j/pieces;u=low+(hi-low)*(j+1)/pieces
        n=Q(1) if one else min(N,attainable(d,maximum,q))
        lb=net+(N-n)*min(Q(0),v)
        exposed=radius(1-u)-2
        if credit is not None:
            cost,width=credit
            need(0<exposed<=width and cost>=0,'latitude budget')
            lb+=cost*(width-exposed)/width
        ub=Q(9,4)*exposed
        need(lb>ub,('gap',j,float(d),float(lb),float(ub)))
        if gap is None or lb-ub<gap:gap=lb-ub
    tell('single' if one else 'distributed','max split',maximum,'subdivisions',pieces,'minimum',float(gap))
    return gap
def check(path):
    m=read(path)
    keys=['start','end','maximum','q','c','b','bmin','N','M','triple']
    need(type(m) is dict and set(m)=={'format','lower','quartet','mode','index','v',*keys} and m['format']=='splitAX1','manifest')
    need(m['mode'] in ['large','small'] and type(m['index']) is int and 0<=m['index']<=9,'branch')
    one=m['mode']=='large'
    a,z,maximum,q,c,b,b1,N,M,bt=(l.rational(m[k],False) for k in keys)
    need(0<a<z<1 and 0<maximum<1 and 0<q<1 and N>=1 and M>=N and 0<bt<1,'input')
    C=envelope(q,c,max(b,Q(74,100)) if one else b,b1)
    need(radius(1-z)<=C and Q(1,2)<b1<b<1,'radius')
    if one:
        need(N==1 and q==maximum and m['v']==[],'one pole')
    else:
        need(M*M>=54*N,'Cauchy constants')
    four=index(m['quartet'])
    p=read(index(m['lower'])/'low.json')
    face=read(four/'face.json')
    raw,kern=r.fixed(read(four/'Z.json'),face,c)
    net=lo.verify(p,kern,face,c,b,b1,N,M,single=one,bt=bt)
    price=Q(0) if one else verify_price(p,c,m['v'])
    dg=r.sos.read_pack(four/f"S4-{m['index']}.json.zst")
    P=r.assemble(raw,dg,c)
    _,e4=r.measure(P,c)
    gap=split_bounds(a,z,maximum,q,N,net-10626*e4,price,one)
    tell('PASS AX16 split branch 224 bits',m['mode'],a,z,'margin',float(gap))
    return m['mode'],a,z,maximum
def join(left,right):
    need(left[0]=='small' and right[0]=='large' and left[1:]==right[1:],'unmatched split')
    tell('PASS AX16 both branches',*left[1:])
    return left[1:3]
if __name__=='__main__':
    ctx.threads=1;ctx.prec=224
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build')
    t.add_argument('lower');t.add_argument('quartet');t.add_argument('mode',choices=['large','small'])
    for k in ['start','end','maximum','q','b','bmin','N','M']:t.add_argument(k,type=F)
    t.add_argument('--triple',type=F,default=F(1,500000))
    t=sub.add_parser('replay')
    t.add_argument('small',type=Path);t.add_argument('large',type=Path)
    a=ap.parse_args()
    if a.cmd=='build':check(proposal(a))
    else:join(check(a.small),check(a.large))
