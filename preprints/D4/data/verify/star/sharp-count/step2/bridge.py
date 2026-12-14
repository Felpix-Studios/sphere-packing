"""The two marked signs on original radii, with the full uniform mass allowance."""
import gap
from crossverify import *
from repair import complete
from audit_marked import neg
EPS=Q(1,100000)
END=Q(1,5)
def coverage(U,q,c,L,V,eps=EPS):
    # Origin of the closed piece, saturation breakpoint, and end.
    lo,hi=U
    need(type(eps) is Q and 0<=eps<=EPS and gap.SMALL<=lo<hi<=END and eps<lo,'marked range')
    need(radius(1-hi)<=4*c and 0<q<1 and V<0,'angular inputs')
    knots=sorted({lo,hi}|({q+eps} if lo<q+eps<hi else set()))
    margins=[]
    for d in knots:
        n=Q(1) if d-eps>=q else cbrtlo(((d-eps)/q)**2)
        H=radius(1-d)-2
        need(0<=n<=1 and 0<H<=4*c-2,'mark endpoint')
        margins.append(L+(1-n)*V-Q(9,4)*H)
    need(len(knots) in (2,3) and min(margins)>0,'concavity endpoints')
    tell('PASS concavity',lo,hi,'knots',*knots,'margins',*map(float,margins))
    return margins
def price(j,save=None):
    need(type(j) is int and j in (0,1),'index')
    if not j:
        meta=read(index('s2axp1')/'interval.json')
        need(meta['format']=='d4-marked-v1' and (meta['lower'],meta['quartet'],meta['index'])==('s2al4','s2aq4',3),'A')
        c,q,b,b1=Q(50641,100000),gap.Q0,gap.B,gap.B1
        lower,upper,V,L=gap.SMALL,gap.TOP,gap.PRICE,gap.NET
    else:
        meta=read(index('s2cp3')/'split.json')
        need(meta['format']=='splitAX1' and (meta['lower'],meta['quartet'],meta['index'])==('s2cl3','s2cq3',3),'B')
        c,q,b,b1=Q(514846,10**6),END,Q(70741,100000),Q(59407,100000)
        lower,upper,V,L=gap.TOP,END,-Q(155143,10**6),Q(13559,10**5)
    need(type(meta['index']) is int and [l.rational(meta[k],False) for k in ['c','q','b','bmin']]==[c,q,b,b1],'parameters')
    need(radius(1-upper)<=envelope(q,c,b,b1),'angular coverage')
    low=index(meta['lower']);four=index(meta['quartet'])
    doc=read(low/'low.json');g=read(four/'Z.json');face=read(four/'face.json')
    raw,kern=r.fixed(g,face,c)
    ext=crosslower.additions(g,read(low/'extras.json')) if j else None
    net=lo.verify(doc,kern,face,c,b,b1,cross=ext)
    v=verify_price(doc,c,meta['v'])
    e=complete(raw,r.sos.read_pack(four/'S4-3.json.zst'),c,save)
    need(net-10626*e>L and v>V,'rounded prices')
    tell('PASS marked prices',j,'net',float(net-10626*e),'price',float(v))
    if not j:
        need(gap.pole()>Q(46,10**6),'one gap pole')
        tell('PASS 5/16 actual gap pole, D=0 to',gap.SMALL,'margin',float(gap.pole()))
    coverage((lower,upper),q,c,L,V)
    return [c,q,b,b1,net,e,v]
def controls():
    gap.controls()
    bad=0
    for v in [True,1.1,-1,0,2]:bad+=neg(lambda:price(v+5 if type(v) is int else v))
    for d in [gap.SMALL-Q(1,10**6),gap.TOP,END]:bad+=neg(lambda:coverage((d,gap.TOP),gap.Q0,Q(50641,100000),gap.NET,gap.PRICE))
    bad+=neg(lambda:coverage((gap.SMALL,gap.TOP),gap.Q0,Q(50641,100000),gap.NET-Q(1,1000),gap.PRICE))
    bad+=neg(lambda:coverage((gap.SMALL,gap.TOP),gap.Q0,Q(50641,100000),gap.NET,gap.PRICE,2*EPS))
    need(bad==10,'marked controls')
    tell('PASS 10 marked boundary and input rejections')
def check(out):
    ctx.prec=224;ctx.threads=1
    controls()
    A=price(0,out/'marked-0.txt')
    B=price(1,out/'marked-1.txt')
    tell('PASS closed pole range, B>=24-1/100000 implies L24>1/5 at original radii')
    return A,B
if __name__=='__main__':check(Path(sys.argv[1]))
