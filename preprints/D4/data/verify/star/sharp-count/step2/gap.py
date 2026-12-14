"""Use the actual gap pole, before normalization, as a single weighted mark."""
from axverify import *
from audit_marked import neg
SMALL=Q(49,20000)
AMP=Q(5,16)
NET=Q(6668,100000)
PRICE=-Q(72149,1000000)
B=Q(70717,100000)
B1=Q(62036,100000)
RIM=Q(68,25)
Q0=Q(2,25)
TOP=Q(9,100)
C=Q(50017,25000)
BOTTOM=Q(52,25)

def pole(a=AMP,c=C,r=RIM,L=NET,V=PRICE):
    need(type(a) is Q and 0<a<=1 and 2<c<BOTTOM<=r<rlo,'original mark')
    need(radius(1-SMALL)<c and c<=4*Q(50641,100000),'P cap')
    need(s(c,r)<B+(B1-B)*a,'mixed cap')
    lower=L+(1-a*a)*V
    need(V<0 and lower>9*(c-2)/4,'one pole')
    return lower-9*(c-2)/4

def large(x):
    n=Q(1) if x>=Q0 else cbrtlo((x/Q0)**2)
    H=radius(1-x)-2
    need(0<=n<=1 and H<=4*Q(50641,100000)-2,'bounds')
    margin=NET+(1-n)*PRICE-Q(9,4)*H
    need(margin>0,'simultaneous')
    return margin

def check(a,z,q,c,b,b1,L,V):
    need((a,z,q,c,b,b1)==(Q(107,2500),TOP,Q0,Q(50641,100000),B,B1),'first certificate')
    need(L>NET and V>PRICE and SMALL<Q0<TOP,'prices')
    need(2*RIM>0 and rlo*rlo<8<rhi*rhi,'radial scale')
    gap=pole()
    # Minimum of a concave lower bound minus a convex upper bound, on two pieces.
    margins=[large(t) for t in [SMALL,Q0,TOP]]
    tell('PASS gap mark',str(AMP),'first margin',float(gap),'other margins',*map(float,margins))

def controls():
    tests=[dict(a=Q(31,100)),dict(a=Q(1,3)),dict(a=.3125),dict(a=True),dict(c=Q(200067,100000)),dict(r=Q(2721,1000)),dict(L=Q(666,10000)),dict(V=-Q(723,10000))]
    need(sum(neg(lambda:pole(**item)) for item in tests)==len(tests),'controls')
    tell('PASS',len(tests),'original pole controls')

def run():
    ctx.threads=1;ctx.prec=224
    controls()
    need(verify(W/'jobs/s2axp1/interval.json',extra=check)==(Q(107,2500),TOP),'top')
    tell('PASS original pole [52/25,68/25], L24 from 0 through 9/100 at 224 bits')
if __name__=='__main__':run()
