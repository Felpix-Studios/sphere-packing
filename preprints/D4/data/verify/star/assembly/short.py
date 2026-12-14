"""Directed rational checks for the mass-24 specialization of the three reviewed rows."""
from fractions import Fraction as Q
import sys
def need(t,name):
    if not t:raise ValueError(name)
def below(x,n):
    # Lower n-th root on the 10^-23 grid, by exact bisection.
    need(type(n) is int and n in (2,3) and isinstance(x,Q) and 0<=x<=8,'root domain')
    a,b=0,4*10**23
    while b-a>1:
        k=(a+b)//2
        if Q(k,10**23)**n<=x:a=k
        else:b=k
    r=Q(a,10**23)
    need(r**n<=x<(r+eps)**n,'enclosure')
    return r
eps=Q(1,10**23)
r=below(Q(8),2)
R=r+eps
def s(u,v):
    need(2<=u<=r and 2<=v<=R,'radius')
    # s is nondecreasing in v for u in [2,sqrt(8)] and v >= 2.
    return (u*u+v*v-4)/(2*u*v)
def H(x):return (R-2)*(1-below(1-x,3))
def show(label,z):
    a=z*10**14
    print(label, a.numerator//a.denominator,'units of 10^-14 rounded down')
def row(q,c,b0,b1,L,v,low,high,U,cap0,cap1,left,right):
    need(0<low<high<=q<=1 and v<0 and 2+H(high)<U<4*c,'inner cap')
    y=R-(r-2)*below(q,3)
    for b,t,margin in [(b0,R,cap0),(b1,y,cap1)]:
        need(margin>0 and b-s(U,t)>margin,'mixed cap')
        show('mixed',b-s(U,t))
    for d,margin in [(low,left),(high,right)]:
        n=below((d/q)**2,3)
        gain=L+(1-n)*v-Q(9,4)*H(d)
        need(gain>margin>0,'marked gain')
        show('gain at '+str(d),gain)
I=list(map(Q,'.08 .50641 .70717 .62036 .06668 -.072149 .003 .08 2.023 .0000169 .000264 .000748 .01558'.split()))
II=list(map(Q,'.2 .514846 .70741 .59407 .13559 -.155143 .08 .16 2.048 .000104 .00157 .01357 .0089'.split()))
def check():
    need(I[7]==II[6] and 2*II[7]*(1-II[7])==Q('.2688')>Q('.254675'),'dispersion')
    row(*I);row(*II)
    top=Q('.00084')
    need(H(I[6])<top,'entry')
    h=r/4-s(2+top,Q('2.72'))
    need(h>Q('.027') and R/4-Q('.68')<Q(17,625),'one exterior')
    need(Q(9,4)*top+Q('.000407')==Q('.002297')<4*Q('.027')**2==Q('.002916'),'energy gap')
    show('exterior mixed depth',h)
    # Quantify the old margins too. The upper bounds use the opposite root directions.
    c=II[1];D=Q('.2')
    y=R-(r-2)*below(D,3)
    for label,x,lo,hi in [('old radial',4*c-2-H(D),493,494),
                           ('old mixed at zero',II[2]-s(4*c,R),508,509),
                           ('old mixed at one',II[3]-s(4*c,y),7866,7867)]:
        need(lo/ Q(10**9)<x and x+100*eps<hi/Q(10**9),label)
        show(label,x)
    # Perturb thresholds in ways that break the actual implications.
    for test in [lambda:below(Q(1),2.5), lambda:below(Q(-1),2),
                 lambda:s(Q('1.99'),r),lambda:row(*I[:8],Q('2.022'),*I[9:]),
                 lambda:row(*II[:2],Q('.7072'),*II[3:]),
                 lambda:row(*I[:6],Q('.002'),*I[7:]),lambda:row(*II[:7],Q('.21'),*II[8:])]:
        try:test()
        except ValueError:continue
        raise ValueError('negative control passed')
    print('PASS SHORT mass=24 D=0.003,0.08,0.16 sigma<0.00084 h>0.027 controls=7')
if __name__=='__main__':
    need(len(sys.argv)==1,'usage: short.py')
    check()
