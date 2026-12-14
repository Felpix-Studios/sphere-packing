"""Exact numerical interfaces of the integrated nonformal proof."""
from fractions import Fraction as Q
from math import comb
def need(ok,why):
    if not ok: raise ValueError(why)

def verify(m,cap,price):
    need(type(m) is int and 0<m<=54 and type(cap) is Q and type(price) is Q and price>0,'domain')
    # Ordered sums, projected Legendre polynomial and cap.
    need(comb(24,2)==23*12 and comb(24,3)==22*92 and comb(24,4)==10626 and comb(22,2)==231,'incidence')
    b=Q('.354')
    need((4*cap-1)/3<=b and cap**2<Q(1,2),'projection')
    leg=[Q(18,25)-82*b/75,(42-54*b)/25,Q(4,7)+Q(26,25)-22*b/15,(22-10*b)/25,Q(8,35)]
    need(min(leg)>0 and 128*(1-b)/25<10*leg[0],'legendre')
    for j in range(-2,3):
        t=Q(j,2)
        P=[Q(1),t]
        for n in range(1,4):
            P.append(((2*n+1)*t*P[n]-n*P[n-1])/(n+1))
        need(sum(x*y for x,y in zip(leg,P,strict=True))==(t-b)*(t+1)*(t+Q(3,5))**2,'quartic identity')
    # g^3 D, depth norm and endpoint contradiction.
    low=Q('.0001'); high=Q('.001')
    a=Q('.828'); z=Q('.829')
    need((2+a)**2<8<(2+z)**2 and 3*a*a-3*z*high>2>Q(5,4)**3,'cube')
    need(m<8**2 and Q(1,10)**3==high and Q(5,4)-8*Q(1,10)**2==Q('1.17'),'depth')
    need(Q('1.17')**2/4>Q(1,3),'gram')
    gaps=[]
    for r,s in [(Q('.046'),low),(Q('.1'),high)]:
        need(r**3<=s,'endpoint')
        gap=r*r/3-9*s/4-price
        need(gap>0,'energy')
        gaps.append(gap)
    y=Q('.187')
    need(400-1146*low-1819*y>59 and 4*59>191,'tangent')
    need(1+4*(4+2*low)<25 and 10/a<Q(25,2),'displacement')
    need(m*Q(25,2)**3*low**2<Q('.004')<1,'tail')
    return gaps
if __name__=='__main__':
    import sys
    need(len(sys.argv)==1,'no arguments')
    p=Q('.000407');c=Q('.514846')
    for case in [(54.5,c,p),(0,c,p),(55,c,p),(54,Q('.52'),p),(54,c,Q('.0005'))]:
        try:verify(*case)
        except ValueError:continue
        raise ValueError('negative control')
    print('middle margins above charged price',*verify(54,c,p))
    print('PASS_GLUE incidences projection middle tangent rejected=5')
