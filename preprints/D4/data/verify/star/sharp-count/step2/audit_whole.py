"""Independent algebraic controls on the whole-star Bernstein layers and a rational-only replay."""
from wholecheck import *
from audit_marked import neg
from copy import deepcopy
from types import SimpleNamespace
def basis(n,x):
    return [comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1)]
def tensor(n,x,y):
    a=basis(n,x);b=basis(n,y)
    return [a[i]*b[j]+(a[j]*b[i] if i!=j else 0) for i,j in pairs(n)]
def coefficients():
    for x,y in [(Q(0),Q(0)),(Q(0),Q(1)),(Q(1),Q(1)),(Q(1,2),Q(1,4)),(Q(13,19),Q(1,7)),(Q(1,40),Q(39,40))]:
        w=(1-x)**3;v=(1-y)**3;p=1-w;q=1-v
        U=[w,p];V=[v,q]
        T=tensor(9,x,y)
        need(sum(T)==1 and min(T)>=0,'weights')
        R=[weights(i,j) for i,j in pairs(9)]
        for j,z in enumerate((w*v,p*v+w*q,p*q)):
            need(sum(a*h[0][j] for a,h in zip(T,R,strict=True))==z*(24-w-v)/22,'transfer')
            s=Q(406528,10**6)
            need(sum(a*signed(*ij,s)[j] for a,ij in zip(T,pairs(9),strict=True))==z*(s-w*p-v*q)/22,'conditional')
        need(sum(a*h[2] for a,h in zip(T,R,strict=True))==w*v,'pair')
        for e in range(2):
            for i,j in pairs(1):
                z=(v*U[e]*V[i]*V[j]+w*V[e]*U[i]*U[j])/2
                need(sum(a*h[1][e][i][j] for a,h in zip(T,R,strict=True))==z,'pivot diagonal')
        D=2+(rhi-2)*x;E=2+(rhi-2)*y
        A=(D*D+E*E-4+16*(rhi-rlo))/8;B=D*E/4
        G=[list(gapweights(i,j)) for i,j in pairs(9)]
        for j,a in enumerate(tensor(7,x,y)):
            need(all(sum(t*H[j][k] for t,H in zip(T,G,strict=True))==a*L for k,L in enumerate([A,B])),'radial price')
        for j,z in enumerate(basis(6,x)):
            need(z==sum(t*Q(comb(i,j)*comb(9-i,6-j),comb(9,6)) for i,t in enumerate(basis(9,x))),'degree elevation')
    tell('PASS six exact orbits, ordered signs, 36 angular multipliers and both transfer types')
def controls():
    b=read(index('s2ghl2')/'whole.json');p=b['lower'];k=0
    inv=winv(6,6);need(len(inv)==455,'count')
    for key,val in [('U2',0),('TC0_0',-1),('count',True),('c1_31_1',1.5)]:
        f={'gram':{key:p['gram'][key].copy()}}
        t=dict(p,**f);t['gram'][key][0]=val
        k+=neg(lambda:checkgrams(t,{key:inv[key]}))
    for val in [1,True,5.5,-2]:k+=neg(lambda:winv(6,val))
    for val in [1,False,4.5,8]:k+=neg(lambda:winv(val,6))
    need(k==12,'control count')
    tell('PASS 12 rejection tests')
def ranks():
    c=Q(11,5);a=Q(437,1000);b=Q(578,1000);d=Q(53,100)
    lo=((rlo-c)/(rhi-2))**3;hi=((rhi-c)/(rlo-2))**3
    need(b+1-lo<Q(6,5) and hi<a,'site 25')
    f=lambda t:t*(1-t)
    need(a<d<b<2*a and min(f(y)+f(a)+f(y-a) for y in (d,b))>b,'concentration')
    need(radius(1-d)<Q(2185,1000),'site 24')
    need(24**2==2*288 and 24**3==6*2304 and 24**4==24*13824,'incidence')
    tell('PASS at mass 24 and under tail-only normalization, d24<2.185<2.20<d25')
def main():
    ctx.prec=224;ctx.threads=1
    controls();coefficients();ranks()
    run(SimpleNamespace(cmd='replay',lower='s2ghl2',quartet='s2ghq2b',bound=Q(578,1000),triple=Q(3,100000),fresh=True,fine=True))
    tell('PASS whole-star dispersion below .578 at B=24 and original rank gap')
if __name__=='__main__':main()
