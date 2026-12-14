"""Rational controls for the conditional prices and the products on ordered pairs."""
from prodcheck import *
from audit_marked import neg
from audit_whole import basis,coefficients
from copy import deepcopy
from itertools import combinations
def signs():
    c=Q(11,25);d=Q(578,1000)
    profiles=[[Q(1)]*24,[Q(1)]*23+[Q(73,100),Q(16,100),Q(11,100)],[Q(1)]*23+[Q(3,5),Q(7,20),Q(1,20)]]
    for w in profiles:
        n=len(w);z=sum(x*(1-x) for x in w)
        need(sum(w)==24 and all(0<=x<=1 for x in w),'mass')
        for k in range(10):
            a=[Q(((i+1)*17+31*k)%37,37) for i in range(n)]
            for lim,s in productlim(c):
                diag=sum(x*u*(lim-x*(1-x)) for x,u in zip(w,a,strict=True))
                rest=sum(w[i]*w[j]*(a[i]*(1-w[j])+a[j]*(1-w[i])) for i,j in combinations(range(n),2))
                need(s*(diag-rest)==s*(lim-z)*sum(x*u for x,u in zip(w,a,strict=True)),'product signs')
        T=M=N=Q(0)
        bit=[Q(0)]*3
        for i,j in combinations(range(n),2):
            x,y=w[i],w[j]
            base=(x*y,x*(1-y)+y*(1-x),(1-x)*(1-y))
            for k in range(3):bit[k]+=x*y*base[k]
            F=x*y*sum(base[k]*((i+7*j+k)%11-5) for k in range(3))
            T+=F
            M+=F*sum(w[r]*(1-w[r]) for r in range(n) if r not in (i,j))
            N+=F*(c-x*(1-x)-y*(1-y))
        need(M-N==T*(z-c),'opposite price')
        need(sum(bit)<=288 and bit[1]<=24*z and 2*bit[2]<=z*z,'bit cost')
    tell('PASS 60 exact product-sign checks and 3 signed completions')
def tilt():
    # Polynomial identity, endpoint normalizations, and two independently summed weights.
    p=1-(1-X)**3
    need(p-X*(3*(1-X)**3+p)==X*X*(1-X)*(3-2*X),'tilt identity')
    for k in range(3):
        a=Q(k,2)
        for b in [Q(0),Q(1),Q(1,2),Q(1,10),Q(7,10)]:
            w,v=(1-a)**3,(1-b)**3
            x,y=(1-w)/(1+2*w),(1-v)/(1+2*v)
            need(a<=x<=1 and b<=y<=1,'dominance')
            lab=[w*v,w*(1-v)+(1-w)*v,(1-w)*(1-v)]
            tilted=[(1-x)*(1-y),x*(1-y)+y*(1-x),x*y]
            need(all(lab[i]/3**i==tilted[i]*(1+2*w)*(1+2*v)/9 for i in range(3)),'tilted endpoint')
    tell('PASS exact slope and all 15 endpoint and interior controls')
def corrupt(p):
    m=Prices(p);inv=m.inventory(m.w['charge'],m.w['degree'])
    v=m.w['lower'];k=0
    for key,val in [('prod0_0',-1),('prod1_9',0),('prod1_2',1.5),('TC0_1',False)]:
        t=deepcopy(v);t['gram'][key][0]=val
        k+=neg(lambda:checkgrams(t,inv))
    for key in ['prod1_8','TC1_0']:
        t=deepcopy(v);t['gram'].pop(key)
        k+=neg(lambda:checkgrams(t,inv))
    for val in ['45/100','1/2',1.5,True]:
        k+=neg(lambda:Prices(dict(p,target=val)))
    need(k==10,'test count')
    tell('PASS 10 malformed input controls')
if __name__=='__main__':
    ctx.threads=1;ctx.prec=224
    signs();tilt();coefficients()
