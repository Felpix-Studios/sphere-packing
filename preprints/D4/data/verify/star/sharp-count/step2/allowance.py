"""Uniform error for stars of total mass 24-x and no completion prices."""
from direct import *
from itertools import combinations
from repair import complete
from chebmin import floor16
def amounts(doc,face):
    _,w=read_lower(doc)
    p=w['lower']
    gamma=Q(p['gram']['count'][0],1<<192)
    need(0<=gamma and 0<l.rational(p['u'])<1,'positive count and L')
    aa=max(Q(0),*l.vector(w['alpha'],10))
    m=l.vector(p['r'],51)
    prices=[scalar(m[17*i:17*i+17],polys(X,'T',16)) for i in range(3)]
    mm=max([Q(0)]+[-floor16(-y) for y in prices])
    hh=[Q(a,1<<192) for a in face['h']]
    l.check_face({'h':[str(x) for x in hh]},face)
    dd=sum(map(abs,hh))
    need(len(hh)==147,'triple face inventory')
    extra=gamma*78/24+24*aa+Q(288,22)*mm+2304*dd
    tell('off-mass count/allowance/edge/face/C',*map(float,[gamma,aa,mm,dd,extra]))
    return [gamma,aa,mm,dd]
def controls():
    # Directly sum the signed allocations with repeated indices removed.
    # Coefficients are arbitrary, independent of Gram choices.
    E=Q(1,10**5)
    for x in (Q(0),E,E/7):
        for n in (24,26,78):
            w=[Q(1)]*23+[(1-x)/(n-23)]*(n-23)
            b=sum(w)
            need(b+x==24 and min(w)>0 and max(w)<=1,'synthetic weights')
            C0=Q(3,7);L=Q(1,9)
            A=[(2*i)%7-3 for i in range(n)]
            i1=sum(u*((24-u)*a-(1-u)+L/24)-C0*(78*u/24-1) for u,a in zip(w,A,strict=True))
            i2=i3=i4=m=h=Q(0)
            for i,j in combinations(range(n),2):
                y=w[i]*w[j];t=b-w[i]-w[j]
                price=(i+3*j)%5-2
                m+=y*price
                i2+=y*((24-w[i]-w[j])*price/22-A[i]-A[j])
                i3+=y*t*price/22
            for i,j,k in combinations(range(n),3):
                f=(2*i+j+5*k)%9-4
                v=w[i]*w[j]*w[k]*f
                h+=v
                t=b-w[i]-w[j]-w[k]
                i3+=v*(24-w[i]-w[j]-w[k])
                i4-=v*t
            a=sum(u*v for u,v in zip(w,A,strict=True))
            z=sum(u*(1-u) for u in w)
            need(i3+i4-i1-i2==z-L*b/24+C0*(78*b/24-n)+x*(h-m/22-a),'off-mass formula')
            need(h-m/22-a>=-4*2304-Q(288*2,22)-24*3,'off-mass error')
    tell('PASS nine off-mass allocation identities at 24,26,78 sites')
def upper(A,prices,eps):
    L,e1,e20,d2,e30,d3,e4,zero=A
    gamma,aa,mm,dd=prices
    need(zero==0 and all(t>=0 for t in [*A,*prices]) and 0<eps<=Q(1,10**5),'cost signs')
    C=gamma*78/24+24*aa+Q(288,22)*mm+2304*dd
    beta=72*d2+Q(288,22)*d3
    need(beta==d2==d3==0,'uniform error required')
    result=(L+78*e1+288*e20+Q(2304,22)*e30+13824*e4+C*eps)/(1-beta)
    tell('near-mass',str(eps),'cost exponent',float(beta),'Z ceiling',float(result),'margin',float(Q(8,25)-eps-result))
    need(result+eps<Q(8,25),'uniform contradiction')
    return result
def evaluate(out,low,quartet,bt,eps):
    ctx.threads=1;ctx.prec=224
    folder=index(quartet)
    doc=read(index(low)/'direct.json');face=read(folder/'face.json');z=read(folder/'Z.json')
    fixed,E,beta,A=direct(doc,z,face,bt)
    extras=amounts(doc,face)
    summary=read(folder/'summary.json')
    need(type(summary) is dict and set(summary)=={'cap','index','maximum'} and summary['cap']=='3/4','direct header')
    idx=summary['index']
    need(type(idx) is int and idx==2,'direct quartet file')
    dg=r.sos.read_pack(folder/f'S4-{idx}.json.zst')
    e4=complete(fixed,dg,CAP,out/'direct.txt')
    need(str(e4)==summary['maximum'],'direct quartet charge')
    A.insert(6,e4)
    tell('direct mass 24, full cost',float((E+13824*e4)/(1-beta)))
    upper(A,extras,eps)
    tell('PASS uniform whole support gap')
    return A,extras
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path);ap.add_argument('lower');ap.add_argument('quartet')
    ap.add_argument('triple',type=Fraction);ap.add_argument('eps',type=Fraction)
    a=ap.parse_args()
    controls()
    evaluate(a.out,a.lower,a.quartet,Q(str(a.triple)),Q(str(a.eps)))
