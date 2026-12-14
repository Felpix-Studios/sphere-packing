"""Check the 78-site polynomial by Sturm's theorem and the tagged even factors."""
import json
from math import comb
from pathlib import Path
from flint import fmpq_poly as P, fmpq as Q, ctx
ctx.threads=1
W=Path(__file__).resolve().parents[2]
count=W/'count_certificates.json'

def need(ok,label):
    if not ok:
        raise ValueError(label)


def distinct(pairs):
    need(len(dict(pairs))==len(pairs),'duplicate field')
    return dict(pairs)


def reject(func,reason):
    try:
        func()
    except ValueError as e:
        need(str(e)==reason,'wrong guard')
        print('rejected',reason)
        return
    raise ArithmeticError('accepted '+reason)


def sturm(f,l,r):
    need(f(l)<0 and f(r)<0,'boundary')
    rem=[f,f.derivative()]
    while rem[-1].degree()>0:
        v=-(rem[-2]%rem[-1])
        need(v!=0,'multiple root')
        rem.append(v)
    def changes(x):
        signs=[v(x)>0 for v in rem if v(x)!=0]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    a,b=changes(l),changes(r)
    need(a==b,'interior root')
    return a,b


def cap(raw):
    need(len(raw)==17 and all(type(c) is str for c in raw),'coefficient data')
    A=[Q(c) for c in raw]
    need(A[0]>0 and min(A)>=0,'harmonic sign')
    t=P([0,1])
    f=P([])
    for n,y in enumerate(A):
        U=sum(((-1)**j*comb(n-j,j)*(2*t)**(n-2*j) for j in range(n//2+1)),P([]))
        need(U(1)==n+1,'U normalization')
        f+=y*U/(n+1)
    need(f(1)/A[0]==Q(392188040449,4999950000)<79 and f.degree()==16,'ratio')
    print('Sturm variations at -1 and 3/4',sturm(f,-1,Q(3,4)))


def tag(data,m,c,d):
    need(type(data['S']) is type(data['n']) is int and data['S']==m
         and data['n']==m+24 and data['scale']==10**15,'cardinalities')
    need(list(map(Q,data['caps']))==[Q(x,10**6) for x in (501013,c,d)],'tag domain')
    for g in (2,4,6,8):
        M=data['fac']['G'+str(g)]
        need(len(M)==2 and all(len(row)==2 and all(type(x) is int for x in row)
             for row in M),'factor entries')
        (a,b),(u,v)=M
        need(a*v<0<b*u and (a*v-b*u)**2>0,'factor determinant')
    print('even factors full rank',m)


if __name__=='__main__':
    rows=json.loads(count.read_text(),object_pairs_hook=distinct)
    [a]=[r for r in rows if r['angular_cutoff']=='3/4']
    raw=a['gegenbauer_coefficients']
    cap(raw)
    reject(lambda:cap(raw[:-1]+['-1']),'harmonic sign')
    reject(lambda:sturm(P([1,0,-2]),-1,1),'interior root')
    for name,m,c,d in [('check1728',17,684670,731255),('first18',18,687640,733604)]:
        data=json.loads((W/'jobs'/name/'rational.json').read_text(),object_pairs_hook=distinct)
        tag(data,m,c,d)
    data['fac']['G4'][0][0]=0.125
    reject(lambda:tag(data,18,687640,733604),'factor entries')
    print('PASS STURM CAP AND EVEN FACTORS')
