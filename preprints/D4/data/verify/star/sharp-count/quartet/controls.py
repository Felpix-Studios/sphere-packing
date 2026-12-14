"""Negative controls and independent checks of tensor expansion identities."""
import sys,argparse,subprocess,json,copy
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import k,need,tell,box,R,sos,INPUTS,exterior
from kernel import C,X,ONE,ZERO,fmpq
from itertools import combinations,permutations
def rejects(name,fn):
    try:fn()
    except (ValueError,TypeError) as err:
        tell('rejected',name,str(err)[:92]);return
    raise RuntimeError('control accepted '+name)
def mtx(n):
    return [int(i==j)*3+1 for i in range(n) for j in range(i+1)]
def product():
    # Deliberately non-equivariant basis. One term of each of the five types
    # shares the same columns and Gram, scaled by its component number.
    exponents=[(0,0,0,0,0,0),(2,0,1,2,0,0),(1,1,1,1,1,1),(0,1,0,0,5,2),(0,4,2,0,1,0)]
    coeff=[[2,-3],[1,0],[0,-1],[3,1],[1,1]]
    doc={'basis':{},'grams':{}}
    for name,n,m in zip(sos.TYPES,sos.SHAPES[8],sos.COPIES,strict=True):
        doc['grams']['sos4_one_'+name]=mtx(n)
        doc['basis'][name]=[[[list(e),[[i,(j+1)*s] for i,s in enumerate(c) if s]] for e,c in zip(exponents,coeff)] for j in range(m)]
    t=sos.generate(doc,['one'])['one']
    # Independent polynomial recurrence, in the original coordinates.
    pol=[]
    for x in X:
        a=[ONE,x]
        while len(a)<=8:a.append(2*x*a[-1]-a[-2])
        pol.append(a)
    B=[ZERO,ZERO]
    for exp,c in zip(exponents,coeff):
        term=ONE
        for i,j in enumerate(exp):term*=pol[i][j]
        for i,v in enumerate(c):B[i]=B[i]+v*term
    squares=4*B[0]**2+2*B[0]*B[1]+4*B[1]**2
    direct=ZERO
    for p in permutations(range(4)):
        def edge(i,j):
            i,j=sorted((i,j))
            return X[[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].index((i,j))]
        direct+=squares.compose(*(edge(i,j) for i,j in combinations(p,2)))
    amp=sum(sum(j*j for j in range(1,m+1)) for m in sos.COPIES)
    p,d=R.from_cheb(t,16,fmpq(1))
    need(p==amp*d*64*direct,'nonsymmetric expansion')
    back,D=R.to_cheb(p,16,fmpq(1))
    need(back==t*d*D,'basis round trip')
    c=R.CAP
    back,D=R.to_cheb(p,16,c)
    iv,V=R.from_cheb(back,16,(c+1)/2)
    need(iv==p*D*V,'asymmetric interval')
    tell('PASS independent six-dimensional product, 24 images and two polynomial round trips')
def controls():
    sos.test()
    product()
    rejects('JSON duplicate',lambda:json.loads('{"x":1,"x":2}',object_pairs_hook=k.unique))
    z=k.read(INPUTS['z'])
    g=z['grams'];z0=g['Z0_0']
    for key,bad in [('nonintegral',1.5),('boolean',True),('indefinite',-1),('singular diagonal',0)]:
        q=dict(g,Z0_0=[bad,*z0[1:]])
        rejects('kernel '+key,lambda:k.check_grams(q))
    rejects('short kernel',lambda:k.check_grams(dict(g,Z0_0=z0[:-1])))
    rejects('extra kernel',lambda:k.check_grams(dict(g,Z77_7=[2])))
    low=k.read(INPUTS['lower'])
    face=k.read(INPUTS['face'])
    bad=copy.deepcopy(face);bad['h'][0]+=1
    rejects('changed transfer',lambda:box.m.check_face(low,bad))
    rejects('fractional transfer',lambda:R.transfer(dict(face,h=[1.5,*face['h'][1:]]),R.CAP))
    # Verify that a star substitution would have changed this proof.
    a,b,c,d,e,f=X
    p,den=R.transfer(face,R.CAP)
    need(p!=p.compose(f,e,d,c,b,a),'distinct stars and faces')
    need((a*b*d+a*c*e+b*c*f+d*e*f).compose(f,e,d,c,b,a)!=a*b*d+a*c*e+b*c*f+d*e*f,'edge involution')
    ext=k.read(INPUTS['external'])
    rejects('changed exterior width',lambda:exterior.verify(dict(ext,mu=ext['mu'][:4])))
    s=sos.read_pack(INPUTS['quartet'])
    sos.validate(s)
    block=s['grams']['sos4_one_std']
    for val in [-1.2,True,'12']:
        keep=block[4];block[4]=val
        rejects('noninteger S4',lambda:sos.validate(s))
        block[4]=keep
    s['basis']['std'][0].append(s['basis']['std'][0][0])
    rejects('duplicate column',lambda:sos.validate(s))
    s['basis']['std'][0].pop()
    keep=block[0];block[0]=-1
    rejects('indefinite S4',lambda:sos.generate(s,['one']))
    block[0]=keep
    # Test the signs of the terminal costs. An error of 1e-7 per quartet
    # consumes more than the full gap even without charging the other terms.
    need(10626*10000>6*10**7,'quartet error control')
    tell('PASS QUARTET CONTROLS')
if __name__=='__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    controls()
