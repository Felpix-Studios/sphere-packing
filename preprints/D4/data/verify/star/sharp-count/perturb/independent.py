"""Independent harmonic expansion and exact integer Bernstein replay of the opposite charge."""
from pathlib import Path
import sys,json,itertools as it,math,subprocess
from math import comb
from flint import fmpz_mat
from charge import A,ONE,ZERO,X,C,BASE,expand,unique,Q,need
sys.path.insert(0,str(A.parent/'affine'))
from rebuild import bern
x,y,z=X
def Leg(n,t,w=ONE):
    return sum(((-1)**j*comb(n,j)*comb(2*n-2*j,n)*t**(n-2*j)*w**j
        for j in range(1+n//2)),ZERO)/2**n
def U(n,t):
    return sum(((-1)**j*comb(n-j,j)*(2*t)**(n-2*j) for j in range(1+n//2)),ZERO)
def ordered(o):
    f,err,a,q,w,c=expand(o)
    d,k,s=o['d'],o['k'],o['scale']
    B={name:fmpz_mat(rows) for name,rows in o['fac'].items()}
    def coeff(key):
        R=B[key]
        need(R.nrows()==R.ncols()==1,'scalar')
        return Q(R[0,0]**2,s*s)
    aa=coeff('alpha');qq=coeff('q')
    need((aa,qq)==(a,q),'scalar values')
    def K(t,u,v):
        R=ZERO
        for g in range(d+1):
            Z=B[f'F{g}']
            n=Z.nrows()
            def vector(x):
                a=[Leg(i,(2*x+1-c)/(1+c)) for i in range(n)]
                return [sum((Z[i,j]*a[i] for i in range(n)),ZERO) for j in range(n)]
            R+=Leg(g,v-t*u,(1-t*t)*(1-u*u))*sum((p*r for p,r in zip(vector(t),vector(u),strict=True)),ZERO)
        return R/(s*s)
    H=K(x,y,z)
    R=22*sum((H.compose(*perm) for perm in it.permutations(X)),ZERO)/2
    D=K(x,x,ONE)+qq/23
    for key in B:
        if key[0]=='U':
            g=int(key[1:])
            D+=coeff(key)*(U(g,x)/(g+1)+Q(1,23))
    def poly(r):
        lines=(BASE/f'p{r}_published.poly').read_text().split('nterms ')[-1].splitlines()
        need(lines[-1]=='end' and len(lines)==2+int(lines[0]),'input')
        z={}
        for row in lines[1:-1]:
            a,*u=row.split()
            i,j=a.split('/') if '/' in a else (a,1)
            v=Q((int(i)<<125)//int(j),1<<125)
            z[tuple(map(int,u))+(0,)*(3-len(u))]=v
        return C.from_dict(z)
    D+=aa*poly(2)
    R+=sum((D.compose(*perm) for perm in it.permutations(X)),ZERO)/2+22*aa*poly(3)
    need(f==R and err==aa*Q(22*962+3*15,1<<125),'expansion')
    return R,err,aa,qq,w,c
def run(path,eta):
    sys.set_int_max_str_digits(200000)
    o=json.loads(path.read_text(),object_pairs_hook=unique)
    R,err,aa,qq,w,c=ordered(o)
    need(0<err<eta and c==Q(20001,40000),'constants')
    gap=qq-(92*eta+Q(9,40000)*(1+aa*Q(231,1600)))
    need(gap>0 and 100*(qq-gap)<w*qq and 2*(1-1/w)**2-1>c,'gap')
    print('INDEPENDENT expansion identical, strict slack',gap,flush=True)
    p=[Q(-1),1/w-1,Q(1,2),c]
    G=1-x*x-y*y-z*z+2*x*y*z
    total=passed=boxes=0
    for b in it.combinations_with_replacement(range(3),3):
        F=R+err-eta
        for u,j in zip(X,b,strict=True):
            if j==0:F+=qq*(w*(1+u)-1)
            if j==2:F+=Q(1,2)-u
        l=[p[i] for i in b];h=[p[i+1] for i in b]
        ds=[max(int(i),2) for i in F.degrees()]
        powers=bern(G,l,h,ds)
        if max(map(int,powers.split()))<0:
            print(b,'infeasible',flush=True)
        else:
            stream=' '.join([*(str(i+1) for i in ds),bern(F,l,h,ds),powers])
            res=subprocess.run([A.parent/'affine/sign'],input=stream,text=True,capture_output=True)
            need(res.returncode==0 and not res.stderr and res.stdout.startswith('PASS '),'sign '+str(b)+' '+res.stderr)
            n,t,u,v,d=map(int,res.stdout.split()[1:])
            need(n==2*(t+u+v)-1 and min(t,u,v,d)>=0 and t+v>0 and d<90,'coverage')
            total+=n;passed+=t+v
            print(b,n,t,u,v,d,flush=True)
        boxes+=1
    need(boxes==10 and passed>0,'complete')
    print('VERIFIED independent opposite charge',boxes,total,passed)
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('file',type=Path)
    ap.add_argument('--eta',default='1/800000')
    opt=ap.parse_args()
    run(opt.file,Q(opt.eta))
