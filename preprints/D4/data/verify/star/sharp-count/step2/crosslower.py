"""Verify a singleton extension of the degree-16 four-dimensional pair kernel."""
from axlower import *
from math import isqrt
import kernel as K

def principal(z):
    # Full Gram first, with final row/column for omitted sites on (l,0).
    need(type(z) is dict and set(z)=={'kind','shift','grams'} and z['kind']=='K4-degree16-v1' and type(z['shift']) is int and z['shift']==K.ZH,'source')
    src=z['grams'];out={};more={}
    need(type(src) is dict and set(src)==set(K.layout()),'layout')
    for name,(g,m,_,terms) in K.layout().items():
        h=len(terms);add=(g>0 and m==0)
        unpack(src[name],h+int(add))
        out[name]=src[name][:h*(h+1)//2]
        if add:more[name]=src[name][h*(h+1)//2:]
    return dict(kind=z['kind'],shift=K.ZH,grams=out),dict(kind='Q-singletons-1',rows=more)

def additions(z,ext):
    need(type(ext) is dict and set(ext)=={'kind','rows'} and ext['kind']=='Q-singletons-1','cross type')
    rows=ext['rows'];names=[f'Z{g}_0' for g in range(1,15)]
    need(type(rows) is dict and set(rows)==set(names),'cross inventory')
    inputs=['v1','1','2','0','14']
    for name in names:
        n=len(K.layout()[name][3])+1
        need(type(rows[name]) is list and len(rows[name])==n,'width')
        vec=z['grams'][name]+rows[name]
        unpack(vec,n)
        inputs+=[str(n),'1','0',*map(str,vec)]
    p=subprocess.run([r.sos.A/'cheb'],input=' '.join(inputs),text=True,capture_output=True)
    need(p.returncode==0 and not p.stderr and p.stdout.split()==['POLY','1','0','1','0','1','0','END_POLY','PASS','1','14','224'],'augmented PSD '+p.stderr)
    tell('14 augmented Grams at 224 bits')
    _,data,_=K.ps()
    def degenerate(name,i):
        # pair (u,v), degenerate pair (e,e), cosines t=u.v, x=u.e, y=v.e
        s1,s2=2*(Y+Z),2*(Y-Z)
        a=ZERO
        for (u,v,w,y),(h,coef) in data[name,i,0].items():
            need(w==y==h[3]==0,'last column degree zero')
            a+=coef*s1**u*s2**v*(2*(1+X))**h[0]*(2*(1-X))**h[1]*4**h[2]
        need(a==a.compose(X,Z,Y),'unordered feature')
        return a
    p=ZERO;q=ZERO
    for key in names:
        g,m,ks,terms=K.layout()[key]
        tab={k:degenerate(key,k) for k in ks}
        diag=tab[0].compose(ONE,X,X)
        need(diag==Q(8**g,(g+1)**2)*polys(X,'U',g)[g],'singleton normalization')
        scalar0=Q(isqrt(((g+1)<<384)//(8**g)),1<<192)
        last=[Q(k,1<<K.ZH) for k in rows[key]]
        p+=2*scalar0*sum((v*X**j*tab[i] for v,(j,i) in zip(last[:-1],terms,strict=True)),ZERO)
        q+=scalar0**2*last[-1]*diag
    need(p.total_degree()<=16 and q.total_degree()<=14 and p==p.compose(X,Z,Y),'degree or symmetry')
    d=q(1,0,0)
    need(d>0,'singleton sum')
    tell('singleton terms',len(p),len(q),'diagonal',float(d))
    return p,d,q

def write(job,out):
    z,ext=principal(K.payload(job))
    face=r.pack_face(job)
    j=out/'low.json';f=out/'extras.json'
    for ff,data in [(j,build(W/'jobs'/job/'out.npz')),(f,ext)]:
        with ff.open('x') as txt:json.dump(data,txt,separators=(',',':'));txt.write('\n')
    return z,face,read(j),read(f)
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path);ap.add_argument('job')
    ap.add_argument('cap',type=Fraction);ap.add_argument('b',type=Fraction);ap.add_argument('bmin',type=Fraction)
    ap.add_argument('--M',type=Fraction,default=Fraction(734847,100000))
    ap.add_argument('--N',type=Fraction,default=Fraction(1))
    ap.add_argument('--triple',type=Fraction,default=Fraction(1,500000))
    ap.add_argument('--single',action='store_true')
    a=ap.parse_args()
    z,face,p,ext=write(a.job,a.out)
    _,kern=r.fixed(z,face,Q(str(a.cap)))
    v=verify(p,kern,face,*[Q(str(q)) for q in (a.cap,a.b,a.bmin,a.N,a.M)],single=a.single,bt=Q(str(a.triple)),cross=additions(z,ext))
    tell('LOWER_ONLY',float(v))
