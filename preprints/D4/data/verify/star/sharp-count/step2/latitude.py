"""Charge the mixed upper cosine only at the amount of radial excess actually used."""
from crosslower import *
from axverify import cbrtlo,rlo,rhi,den,radius
inv={'LU0':8,'LU1':7,'LV0':8,'LV1':7,'Lcost':1}
def raw(job):
    import numpy as np
    with np.load(W/'jobs'/job/'out.npz',allow_pickle=False) as data:
        need(len(data.files)==len(set(data.files)),'keys')
        for key,n in inv.items():
            u=data[key]
            need(u.dtype==np.float64 and u.shape==(n,n) and np.isfinite(u).all(),'Gram array')
        return {key:sympack(data[key],SHIFT) for key in inv}
def price(pay,c,b,q,N,M,single):
    need(type(pay) is dict and set(pay)==set(inv),'latitude keys')
    inputs=['v1','1','2','0','5'];G={}
    for key,n in inv.items():
        mat=unpack(pay[key],n)
        inputs += [str(n),'1','0',*map(str,pay[key])]
        G[key]=[[Q(x,1<<SHIFT) for x in row] for row in mat]
    t=subprocess.run([W/'quartet/cheb'],input=' '.join(inputs),capture_output=True,text=True)
    need(t.returncode==0 and not t.stderr and t.stdout.split()==['POLY','1','0','1','0','1','0','END_POLY','PASS','1','5','224'],'latitude PSD '+t.stderr)
    def bound(prefix):
        U=polys(X,'T',7)
        return bilinear(G[prefix+'0'],U,U)+(1-X*X)*bilinear(G[prefix+'1'],U[:-1],U[:-1])
    u=bound('LU');v=bound('LV')
    k=G['Lcost'][0][0];err=norm(u+v-k);k+=err
    h=4*c-2
    t=cbrtlo(q)+Q(1,den)
    r=rlo-(rhi-2)*t
    need(0<h<1 and Q(1,2)<b<1 and 0<q<1 and r>=2 and r<radius(q) and k>0,'radii')
    if single:
        need(N==1 and M>=1,'one angular pole')
        fee=(8-r*r+2*h)/(8*r)
    else:
        need(M*M>=54*N and N>=1,'amplitude')
        fee=(2*rhi*(rhi-r)*N+2*h*M)/(8*r)
    out=(k*fee*h,u.compose(unit(Y,b),Y,Z),rhi/4,radius(q)/4)
    tell('latitude 224 bits',float(k),'univariate error',float(err),'charge',float(out[0]))
    return out
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path);ap.add_argument('job')
    for nm in ['cap','b','bmin','q','N','M']:ap.add_argument(nm,type=Fraction)
    ap.add_argument('--triple',type=Fraction,default=Fraction(1,500000))
    ap.add_argument('--single',action='store_true')
    a=ap.parse_args()
    c,b,b1,q,N,M,bt=[Q(str(x)) for x in (a.cap,a.b,a.bmin,a.q,a.N,a.M,a.triple)]
    z,face,p,ext=write(a.job,a.out)
    f=a.out/'latitude.json'
    with f.open('x') as s:json.dump(raw(a.job),s,separators=(',',':'));s.write('\n')
    _,kern=r.fixed(z,face,c)
    tar=price(read(f),c,b,q,N,M,a.single)
    v=verify(p,kern,face,c,b,b1,N,M,single=a.single,bt=bt,cross=additions(z,ext),latitude=tar)
    tell('LOWER_ONLY',float(v))
