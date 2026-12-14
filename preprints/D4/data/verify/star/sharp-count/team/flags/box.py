"""Whole-box variant of the exact pair and triple replay.

Only repair() uses floating point search. The checker takes the same payload
format and inputs as lower.verify. The new payload can also run on the old tree.
"""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
try:
    import lower as m
finally:
    sys.path.pop(0)


def coeff(tri):
    """Ordinary products of T_i on the full normalized cube."""
    axes = [(m.LOW+m.CAP+(m.CAP-m.LOW)*t)/2 for t in m.TRIPLE]
    return m.cheb_coefficients(tri.compose(*axes))


def verify(payload, kernel, mu, *, face=None, verbose=False):
    """All exact. Returns (L, err2, err3) as three Fractions."""
    if face is not None:
        m.check_face(payload,face)
    L,pairs,tri = m.residuals(payload,kernel,mu)
    e2 = max(m.norm(p) for p in pairs)
    co = coeff(tri)
    e3 = sum(map(abs,co.values()),m.Q(0))
    m.require(e3<=m.Q(1,10**8),'whole-box triple budget')
    m.require(276*e2 + 92*e3 < m.Q(1,10**6),'whole-box weighted error')
    if verbose:
        print('Exact Chebyshev coefficients',len(co),'positive definite blocks',len(m.SIZES))
    return m.py(L),m.py(e2),m.py(e3)


def repair(payload, kernel, mu, sample_path):
    """Relative least squares in the recorded basis. No claim before verify()."""
    import copy
    import numpy as np
    from scipy.linalg import cholesky,lstsq

    with np.load(sample_path,allow_pickle=False) as npz:
        a = npz['a']
    m.require(a.shape==(204,3) and a.dtype==np.float64 and np.isfinite(a).all() and
              a.min()>=-1 and a.max()<=.503 and len(np.unique(a,axis=0))==204,'triple samples')
    L,h,r,gram = m.unpack(payload)
    T = np.polynomial.chebyshev.chebvander(2*(a+1)/1.503-1,16)

    def mon(e):
        return T[:,0,e[0]]*T[:,1,e[1]]*T[:,2,e[2]]

    basis = {}
    for rep, rows in payload['basis'].items():
        v = np.zeros((len(a),len(rows),len(rows[0])))
        for b,row in enumerate(rows):
            for j,terms in enumerate(row):
                for x,y,z,c in terms:
                    v[:,b,j] += mon((x,y,z))*float(Fraction(c))
        basis[rep] = v

    x,y,z = a.T
    s,t,u = ((1+a)*(.503-a)).T
    weights = dict(one=np.ones(len(a)), e1=s+t+u, e2=s*t+s*u+t*u,
                   e3=s*t*u, det=1+2*x*y*z-x*x-y*y-z*z)
    names = [k for k in m.SIZES if k.startswith('S3_')]
    scales = {}
    cols = sum(m.SIZES[k]**2 for k in names)
    B = np.empty((len(a), cols))
    start = 0
    for name in names:
        _, w, rep = name.split('_')
        n = m.SIZES[name]
        mat = np.array([[float(m.py(c)) for c in row] for row in gram[name]])
        scale = cholesky(mat,lower=True)
        scales[name] = scale
        v = basis[rep][:,:,:n] @ scale
        rows = (v.transpose(0,2,1) @ v).reshape(len(a),-1)
        B[:,start:start+n*n] = weights[w][:,None]*rows
        start += n*n
    m.require(start==cols and np.isfinite(B).all(),'projection dimensions')

    out = copy.deepcopy(payload)
    for step in range(4):
        _,_,tri = m.residuals(out,kernel,mu)
        co = coeff(tri)
        size = sum(map(abs,co.values()),m.Q(0))
        print('step',step,'Chebyshev norm',float(m.py(size)),flush=True)
        if size <= m.Q(1,10**8):
            return out
        if step==3:
            break
        err = sum(mon(e)*float(m.py(v)) for e,v in co.items())
        sol,_,rank,sv = lstsq(B,-err,lapack_driver='gelsd')
        print('knots',float(np.linalg.norm(err)),'rank',rank,'condition',float(sv[0]/sv[-1]),
              'relative step',float(np.linalg.norm(sol)), 'remainder',float(np.linalg.norm(B@sol+err)),
              flush=True)
        m.require(rank==len(a) and np.isfinite(sol).all(),'projection rank')
        start = 0
        for name in names:
            n = m.SIZES[name]
            D = sol[start:start+n*n].reshape(n,n)
            start += n*n
            U = scales[name]
            update = U @ ((D+D.T)/2) @ U.T
            ds = [Fraction(round(float(update[i,j])*2**96),2**96)
                  for i in range(n) for j in range(i,n)]
            out['gram'][name] = [str(Fraction(v)+d) for v,d in zip(out['gram'][name],ds,strict=True)]
    raise ValueError('whole-box projection failed')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('payload',type=Path)
    ap.add_argument('kernel',type=Path)
    ap.add_argument('exterior',type=Path)
    ap.add_argument('face',type=Path)
    ap.add_argument('--repair',type=Path,nargs=2,metavar=('KNOTS_NPZ','NEW_JSON'))
    args = ap.parse_args()
    sys.path.insert(0,str(HERE.parent/'holes'))
    try:
        from exterior import exterior
    finally:
        sys.path.pop(0)
    mu,gain = exterior(args.exterior)
    payload,kernel,face = map(m.read,(args.payload,args.kernel,args.face))
    m.require(type(face) is dict,'face argument')
    if args.repair:
        payload = repair(payload,kernel,mu,args.repair[0])
    L,e2,e3 = verify(payload,kernel,mu,face=face,verbose=True)
    print('L',L,'effective gain',gain,'err2',e2,'err3',e3,'weighted error',276*e2+92*e3)
    print('Approximate',float(L),float(gain),float(e2),float(e3),float(276*e2+92*e3))
    if args.repair:
        data = json.dumps(payload,sort_keys=True,separators=(',',':'))+'\n'
        m.require(len(data)<500000,'export size')
        with args.repair[1].open('x') as f:
            f.write(data)
        m.require(m.read(args.repair[1])==payload,'export mismatch')
        print('export bytes',len(data))
    print('PASS whole-box pair and triple signs only')


if __name__ == '__main__':
    main()
