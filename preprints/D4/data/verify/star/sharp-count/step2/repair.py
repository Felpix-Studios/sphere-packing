"""Finish the degree-16 quartet identity by an explicit positive Chebyshev correction."""
from axlower import r,Q,need,tell
from math import comb
from pathlib import Path
import hashlib
MARKED_BASIS=Q(20161**2-10000**2,20161**2)
def recover(P,cheb,e,c):
    # C = e - R is the sum |r_a| (1 - sign(r_a) T_a).
    # Work with integral numerators and positive common denominators.
    T,d=cheb
    need(d>0 and P[1]>0 and len(T)<=comb(22,6) and T.total_degree()<=16,'correction shape')
    n=sum(abs(x) for x in T.coeffs())
    need(e>=0 and n*e.q==d*e.p,'correction cost')
    Y=n*r.ONE-T
    # Exact *inverse* map for the full correction, using the physical interval.
    C,a=r.from_cheb(Y,16,(1+c)/2)
    E=r.combine(P,(C,a*d))
    zero=r.combine(E,(-n*r.ONE,d))
    need(zero[1]>0 and zero[0]==r.ZERO,'G4+S residual')
    return n
def coefficients(cheb,n,c):
    T,d=cheb;mapping=T.to_dict()
    table={}
    for a,v in mapping.items():
        idx=tuple(map(int,a))
        orbit=r.sos.orbit(idx)
        if idx==min(orbit):
            need(all(v==mapping[j] for j in orbit),'symmetric correction')
            table[idx]=(len(orbit),v)
    need(len(table)==3679 and sum(g for g,v in table.values())==len(T)==comb(22,6)==74613,'orbit count')
    need(n==sum(g*abs(v) for g,v in table.values()),'orbit charge')
    lines=[f'D4-CORRECTION-v1 {c} 16 3679 74613',str(d),str(n)]
    for a in sorted(table):lines.append(' '.join(map(str,(*a,*table[a]))))
    return ('\n'.join(lines)+'\n').encode('ascii')
def complete(fixed,dg,cap,destination=None):
    need(Q(1,2)<cap<=Q(3,4) and type(cap) is Q,'angle cap')
    old=r.BASIS
    try:
        r.BASIS=Q(7,8) if cap==Q(3,4) else MARKED_BASIS
        P=r.assemble(fixed,dg,cap)
    finally:r.BASIS=old
    T,d=r.to_cheb(P[0],16,cap)
    cheb=(T,d*P[1])
    e=Q(sum(map(abs,T.coeffs())),cheb[1])
    tell("Chebyshev norm",float(e),"charged",float((13824 if cap==Q(3,4) else 10626)*e))
    n=recover(P,cheb,e,cap)
    data=coefficients(cheb,n,cap)
    if destination is not None:
        with Path(destination).open('xb') as f:f.write(data)
    tell('PASS G4+S=0',str(cap),'3679 orbits, 74613 coefficients, sha256',hashlib.sha256(data).hexdigest())
    return e
