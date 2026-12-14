"""Rigorous lower bound for one-dimensional degree-sixteen latitude prices."""
from flint import fmpq as Q
from math import comb
def floor16(F):
    if F.total_degree()>16:raise ValueError('price degree')
    # Input on [-1,1]. Convert once on [0,1] and split by de Casteljau.
    base=[Q(0)]*17
    for (n,j,k),x in F.to_dict().items():
        if j or k:raise ValueError('price dimensions')
        for l in range(n+1):base[l]+=x*comb(n,l)*2**l*(-1)**(n-l)
    B=[sum(Q(comb(i,l),comb(16,l))*base[l] for l in range(i+1)) for i in range(17)]
    m=min(B[0],B[-1])
    def rec(a,d):
        nonlocal m
        m=min(m,a[0],a[-1])
        v=min(a)
        if d==0 or v>m-Q(1,10**7):return v
        p=[a[0]];q=[a[-1]]
        for i in range(16):
            a=[(a[j]+a[j+1])/2 for j in range(len(a)-1)]
            p.append(a[0]);q.append(a[-1])
        return min(rec(p,d-1),rec(q[::-1],d-1))
    return rec(B,15)
