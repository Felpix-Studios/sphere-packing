"""Bernstein verification on the feasible part of a rectangular angular triple box."""
from flint import fmpq as Q,fmpz_mat
from math import lcm,comb
from itertools import product
from lower import tensor_axis,require,TRIPLE,sym,X,Y,Z
def box_bound(poly,c,b,target,full=False):
    require(poly.total_degree()<=16 and poly.compose(X,Z,Y)==poly,'degree or symmetry')
    require(not full or c==b and sym(poly)==poly,'S3')
    q=poly.compose(*(-1+(u+1)*x for u,x in zip((c,b,b),TRIPLE,strict=True)))
    den=lcm(*(int(v.denominator) for v in q.to_dict().values()))
    root=fmpz_mat(17,289)
    for (i,j,k),v in q.terms():root[i,17*j+k]=v.numerator*(den//v.denominator)
    m=lcm(*(comb(16,j) for j in range(17)))
    basis=fmpz_mat([[comb(i,j)*(m//comb(16,j)) for j in range(17)] for i in range(17)])
    for _ in range(3):root=tensor_axis(basis,root);den*=m
    left=[[comb(i,j)<<(16-i) for j in range(17)] for i in range(17)]
    split=[fmpz_mat(left),fmpz_mat([row[::-1] for row in left[::-1]])]
    D=lcm(int(c.q),int(b.q))
    gap=[int((t+1)*D) for t in (c,b,b)]
    def outside(cell,depth):
        d=D<<depth
        ends=[(a*i-d,a*(i+1)-d) for a,i in zip(gap,cell,strict=True)]
        # Upper bound det by replacing each -t^2 with its midpoint tangent.
        # The resulting multiaffine expression times 4*d^3 is maximal at a corner.
        u,v,w=[i+j for i,j in ends]
        offset=4*d**3+d*(u*u+v*v+w*w)
        return all(offset+8*x*y*z-4*d*(u*x+v*y+w*z)<0 for x,y,z in product(*ends))
    count=[0]*4
    top=Q(0)
    def visit(cell,depth,mat,bits):
        nonlocal top
        count[0]+=1
        require(count[0]<=15000 and depth<=12,'Bernstein subdivision budget')
        if outside(cell,depth):
            count[1]+=1
            return
        for bit in bits:mat=tensor_axis(split[bit],mat)
        maxabs=max(abs(min(mat)),abs(max(mat)))
        bnd=Q(maxabs,den<<(48*depth))
        if bnd<=target:
            count[2]+=1
            top=max(top,bnd)
            return
        if depth>=12:raise ValueError(('triple budget',cell,float(bnd),float(target)))
        count[3]+=1
        for part in product((0,1),repeat=3):
            child=tuple(2*a+i for a,i in zip(cell,part,strict=True))
            if child[1]<=child[2] and (not full or child[0]<=child[1]):visit(child,depth+1,mat,part)
    visit((0,0,0),0,root,())
    require(count[0]==sum(count[1:]) and count[2]>0,'coverage')
    print('triple nodes/excluded/bounded/divided',*count,flush=True)
    return top
