"""Exact second arithmetic path and negative controls on an exterior JSON file."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import json
from math import comb, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exterior as base


def insist(ok, msg):
    if not ok:
        raise ValueError(msg)


def q(pair):
    a, b = pair
    return Q(a,b)


def gt_zero(a,b):
    """Test the sign of a + b/sqrt(2) without interval enclosures."""
    if a >= 0 and b >= 0:
        return a+b>0
    if a <= 0 and b <= 0:
        return False
    return 2*a*a > b*b if a > 0 else b*b > 2*a*a


def determinant_check(tau,mu,mat):
    # Represent q_j and f_j by a rational coefficient and the exponent of 1/sqrt(2).
    coeff = [(1,1),(3,15),(4,1),(5,5),(3,0)]
    for j,(p,r,s) in enumerate(mat):
        insist(p>0 and p*s>r*r, "lower minor")
        if j>=5:
            continue
        i,k = coeff[j]
        # q=1/16,3a/16,1/4,5a/16,3/16,   f=a,15/16,a,5/16,0.
        u = tau*Q(i,16)
        v = tau*Q(272,10000)*(Q(k) if j%2==0 else Q(k,16))
        u2,v2 = (u*u/2,v*v) if j%2 else (u*u,v*v/2)
        det0 = mu[j]*(p*s-r*r)-u2*s-v2*p
        det1 = 2*u*v*r
        insist(gt_zero(det0,det1),"determinant")
    return len(mat)


def scaled_polynomial(weights,eta):
    """Build K(-1/8+7z/8)-eta using only the U recurrence."""
    n = len(weights)
    last, prev = [Q(0)]*(n+1), [Q(1)] + [Q(0)]*n
    ans = [-eta] + [Q(0)]*n
    for l,w in enumerate(weights,1):
        nxt = [(-prev[j] + (7*prev[j-1] if j else 0))/4-last[j] for j in range(n+1)]
        ans = [x+w*y/(l+1) for x,y in zip(ans,nxt,strict=True)]
        last,prev = prev,nxt
    den = lcm(*(a.denominator for a in ans))
    return [a.numerator*(den//a.denominator) for a in ans]


def taylor_sign(weights,eta):
    """Test |z|<=1. Recenter at each dyadic child with positive scaling."""
    n=len(weights)
    stack=[(scaled_polynomial(weights,eta),0)]
    nodes=leaves=deepest=0
    while stack:
        row,depth=stack.pop()
        nodes += 1
        deepest = max(deepest,depth)
        if row[0] + sum(abs(x) for x in row[1:]) < 0:
            leaves += 1
            continue
        insist(row[0]<0 and depth<36 and nodes<50000,"Taylor sign failed or unresolved")
        for s in (-1,1):
            # p((z+s)/2), with coefficients scaled by 2^n.
            child=[sum((row[j] << (n-j))*comb(j,i)*s**(j-i) for j in range(i,n+1)) for i in range(n+1)]
            insist(sum(child[i]*(-s)**i for i in range(n+1)) == row[0]<<n,"child midpoint")
            stack.append((child,depth+1))
    insist(nodes==2*leaves-1,"open Taylor branch")
    return nodes,leaves,deepest


def second(obj):
    tau,eta=q(obj["tau"]),q(obj["eta"])
    mu=tuple(map(q,obj["mu"]))
    mat=[tuple(map(q,row)) for row in obj["lower"]]
    print("positive determinants",determinant_check(tau,mu,mat))
    w0=[p for p,r,s in mat]
    w1=[p+r for p,r,s in mat]
    w2=[p+2*r+s for p,r,s in mat]
    for i,w in enumerate((w0,w1,w2)):
        print("Taylor corner",i,"nodes, leaves, depth",taylor_sign(w,28*eta/189))
    return mu, 12*tau-28*eta-max(sum(w0),sum(w2))


def radial():
    Rl,Ru=Q("2.82842"),Q("2.82843")
    r0=Q("2.72")
    k,gamma,L,S=Q(".2469"),Q(".092"),Q("3.568"),Q(".012")
    insist(Rl**2<8<Ru**2 and (Ru-r0)/4<base.D,"cutoff")
    insist(k < (2-Ru*S/r0)/(4*(2+S)) and gamma>1/(4*r0),"radial gap")
    insist(L < (1-(1-S/(Ru-2))**3)/S,"chord")
    l3=L*(Rl-2)**3
    loss=Q(".0018")
    insist(2*k*gamma*S*29*(Ru-r0)<loss,"quadratic correction")
    insist(k*k*l3/(Ru-r0)-loss>Q("1.135"),"linear price")
    insist(k**6*l3**2>Q(".097")**3,"sublinear price")
    target=Q(".0006")
    for threshold in (Q(".0001"),Q(".0005")):
        insist((4*Q(".097"))**3 * threshold**2 >
               (target + (4*loss + Q(9,4))*threshold)**3, "endpoint margin")
    insist((4*Q("1.135")-Q(9,4))*Q(".0005")>target,"linear margin")
    print("radial inequalities and endpoint margins passed")
    insist((1+Ru)**4<Q("3.83")**4<216 and 215-25==190, "volume bound")
    insist(625*190*gamma**2*S**3<loss, "Young correction")
    theta = Q(624,625)
    insist(theta*k*k*l3/(Ru-r0)-loss>Q("1.135"),"volume linear price")
    insist(theta**3*k**6*l3**2>Q(".097")**3,"volume sublinear price")
    print("volume version radial inequalities passed")


def controls(obj):
    def expect(name,func,reason):
        try:
            func()
        except ValueError as e:
            insist(reason in str(e), "unexpected rejection " + str(e))
            print("rejected", name)
            return
        raise ArithmeticError("accepted invalid control " + name)

    def bad(name,key,value,reason):
        changed=deepcopy(obj)
        target=changed
        for item in key[:-1]:
            target=target[item]
        target[key[-1]]=value
        expect(name,lambda:base.verify(changed),reason)
    bad("nonintegral degree", ["degree"],5.5, "degree")
    bad("false numerator", ["tau",0], True, "nonintegral")
    bad("noninteger numerator", ["mu",1,0], 1.5, "nonintegral")
    bad("unreduced", ["eta"],[2,4],"noncanonical")
    bad("weight count", ["mu"],obj["mu"][:-1],"inner count")
    bad("harmonic count", ["lower"],obj["lower"][:-1],"outer count")
    bad("lower width", ["lower",0],obj["lower"][0][:-1],"block width")
    bad("negative eta", ["eta"],[-1,100],"negative pair")
    bad("negative tau", ["tau"],[-1,100],"nonpositive leading")
    bad("negative mu", ["mu",0],[-1,100],"nonpositive leading")
    bad("indefinite leading", ["lower",0,1],[10**6,1],"indefinite")
    bad("indefinite tail", ["lower",-1,2],[-1,1],"indefinite")
    bad("positive off diagonal", ["lower",0,0],[10**6,1],"off-diagonal cap")
    bad("nonpositive gain", ["eta"],[10**6,1],"nonpositive Gain")
    expect("duplicate keys", lambda:json.loads('{"degree":5,"degree":7}',object_pairs_hook=base.unique),"duplicate JSON")
    bad("wrong schema",["format"],"left-half","schema")
    print("16 controls passed")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload",type=Path)
    args=parser.parse_args()
    insist(args.payload.suffix==".json","replay JSON only")
    obj=base.read(args.payload)
    result=base.verify(obj,True)
    insist(second(obj)==result,"independent Gain or price mismatch")
    radial()
    controls(obj)
    print("PASS exact exterior replay only")
