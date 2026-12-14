"""Verify the tangent inequality in 120 ambient variables.

The eleven positive integer weights are from memo 17's Tomar data.
No inputs or coordinate arrays from the old verifier are used.
"""
from flint import fmpz_mat
from fractions import Fraction as Q
from itertools import combinations, permutations, product

TOMAR = {
    (-1,): 7531369, (0,): 13104866,
    (-1,-1): 71751, (1,1): 5087436,
    (-2,-1,-1,-2): 7452289, (-2,-1,-1,1): 7034059,
    (-1,-1,0,1): 35876, (-1,0,0,-1): 1325415,
    (-1,0,0,1): 835947, (-1,1,1,2): 4597968, (0,1,1,0): 1254178,
}

def need(ok, why):
    if not ok:
        raise ValueError(why)

def certify(weights):
    need(len(weights) == 11 and all(type(t) is int and t > 0 for t in weights.values()), "weights")
    pairs = list(combinations(range(4), 2))
    R = [tuple(x*(k==i)+y*(k==j) for k in range(4))
         for i,j in pairs for x,y in product((1,-1), repeat=2)]
    A = fmpz_mat(R)
    dots = A*A.transpose()
    eye = fmpz_mat([[int(i==j) for j in range(4)] for i in range(4)])
    need(A.transpose()*A == 12*eye, "frame")
    E = [(i,j) for i,j in combinations(range(24),2) if dots[i,j] == 1]
    need(len(E) == 96, "edges")
    S = E + [(i,) for i in range(24)]
    # x=(eta,u). T x consists of p_i=2u_i-(R_i.u_i)R_i.
    T = fmpz_mat(96,120)
    rot = fmpz_mat(96,6)
    for i,r in enumerate(R):
        for a in range(4):
            for b in range(4):
                T[4*i+a,24+4*i+b] = 2*(a==b)-r[a]*r[b]
        for j,(a,b) in enumerate(pairs):
            rot[4*i+a,j],rot[4*i+b,j] = r[b],-r[a]
    need(rot.transpose()*rot == fmpz_mat([[24*(i==j) for j in range(6)] for i in range(6)]), "rotation")
    G = T.transpose()*T
    P = rot.transpose()*T
    J = fmpz_mat([[int(i<24 and j<24) for j in range(120)] for i in range(120)])
    B = fmpz_mat(120,96)
    D = fmpz_mat(120,120)
    for f,(i,j) in enumerate(E):
        D[f,i] = D[f,j] = 1
        for a in range(4):
            B[f,4*i+a],B[f,4*j+a] = R[j][a],R[i][a]
    for i in range(24):
        D[96+i,i] = 2
    D = D-B*T
    # Build every cross key independently of row order.
    def key(a,b):
        return min(tuple(int(dots[i,j]) for i in s for j in t)
                   for c,d in ((a,b),(b,a))
                   for s,t in product(permutations(c),permutations(d)))
    K = [[key(a,b) for b in S] for a in S]
    M = fmpz_mat([[weights.get(k,0) for k in row] for row in K])
    keys = set(k for row in K for k in row)
    need(len(keys)==27 and set(weights)<=keys and M == M.transpose(), "keys")
    need(sum(M[i,j]!=0 for i in range(120) for j in range(i+1))==2424, "support")
    N = (229200000*J - 60000000*G + 2500000*P.transpose()*P - 3*D.transpose()*M*D)
    need(N == N.transpose(), "symmetry")
    def nullity(matrix):
        coeff = (-matrix).charpoly().coeffs()
        if coeff[-1] != 1 or min(coeff)<0:
            return None
        return next(i for i,x in enumerate(coeff) if x)
    need(nullity(N)==30,"PSD rank")
    N[0,0]=-1
    need(nullity(N) is None,"corrupted diagonal")
    print("AMBIENT tangent PSD 120 rank 90, support 2424, keys 27, indefinite control rejected")

def source_free_constants():
    s=Q(1,10000)
    y=Q(187,1000)
    loss=400-1146*s-1819*y
    need(loss>59 and 4*loss>191, "tangent closure")
    need(1+4*(4+2*s)<25, "physical matching")
    need(Q(14,5)**2<8<Q(283,100)**2, "rim")
    need(Q(383,100)**4<216, "ball count")
    need(191*Q(25,2)**3*s**2<Q(4,1000), "outer cubic gain")
    need(Q(36,10)*(1-Q(5,4)*s)-Q(4,1000)>Q(123,100), "strict loss")
    print("CLOSURE sigma <= 1/10000, d <= 2 sigma, physical <= 5 sigma")

if __name__ == "__main__":
    try:
        certify({**TOMAR, (0,): Q(1,2)})
    except ValueError as ex:
        need(str(ex)=="weights","control")
    else:
        raise ValueError("nonintegral control")
    certify(TOMAR)
    source_free_constants()
    print("PASS AMBIENT TANGENT")
