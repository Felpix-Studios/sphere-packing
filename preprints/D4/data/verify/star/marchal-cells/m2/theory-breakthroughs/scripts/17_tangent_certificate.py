"""Independent integer replay of Tomar Lemma 7.4 using only its eleven nonzero weights.

The published data are the file local_theorem/W3_pinned/e4_cert_l2.json in
Zenodo record 23720965. Here the weights use cross-Gram keys, independent of
the source's labelling, tangent basis, orbit enumeration and PSD verifier.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

from flint import fmpz_mat


# Weights multiplied by 10^7. The length of a key distinguishes its form types.
WEIGHTS = {
    (0,): 13104866,
    (-1,): 7531369,
    (1, 1): 5087436,
    (-1, -1): 71751,
    (-1, 1, 1, 2): 4597968,
    (0, 1, 1, 0): 1254178,
    (-1, -1, 0, 1): 35876,
    (-1, 0, 0, 1): 835947,
    (-1, 0, 0, -1): 1325415,
    (-2, -1, -1, -2): 7452289,
    (-2, -1, -1, 1): 7034059,
}


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cross_key(first, second, gram):
    orders = [(first, second)]
    if len(first) == len(second) == 2:
        orders.append((second, first))
    return min(tuple(gram[i][j] for i in left for j in right)
               for a, b in orders for left in permutations(a) for right in permutations(b))


def valid_weights(weights):
    return (len(weights) == 11
            and all(type(v) is int and v > 0 for v in weights.values())
            and all(len(k) in (1, 2, 4) and all(type(x) is int and -2 <= x <= 2 for x in k)
                    for k in weights))


def psd_nullity(matrix):
    if matrix.nrows() != matrix.ncols() or matrix != matrix.transpose():
        return None
    n = matrix.nrows()
    poly = matrix.charpoly()
    assert poly.degree() == n and poly[n] == 1
    # det(tI+matrix). A symmetric matrix has real eigenvalues, and a negative
    # eigenvalue would give a positive root of this monic polynomial.
    signed = [(-1)**(n-i) * poly[i] for i in range(n+1)]
    if any(x < 0 for x in signed):
        return None
    return next(i for i, x in enumerate(signed) if x)


def check():
    roots = [r for r in product((-1, 0, 1), repeat=4) if dot(r, r) == 2]
    gram = [[dot(r, s) for s in roots] for r in roots]
    edges = [(i, j) for i, j in combinations(range(24), 2) if gram[i][j] == 1]
    forms = [(i,) for i in range(24)] + edges
    assert len(roots) == 24 and len(edges) == 96
    assert valid_weights(WEIGHTS)
    assert not valid_weights({**WEIGHTS, (0,): Fraction(1, 2)})
    assert [sum(r[i]*r[j] for r in roots) for i in range(4) for j in range(4)] == [
        12 if i == j else 0 for i in range(4) for j in range(4)]

    count_keys = Counter()
    M = fmpz_mat(120, 120)
    nonzero = 0
    for i, first in enumerate(forms):
        for j in range(i, 120):
            key = cross_key(first, forms[j], gram)
            count_keys[key] += 1
            weight = WEIGHTS.get(key, 0)
            M[i, j] = M[j, i] = weight
            nonzero += bool(weight)
    assert len(count_keys) == 27 and set(WEIGHTS) <= set(count_keys) and nonzero == 2424

    # v_i = sqrt(2) times the tangent vector. Columns 3i,3i+1,3i+2
    # are an integral orthogonal basis of the space perpendicular to root i.
    bases = []
    G = fmpz_mat(96, 96)
    P = fmpz_mat(6, 96)
    for i, r in enumerate(roots):
        a, b = [j for j, x in enumerate(r) if x]
        basis = [tuple(r[b] if j == a else -r[a] if j == b else 0 for j in range(4))]
        basis.extend(tuple(int(j == k) for j in range(4)) for k in range(4) if r[k] == 0)
        bases.append(basis)
        for q, vec in enumerate(basis):
            assert dot(r, vec) == 0
            col = 3*i + q
            G[col, col] = dot(vec, vec)
            for k, (a, b) in enumerate(combinations(range(4), 2)):
                P[k, col] = vec[a]*r[b] - vec[b]*r[a]

    # D maps coefficients to twice the 120 cone slacks. J represents (sum eta)^2.
    D = fmpz_mat(120, 96)
    J = fmpz_mat(96, 96)
    for i in range(24):
        D[i, 72+i] = 2
        for j in range(24):
            J[72+i, 72+j] = 1
    for row, (i, j) in enumerate(edges, 24):
        D[row, 72+i] = D[row, 72+j] = 1
        for k in range(3):
            D[row, 3*i+k] = -dot(bases[i][k], roots[j])
            D[row, 3*j+k] = -dot(bases[j][k], roots[i])

    scale = 120000000
    residual = (scale*191//100)*J - (scale//2)*G + (scale//48)*(P.transpose()*P)
    residual -= 3*(D.transpose()*M*D)
    nullity = psd_nullity(residual)
    assert nullity == 6
    corrupted = fmpz_mat(residual)
    corrupted[0, 0] = -1
    assert psd_nullity(corrupted) is None
    print("27 cross-Gram types; 2424 nonzero upper entries; exact residual PSD, rank",
          96-nullity, "nullity", nullity)
    print("rejected nonintegral weight and indefinite corrupted certificate")


if __name__ == "__main__":
    check()
