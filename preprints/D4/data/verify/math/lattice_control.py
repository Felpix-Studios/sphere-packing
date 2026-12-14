"""Small exact controls for the normalization of the finite volume theorem.

Run from the project root without arguments. This tests the extremizer and
the decimal comparisons, not the universal signs or the archived replays.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys


def need(ok, label):
    if not ok:
        raise ValueError(label)


def diff(p, q):
    return tuple(x - y for x, y in zip(p, q, strict=True))


def norm2(x):
    return sum(a * a for a in x)


def contact(p, q):
    return norm2(diff(p, q)) == 4


def determinant(rows):
    total = 0
    for order in permutations(range(4)):
        term = 1
        for i, j in enumerate(order):
            term *= rows[i][j]
            for k in order[:i]:
                if k > j:
                    term = -term
        total += term
    return total


def check(data, apex_count=2, edge_rate=Q(1, 3), vertex_rate=12):
    need(type(apex_count) is int and apex_count > 0 and type(edge_rate) is Q
         and edge_rate > 0 and type(vertex_rate) is int and vertex_rate > 0, "rates")
    need(all(type(p) is tuple and len(p) == 4 and all(type(v) is int for v in p)
             and all(v % 2 == p[0] % 2 for v in p) and norm2(p) <= 8 for p in data), "sites")
    need(len(data) == len(set(data)) == 49, "inventory")
    o = (0,) * 4
    near = [p for p in data if norm2(p) == 4]
    rim = [p for p in data if norm2(p) == 8]
    need(o in data and len(near) == len(rim) == 24, "shells")
    need(all(norm2(diff(p, q)) >= 4 for p, q in combinations(data, 2)), "separation")

    # The axis inequalities force |z_i| <= 1, the sign inequalities
    # force sum |z_i| <= 2. Equality in sum z_i^2 = 2 forces integral coordinates.
    holes = [z for z in product((-1, 0, 1), repeat=4) if norm2(z) == 2]
    need(len(holes) == 24, "hole count")
    ties = {}
    for z in holes:
        need(min(norm2(diff(p, z)) for p in data) == 2, "visible")
        t = {p for p in data if norm2(diff(p, z)) == 2}
        need(len(t) == 8 and o in t and len(t.intersection(near)) == 6, "cutoff tie")
        need(all(sum(contact(p, q) for q in t) == 6 for p in t), "orthoplex")
        ties[z] = t

    # All labels through the origin have pairwise squared distances < 8.
    # A contact clique with k <= 4 is regular, of circumradius squared 2(k-1)/k.
    stars = {k: [p for p in combinations(near, k - 1)
                 if all(contact(x, y) for x, y in combinations(p, 2))] for k in range(1, 6)}
    need([len(stars[k]) for k in range(1, 6)] == [1, 24, 96, 96, 0], "labels")
    through = Counter()
    uses = Counter()
    volumes = []
    for triple in stars[4]:
        cell = (o,) + triple
        ends = [z for z in holes if set(cell) <= ties[z]]
        need(len(ends) == apex_count, "visible endpoints")
        through.update(triple)
        uses.update(ends)
        for z in ends:
            det = abs(determinant([diff(p, z) for p in cell]))
            need(det == 4, "pyramid")
            volumes.append(Q(det, 24))
    need(through == Counter({p: 12 for p in near}) and uses == Counter({z: 8 for z in holes}),
         "edge and hole incidences")
    # Dihedrals in units of pi. Pair probability is angle/2. The total
    # vertex fraction includes the uncharged orthant at the apex.
    total = (6 * Q(1, 2) + 4 * Q(1, 3)) / 4 - 1
    vertex = (total - Q(1, 16)) / 4
    edge = (Q(1, 2) + 2 * Q(1, 3)) / 4 - Q(1, 4)
    need(len(volumes) * vertex == 1 and
         all(apex_count * count * edge == 1 for count in through.values()), "angles")
    need(all(v - 4 * vertex_rate * vertex + 6 * edge_rate * edge == 0 for v in volumes), "score")
    need(sum(volumes) / 4 == vertex_rate - len(near) * edge_rate / 2 == 8, "per centre")

    # For every possible step g use only contacts at g which are already
    # present. A determinant-eight basis of this sublattice generates H.
    for g in near:
        known = [diff(p, g) for p in (o, *near) if contact(g, p)]
        need(len(known) == 9 and set(known) <= set(near), "transported contacts")
        need(any(abs(determinant(basis)) == 8 for basis in combinations(known, 4)), "propagation")

    # Test boundary directed vs. unordered contacts, including a puncture.
    edges = sum(contact(p, q) for p, q in combinations(data, 2))
    degrees = [sum(contact(p, q) for q in data) for p in data]
    need(sum(degrees) == 2 * edges and max(degrees) == 24, "finite degree")
    need(vertex_rate * len(data) - edge_rate * edges ==
         8 * len(data) + Q(sum(24 - k for k in degrees), 6), "finite account")
    cut = [p for p in data if p != o]
    removed = sum(contact(p, o) for p in cut)
    need(removed == 24 and Q(removed, 6) == 4, "full packing puncture deficit")
    return len(volumes), edges


def arctangent(n):
    # Alternating expansion at 1/n. The even number of terms ends below.
    lo = sum(Q((-1)**k, (2*k+1) * n**(2*k+1)) for k in range(24))
    return lo, lo + Q(1, 49 * n**49)


def reporting():
    a, b = arctangent(5)
    c, d = arctangent(239)
    lo, hi = (16*a-4*d)**2 / 16, (16*b-4*c)**2 / 16
    need(0 < 16*a-4*d < 16*b-4*c, "Machin interval")
    for x, y, bound in [
        (lo, hi, "0.61685027506808491"),
        (Q("0.624648842944199")-hi, Q("0.624648842944199")-lo, "0.00779856787611408"),
        (Q("0.6295201896614718")-hi, Q("0.6295201896614718")-lo, "0.01266991459338688"),
    ]:
        need(Q(bound) < x < y < Q(bound) + Q(1, 10**17), "decimal enclosure " + bound)
        print("open interval", bound, "+ (0, 1e-17)")


def main():
    need(len(sys.argv) == 1 and Path.cwd() == Path(__file__).resolve().parents[2], "run from project root")
    data = [p for p in product(range(-2, 3), repeat=4)
            if all(v % 2 == p[0] % 2 for v in p) and norm2(p) <= 8]
    pyramids, edges = check(data)
    print("contact pyramids", pyramids, "finite edges", edges, "propagation steps", 24)
    bad = [(data[:-1],), (data[:-1]+[data[0]],), ([(0, 0, 0, Q(3, 2))]+data[1:],),
           (data, 2.0), (data, 1), (data, 2, Q(1, 6)), (data, 2, Q(1, 3), 13)]
    for args in bad:
        try:
            check(*args)
        except ValueError:
            continue
        raise ValueError("corrupted lattice control passed")
    reporting()
    print("PASS_LATTICE_CONTROL sites=49 holes=24 contact_cells=96 volume=8 rejected=7")


if __name__ == "__main__":
    main()
