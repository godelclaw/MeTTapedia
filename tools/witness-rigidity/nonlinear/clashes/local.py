"""Direct checks of vertical collisions, regularity and the equality argument."""

from collections import Counter
from itertools import product

F = range(3)
plane = tuple(product(F, repeat=2))


def sub(a, b):
    return tuple((i-j) % 3 for i, j in zip(a, b, strict=True))


def negate(a):
    return tuple(-i % 3 for i in a)


def legal(x, y):
    return all(i or not j for i, j in zip(x, y, strict=True))


def row_cases():
    # Build every partition by adding one scalar quadratic at a time.
    # Record one actual map, so affine direction counts can be checked.
    empty = ((),) * len(plane)
    parts = {frozenset([frozenset(range(9))]): empty}
    for a, b, c, d, e in product(F, repeat=5):
        val = tuple((a*x+b*y+c*x*x+d*x*y+e*y*y) % 3 for x, y in plane)
        for old in tuple(parts.values()):
            table = tuple(t+(v,) for t, v in zip(old, val, strict=True))
            rows = {}
            for i, color in enumerate(table):
                rows.setdefault(color, set()).add(i)
            parts.setdefault(frozenset(map(frozenset, rows.values())), table)
    valid = checked = 0
    for table in parts.values():
        p = dict(zip(plane, table, strict=True))
        if p[0, 0] in [p[0, 1], p[0, 2]]:
            continue
        valid += 1
        many = {p[x, y] for x, y in plane if x or not y}
        assert 3 <= 2*len(many)
        counts = [sum(p[x, y] == p[x, (y+d) % 3]
                      for x, y in plane if x) for d in F]
        assert sum(counts) <= 12
        full = Counter(p[x, y] for x, y in plane if x)
        all_rows = sum(sum(n*n for n in Counter(p[x, y] for y in F).values()) for x in F)
        assert 3*sum(n*n for n in full.values()) <= 4*all_rows
        assert all_rows <= 15 and 9 <= 5*len(many)
        # Couple to every scalar list with one trit per row, testing the
        # product inequality directly even when there is no cover.
        if len(p[0, 0]) != 1:
            continue
        for a, b, c, d, e, f in product(F, repeat=6):
            hits = sum((a*x+b*z+c*x*x+d*x*z+e*z*z+f) % 3 == p[x, y][0]
                       for x, y in plane if x for z in F)
            energy = 5 if e else 9
            assert 3*hits*hits <= 4*all_rows*energy
            checked += 1
    assert len(parts) == 1242
    print("partitions", len(parts), "row-separating", valid, "coupled tests", checked)


def check_factorization(A):
    B = {t: sub(t, A[t]) for t in A}
    if len(set(A.values()))*len(set(B.values())) != len(A):
        return False
    middle = {sub(A[t], B[negate(t)]) for t in A}
    assert middle == A.keys()
    return True


def factors():
    polys = [tuple((a*x+b*y+c*x*x+d*x*y+e*y*y) % 3 for x, y in plane)
             for a, b, c, d, e in product(F, repeat=5)]
    split = nonlinear = 0
    for i, j in product(range(len(polys)), repeat=2):
        A = dict(zip(plane, zip(polys[i], polys[j]), strict=True))
        if check_factorization(A) and len(set(A.values())) == 3:
            split += 1
            nonlinear += (i % 27 != 0 or j % 27 != 0)
    assert nonlinear and nonlinear < split
    # Graph of an arbitrary cubic function of two trits.
    assert check_factorization({(x, y, z): (x, y, x*x*y % 3) for x, y, z in product(F, repeat=3)})
    print("quadratic maps", len(polys)**2, "balanced splits", split, "nonlinear", nonlinear)


def guard():
    def p(x, y):
        return x + (y[0],) + tuple(i*t % 3 for i in (x[0], y[0]-1) for t in y[1:])

    words = tuple(product(F, repeat=4))
    labels = {}
    collision = 0
    d = (0, 1, 1, 1)
    for x, y in product(words, repeat=2):
        good = legal(x, y)
        assert labels.setdefault(p(x, y), good) == good
        if p(x, y) == p(x, sub(y, d)):
            assert not good and x[0] == 0 and y[0] == 1
            collision += 1
    assert collision == 3**6  # codimension two, on support three
    x = (0,)*4
    assert len({sub(p(x, y), p(x, negate(y))) for y in words}) == 3**4
    print("guarded collision", collision, "regular at zero")

    # The antipodal hypothesis excludes componentwise squaring.
    assert 5**2 > 2*3**2
    # The numerical cutoff from squaring at half rate.
    assert 81**18 <= 4*75**18 and 81**19 > 4*75**19


if __name__ == "__main__":
    row_cases()
    factors()
    guard()
