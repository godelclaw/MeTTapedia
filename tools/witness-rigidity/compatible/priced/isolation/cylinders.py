"""Exhaustive clause perturbations and the dimension cost of a shared index."""

from collections import Counter
from itertools import product

from validity import sections


def first(mask):
    return mask & -mask


def hit(column, models):
    return (column & models).bit_count() == 1


def perturbations(n):
    points = 1 << n
    cube = (1 << points) - 1
    literals = [
        sum(1 << x for x in range(points) if (x >> i) & 1 == b)
        for i in range(n) for b in range(2)
    ]
    clauses = [(cube, (cube,))]
    for word in product((0, 1, None), repeat=n):
        rows = [literals[2*i+b] for i, b in enumerate(word) if b is not None]
        mask = 0
        for row in rows:
            mask |= row
        clauses.append((mask, rows))
    # A finite control can use a star of lines and its center as isolators.
    # Each nonempty subset either contains zero or meets a spoke off zero.
    star = {1 | (1 << i) for i in range(points)}
    windows = literals + [cube]
    restricted = {i & j & k for i in windows for j in windows for k in star}
    paired = {a | b for a in restricted for b in restricted}
    affine = set().union(*sections(n))
    assert restricted <= affine
    assert bool(paired - affine) == (n > 1)
    seen = Counter()
    for common in range(cube + 1):
        for (u, lu), (v, lv) in product(clauses, repeat=2):
            a, b = common & u, common & v
            if not (a and b):
                seen["unsatisfiable side"] += 1
                continue
            y = first(a & b or a)
            z = first(a & b or b)
            l = next(row for row in lu if row & y)
            r = next(row for row in lv if row & z)
            if a & b:
                seen["common"] += 1
                assert a & l & r == b & l & r == common & l & r
                f = next(t & l & r for t in star if hit(t & l & r, a))
                assert f in restricted
            else:
                seen["disjoint"] += 1
                assert b & l == a & r == 0
                left = next(t & l for t in star if hit(t & l, a))
                right = next(t & r for t in star if hit(t & r, b))
                f = left | right
            assert f in paired and hit(f, a) and hit(f, b)
    assert seen.total() == 2**points * (1 + 3**n)**2
    print("pairs", n, dict(seen), len(restricted), len(paired))


def two_prefixes(r):
    # A single common CNF can realize each relation (p implies tail = d).
    # Opposite unit clauses set p. Enumerate *all* affine columns.
    tails = 1 << r
    low = (1 << tails) - 1
    high = low << tails
    supports = {f >> tails for f in set().union(*sections(r+1)) if hit(f, low)}
    assert max(map(int.bit_count, supports)) == 1
    assert {1 << d for d in range(tails)} <= supports
    # One union of two affine sets handles every d at once.
    union = high | 1
    assert hit(union, low)
    assert all(hit(union, 1 << (tails+d)) for d in range(tails))
    assert high in set().union(*sections(r+1))
    print("two prefixes", r, "affine columns needed", tails, "unions needed", 1)


if __name__ == "__main__":
    for dim in (1, 2, 3):
        perturbations(dim)
        two_prefixes(dim)
