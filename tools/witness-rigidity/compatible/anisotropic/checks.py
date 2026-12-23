"""Direct parity counts and the complete one-letter control up to a change of outputs."""

from collections import Counter
from itertools import combinations, product

T = range(3)


def even(y, a, b, z, p, q, r):
    # At (1,y) read both shifts using the same two vertical tests.
    odd = set()
    for sign in (-1, 1):
        for u, v in (
            (p + sign*(1+y), 1 + sign*b*(1+y)),
            (q + sign*y*(1+y), 1 + sign*b*(1+y)),
            (r + sign*a, sign*z),
        ):
            if u % 3 and v % 3:
                odd.symmetric_difference_update({u % 3})
    return not odd


def activity():
    seen = [set(), set(), set()]
    counts = Counter()
    for y, a, z, t, p, q, r in product(T, repeat=7):
        if not a:
            continue
        tests = even(y, a, 0, z, p, q, r), even(y, a, 1, t, p, q, r)
        for i, good in enumerate([all(tests), *tests]):
            if good:
                seen[i].add((y, z))
        if all(tests):
            counts[y] += 1
    assert seen[0] == {(0, 1), (0, 2), (1, 0), (2, 0)}
    survivors = [sum(all((s, (x+s*y) % 3) in pairs for s in T)
                     for x, y in product(T, repeat=2)) for pairs in seen]
    print("Passing comparisons by shift", sorted(counts.items()))
    print("Affine functions with both tests, first only, second only", survivors)
    assert survivors[0] == 0 and min(survivors[1:]) > 0


def spaces():
    # Reduced row echelon matrices in five columns, including the zero space.
    for d in range(6):
        for pivots in combinations(range(5), d):
            free = [(i, j) for i, k in enumerate(pivots)
                    for j in range(k+1, 5) if j not in pivots]
            for values in product(T, repeat=len(free)):
                rows = [[int(j == k) for j in range(5)] for k in pivots]
                for (i, j), v in zip(free, values):
                    rows[i][j] = v
                yield rows


def one_letter():
    counts = Counter()
    total = 0
    for rows in spaces():
        total += 1
        good, bad = set(), set()
        for t, y in product(T, repeat=2):
            w = tuple((a*t + b*y + c*t*t + d*t*y + e*y*y) % 3 for a, b, c, d, e in rows)
            (good if t or not y else bad).add(w)
            if t:
                u = tuple((a + 2*c*t + d*y) % 3 for a, b, c, d, e in rows)
                v = tuple((b + d*t + 2*e*y) % 3 for a, b, c, d, e in rows)
                if any((x*z - w*h) % 3 for x, w in zip(u, v) for h, z in zip(u, v)):
                    break
        else:
            if good & bad:
                continue
            vertical = all(not b for a, b, c, d, e in rows)
            assert vertical == all(not a and not b for a, b, c, d, e in rows)
            assert vertical == any(e for a, b, c, d, e in rows)
            if vertical:
                assert len(good) == 2 and len(rows) == 1
            counts[len(rows), len(good)] += 1
    assert total == 2664 and counts == {(1, 2): 3, (2, 4): 2}
    print("Row spaces", total, "survivors by (output dimension, legal count)", sorted(counts.items()))


if __name__ == "__main__":
    activity()
    one_letter()
