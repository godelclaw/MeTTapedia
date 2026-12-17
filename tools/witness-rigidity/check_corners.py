"""Direct ternary affine hulls, graph extensions and signed NAND minors."""

from collections import Counter
from itertools import combinations, product

from spin_certificate import books, code
from spins import evaluate


def charts():
    for n, forms in enumerate(books()):
        if not 3 <= n <= 6:
            continue
        for form in forms:
            a, b = evaluate(n, form)
            support = [x for x in range(1 << n) if (a | b) >> x & 1]
            if 8*len(support) == 3*(1 << n):
                yield n, code(n, form), support


def box(n, support):
    """Check that the three good points give a substitution by signed bits."""
    answers = {}
    for c in support:
        for a, b in combinations(support, 2):
            if a == c or b == c or (a ^ c) & (b ^ c):
                continue
            y = a ^ b ^ c
            if y in support or y in answers:
                continue
            for i in range(n):
                pattern = tuple((x >> i) & 1 for x in (c, a, b, y))
                assert pattern in ((0, 0, 0, 0), (1, 1, 1, 1), (0, 1, 0, 1),
                                   (1, 0, 1, 0), (0, 0, 1, 1), (1, 1, 0, 0))
            answers[y] = a, b, c
    return set(answers)


def analyze(n, support):
    ground = range(1 << n)
    holes = set(ground) - set(support)
    masks = set()
    for row in product(range(3), repeat=n):
        if next((a for a in row if a), 0) != 1:
            continue
        values = [sum(a for i, a in enumerate(row) if (x >> i) & 1) % 3 for x in ground]
        seen = {values[x] for x in support}
        if len(seen) == 1:
            holes.intersection_update(x for x in ground if values[x] in seen)
        elif len(seen) == 2:
            masks.add(frozenset(x for x in ground if values[x] in seen))
    corners = box(n, support)
    assert corners <= holes
    # All intersections of sets of surviving holes. Adding a reading kills
    # exactly the patterns where that affine function would have value zero.
    possible = {frozenset(holes)}
    for mask in masks:
        possible |= {s & mask for s in possible}
    for live in possible:
        assert not live or live & corners
    for x in holes - corners:
        survive = set(corners)
        for mask in masks:
            if x in mask:
                survive.intersection_update(mask)
        assert survive
    return holes - corners, len(possible), len(holes), len(corners)


def twins(support):
    for x, a, b, c, u, v, w in ((2, 5, 22, 23, 20, 1, 17), (29, 5, 8, 9, 1, 20, 17)):
        assert {a, b, c, u, v, w} <= set(support)
        assert x not in support and 4 not in support
        for i in range(5):
            def bit(y):
                return (y >> i) & 1

            assert bit(4) == bit(a) + bit(b) - bit(c) == bit(u) + bit(v) - bit(w)
            assert bit(x) == (bit(a) + bit(c) + bit(u) + bit(w)) % 3


def main():
    stats = Counter()
    for n, name, support in charts():
        stats["orbits"] += 1
        exceptional, count, holes, corners = analyze(n, support)
        stats["intersections"] += count
        stats["holes"] += holes
        stats["corners"] += corners
        if exceptional:
            assert name == 0x8898d9daa2e3 and exceptional == {2, 29}
            twins(support)
        for j in range(n):
            # Use coordinate j as the fixed positive reference.
            projected = [x % (1 << j) + ((x >> (j+1)) << j)
                         for x in support if not x >> j & 1]
            _, count, _, _ = analyze(n-1, projected)
            stats["references"] += 1
            stats["intersections"] += count
    assert stats["orbits"] == 11 and stats["holes"] - stats["corners"] == 2
    print(dict(stats))


if __name__ == "__main__":
    main()
