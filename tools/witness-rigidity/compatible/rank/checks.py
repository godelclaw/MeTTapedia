"""Direct tests for minimum derivative rank on ternary letters."""

from collections import Counter
from itertools import product

T = range(3)
LETTERS = list(product(T, repeat=2))


def parity(c, d, x, y, z, u, v, w):
    # The radial sign is reversed at the second centre.
    odd = set()
    for slope, square, base, change in (
        (u, x*(y+z), 1, z), (v, y*(x+d*z), 1, c*z), (w, z*(x+d*y), 0, x+c*y)
    ):
        for sign in (-1, 1):
            label = (slope + sign*square) % 3
            if label and (base + sign*change) % 3:
                odd.symmetric_difference_update([label])
    return not odd


def triangle():
    # Allow all 3 x 3 linear changes of the radial reading.
    directions = [(1, 1, 0), (1, 2, 0)] + [
        (x, y, 1) for x, y in sorted(LETTERS, key=lambda a: a.count(0), reverse=True)
    ]
    total = []
    for c, d in LETTERS:
        matrices = list(product(T, repeat=9))
        counts = [len(matrices)]
        for x, y, z in directions:
            matrices = [
                m for m in matrices
                if parity(c, d, x, y, z, *(x*a+y*b+z*f for a, b, f in zip(m[::3], m[1::3], m[2::3])))
            ]
            counts.append(len(matrices))
        total.append(counts)
    report = [sum(col) for col in zip(*total)]
    print("Three-site candidates remaining", report)
    assert report[-1] == 0 and report[0] == 3**11


def local(t, y, s):
    if s < 3:
        return (((y-s*t)**2 - t*t) % 3,)
    a = 1 + (s-2)*t
    return (a*t % 3, a*y % 3)


def diff(x, y):
    return tuple((a-b) % 3 for a, b in zip(x, y))


def models():
    seen = Counter()
    for types in product(range(5), repeat=3):
        pos, neg = set(), set()
        for word in product(LETTERS, repeat=3):
            values = tuple(a for (t, y), s in zip(word, types) for a in local(t, y, s))
            (pos if all(t or not y for t, y in word) else neg).add(values)
        width = 3 + sum(s >= 3 for s in types)
        assert not pos & neg and len(pos) == 2**width
        assert len({diff(a, b) for a in pos for b in pos}) == 3**width
        between = {diff(a, b) for a in pos for b in neg}
        reverse = {diff((0,)*width, a) for a in between}
        assert len(between | reverse) == 3**width - 1
        seen[width] += 1
    print("Products by dimension", dict(sorted(seen.items())))


def rank(rows):
    basis = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            t = a[i] % 3
            if t:
                if i not in basis:
                    basis[i] = [t*x % 3 for x in a]
                    break
                a = [x - t*y for x, y in zip(a, basis[i])]
    return len(basis)


def excess():
    pos, neg = set(), set()
    ranks = Counter()
    for t, y, s, z in product(T, repeat=4):
        value = ((t*t+s*s) % 3, (y*y+z*z) % 3, (t*y+s*z) % 3)
        (pos if (t or not y) and (s or not z) else neg).add(value)
        if t and s:
            ranks[rank([(2*t, 0, 2*s, 0), (0, 2*y, 0, 2*z), (y, t, z, s)])] += 1
    assert len(pos) == 10 and len(neg) == 5 and not pos & neg
    assert ranks == {2: 12, 3: 24}
    print("Boundary example", len(pos), len(neg), dict(sorted(ranks.items())))


if __name__ == "__main__":
    triangle()
    models()
    excess()
