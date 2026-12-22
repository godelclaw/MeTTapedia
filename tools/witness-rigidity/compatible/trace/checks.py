"""Direct tests of fibre sums and exhaustive small separating maps.

The two-site check uses the symmetry theorem to discard linear terms.
No dependencies outside the standard library.
"""

from itertools import combinations_with_replacement, product
from random import Random


def trits(n):
    return product(range(3), repeat=n)


def good(x):
    return all(x[i] or not x[i + 1] for i in range(0, len(x), 2))


def projective(x):
    return next((t for t in x if t), 0) == 1


def values(x):
    return tuple((a * b) % 3 for a, b in combinations_with_replacement(x, 2))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def check_rows(rows, n):
    fibres = {}
    for x in trits(2*n):
        y = tuple(dot(row, x + values(x)) for row in rows)
        fibres.setdefault(y, []).append(x)
    assert len(fibres) == 3**n
    assert len({len(a) % 3 for a in fibres.values()}) == 1
    for a in fibres.values():
        assert len(a) % 3
        assert all(sum(col) % 3 == 0 for col in zip(*a))
        assert len({good(x) for x in a}) == 1
    return sum(good(a[0]) for a in fibres.values())


def one_site():
    hits = 0
    for c in trits(5):
        sets = [set(), set()]
        for x in trits(2):
            sets[good(x)].add(dot(c, x + values(x)))
        if sets[0].isdisjoint(sets[1]):
            assert c[:2] == (0, 0)
            assert check_rows([c], 1) == 2
            hits += 1
    assert hits == 6
    # Appending a free coordinate preserves separation and destroys evenness.
    images = [set(), set()]
    for t, y in trits(2):
        images[good((t, y))].add(((y*y - t*t) % 3, y))
    assert images[0].isdisjoint(images[1])
    assert images[0] == {(1, 1), (1, 2)}
    print("one-site scalar separators", hits)


def two_sites():
    # One row from each line. A forbidden cross-pair imposes a linear condition
    # on rows. For each row precompute the other rows that repair all collisions.
    rows = [r for r in trits(10) if projective(r)]
    assert len(rows) == 29524
    points = [x for x in trits(4) if not any(x) or projective(x)]
    pos = [values(x) for x in points if good(x)]
    neg = [values(x) for x in points if not good(x)]
    assert (len(pos), len(neg)) == (25, 16)
    differences = {tuple((a - b) % 3 for a, b in zip(x, y)) for x in pos for y in neg}
    # For each difference, a bit mask records the rows detecting it.
    masks = []
    for d in sorted(differences):
        bits = bytearray((len(rows) + 7) // 8)
        for i, row in enumerate(rows):
            if dot(d, row):
                bits[i // 8] |= 1 << (i % 8)
        masks.append(int.from_bytes(bits, "little"))
    hits = 0
    for i, a in enumerate(rows):
        choices = (1 << len(rows)) - (1 << (i + 1))
        for mask in masks:
            if not (mask >> i) & 1:
                choices &= mask
                if not choices:
                    break
        while choices:
            bit = choices & -choices
            b = rows[bit.bit_length() - 1]
            assert check_rows([(0,)*4 + a, (0,)*4 + b], 2) == 4
            assert all(row[k] == 0 for row in (a, b) for k in (2, 3, 5, 6))
            hits += 1
            choices ^= bit
    # Four lines in each two-dimensional span give six unordered pairs.
    assert hits == 54
    print("two-site pairs of lines, separating spans", hits, hits // 6)


def grid_check():
    # Tree of reduced evaluations. The inverse of the three-point interpolation
    # matrix sends (v0,v1,v2) to (v0, v2-v1, -v0-v1-v2).
    def degree(v):
        if len(v) == 1:
            return 0 if v[0] % 3 else -100
        return max(i + degree(q) for i, q in enumerate((
            v[::3], [(c-b) % 3 for b, c in zip(v[1::3], v[2::3])],
            [(-a-b-c) % 3 for a, b, c in zip(v[::3], v[1::3], v[2::3])])))

    rng = Random(31)
    count = 0
    for n, r in ((3, 1), (4, 2), (5, 3), (6, 3)):
        for _ in range(8):
            rows = [[rng.randrange(3) for _ in range(1+n+n*(n+1)//2)] for _ in range(r)]
            images = {x: tuple(dot(a, (1,) + x + values(x)) for a in rows) for x in trits(n)}
            for d in range(5):
                for indices in combinations_with_replacement(range(n), d):
                    sums = dict.fromkeys(trits(r), 0)
                    for x, y in images.items():
                        v = 1
                        for i in indices:
                            v *= x[i]
                        sums[y] += v
                    assert degree(list(sums.values())) <= (d + 4*r - 2*n) // 2
                    count += 1
    print("pushforward degree checks", count)


if __name__ == "__main__":
    one_site()
    two_sites()
    grid_check()
