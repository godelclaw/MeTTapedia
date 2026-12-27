"""Finite controls for five slots and the fourteen-term upper bound."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from nine import mat, rank, s, shift, vector, w  # noqa: E402


def fourteen():
    # ChihweiLHBird, OpenGoat E3413609, multiplied by eight.
    coeffs = {
        "aaaaa": -8,
        "abaaa": 8,
        "aabba": -4,
        "aacca": -4,
        "baaab": 4,
        "caaac": 4,
        **dict.fromkeys("bbbcb bbcbb ccbbb ccccb bcbbc cbbcc cbcbc bcccc".split(), 1),
    }
    abc = {
        "a": w,
        "b": shift(w, 1),
        "c": tuple(a - b for a, b in zip(s, w, strict=True)),
    }
    actual = []
    for word, c in coeffs.items():
        blocks = [list(mat(abc[t])) for t in word]
        assert [vector(m) for m in blocks] == [abc[t] for t in word]
        blocks[0][0] = tuple(x * Q(c, 8) for x in blocks[0][0])
        assert all(t for b in blocks for r in b for t in r)
        actual.append(tuple(vector(m) for m in blocks))
    assert len(actual) == 14
    assert [rank(group) for group in zip(*actual, strict=True)] == [2] * 5
    for p in product(range(6), repeat=5):
        row = [prod(v[j] for v, j in zip(term, p, strict=True)) for term in actual]
        target = prod(s[j] for j in p)
        assert sum(row) == target
        assert all(row)
    print("fourteen terms, five two-dimensional local spans,", 6**5, "entries")


def profiles():
    # A target line contains up to three directions. Different target lines
    # permit simultaneous deletion of a direction on each.
    for n in range(11, 14):
        bound = n - 10
        choices = [
            v
            for d in (1, 2, 3)
            for v in combinations_with_replacement(range(1, bound + 1), d)
        ]

        def gen(total, left):
            if total == 0:
                yield ()
                return
            for i, g in enumerate(left):
                if sum(g) > total:
                    continue
                rest = [h for h in left[i:] if max(g) + max(h) <= n - 9]
                for tail in gen(total - sum(g), rest):
                    yield (g, *tail)

        count = Counter()
        for lines in gen(n, choices):
            assert len(lines) >= 3
            assert sum(map(len, lines)) >= 7
            assert max(map(sum, lines)) <= 9
            if max(map(sum, lines)) == 9:
                assert (
                    n == 13 and sorted(x for g in lines for x in g) == [1] * 4 + [3] * 3
                )
            count[sum(map(len, lines))] += 1
        print(n, "terms, profiles by direction count", dict(sorted(count.items())))


def same_class(m):
    # All local incidence patterns on two or three columns.
    # Up to a linear change and separate column scalings there are only
    # two configurations of three distinct directions, collinear or independent.
    a, b, c, d = (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)
    types = (
        [(a, a), (a, b)]
        if m == 2
        else [(a, a, a), (a, a, b), (a, b, a), (b, a, a), (a, b, c), (a, b, d)]
    )

    def at(cols):
        return rank(
            [tuple(prod(p) for p in product(*v)) for v in zip(*cols, strict=True)]
        )

    pair = {
        (i, j): at((x, y)) for i, x in enumerate(types) for j, y in enumerate(types)
    }
    count = 0
    for x in product(range(len(types)), repeat=4):
        if any(
            pair[x[0], x[j]] + pair[tuple(x[k] for k in (1, 2, 3) if k != j)] != m + 1
            for j in (1, 2, 3)
        ):
            continue
        if at([types[i] for i in x]) != m:
            continue
        count += 1
        if m == 2:
            assert sum(i != 0 for i in x) == 1
        else:
            assert any(pair[i, j] == 3 for i, j in combinations(x, 2))
    print(
        "multiplicity",
        m,
        "patterns meeting all equality and independence conditions",
        count,
    )


def splitting():
    # A product with two independent components loses two dimensions.
    one = (1, 1, 1, 1, 1, 1)
    c = [one, (1, 1, 1, 0, 0, 0), (0, 1, 2, 0, 0, 0), (0, 0, 0, 0, 1, 2)]

    def times(a, b):
        return [tuple(x * y for x, y in zip(u, v, strict=True)) for u in a for v in b]

    a = c[:3]
    b = [c[i] for i in [0, 1, 3]]
    assert rank(a) == rank(b) == 3
    d = times(a, b)
    assert rank(d) == rank(c) == rank([*d, *c]) == 4
    masks = []
    for z in product((0, 1), repeat=6):
        if rank(d + times([z], d)) == 4:
            masks.append(z)
    assert rank(masks) == 2 and len(masks) == 4
    print("disconnected product ranks 3, 3, 4 reduce the bound by two")


def quadratic():
    # A conic gives equality in the product inequality but has no separating cubic.
    t = range(8)
    rows = [[x**j for x in t] for j in range(3)]

    def times(a, b):
        return [[x * y for x, y in zip(u, v, strict=True)] for u in a for v in b]

    spike = [1] + [0] * 7
    square = times(rows, rows)
    cube = times(rows, square)
    assert rank(square) == 5 and rank(cube) == 7 and rank([*cube, spike]) == 8
    for i, j in combinations(t, 2):
        pts = [x for x in t if x not in (i, j)]
        assert rank([[r[x] for x in pts] for r in square]) == 5
    # The number seven in the retained off-target sites is essential.
    assert rank([r[1:] for r in cube]) == rank([r[:-1] for r in cube]) == 7
    off = [r.copy() for r in rows]
    off[-1][0] += 1
    assert rank(times(off, off)) == 6
    print("conic square/cube ranks 5/7, seven sites allow a cubic spike")


def distance():
    def times(a, b):
        return [[x * y for x, y in zip(u, v, strict=True)] for u in a for v in b]

    def keep(rows, t):
        return [[row[k] for k in t] for row in rows]

    for h in range(3, 10):
        t = range(h + 5)
        p = [[x**k for x in t] for k in range(h)]
        e = [int(x == 0) for x in t]
        q = [int(x < 2) for x in t]
        a = [v.copy() for v in p[:3]]
        a[2][0] = 1
        assert all(rank(keep(a, s)) == 3 for s in combinations(t, 3))
        cube = times(times(a, a), a)
        assert rank(cube + [e]) == rank(cube)
        two = p[:-1] + [q]
        one = p[:-1] + [e]
        # Check distance at least two by puncturing at every site.
        assert rank(two) == rank(one) == h
        assert all(rank(keep(two, [x for x in t if x != i])) == h for i in t)
        assert rank(keep(one, t[1:])) == h - 1
        assert rank(times(a, two)) == rank(times(a, p)) == h + 3
        assert rank(times(a, one)) == rank(times(p[:3], p)) == h + 2
    print("ranks h=3..9, sharp h+3 for distance two, h+2 for distance one")


if __name__ == "__main__":
    fourteen()
    profiles()
    same_class(2)
    same_class(3)
    quadratic()
    splitting()
    distance()
