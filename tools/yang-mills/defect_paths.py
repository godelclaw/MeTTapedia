#!/usr/bin/env python3
"""Exact local defect arithmetic for binary and odd centered blocks.

The symbols are oriented link letters in a free group.  Integer linear
combinations record the quaternion sums before taking polar directions. The binary
box has one or two consecutive sites per coordinate and stays separated in
each split coordinate. The centered checks use ordered, signed connectors.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product

axes = range(4)
steps = tuple(product(axes, (1, -1)))
bits = tuple(product((0, 1), repeat=4))


def shift(x, i, sign):
    return tuple(x[j] + sign * (i == j) for j in axes)


def path(c, i, sign, e):
    """Visit a translated path from c toward c + sign e_i in either direction."""
    x = tuple(2 * y for y in c)
    yield x
    for j in axes:
        if e[j]:
            x = shift(x, j, 1)
            yield x
    for _ in range(2):
        x = shift(x, i, sign)
        yield x
    for j in reversed(axes):
        if e[j]:
            x = shift(x, j, -1)
            yield x
    assert x == tuple(2 * y for y in shift(c, i, sign))


def reduce_word(raw):
    out = []
    for h in raw:
        if out and h == -out[-1]:
            out.pop()
        else:
            out.append(h)
    return tuple(out)


def word(vertices, center, fixed):
    labels = {}
    for j, s in steps:
        if (j, s) != fixed:
            y = shift(center, j, s)
            name = 2 * j + (1 if s == 1 else 2)
            labels[center, y], labels[y, center] = name, -name
    return reduce_word(labels[x, y] for x, y in zip(vertices, vertices[1:])
                       if (x, y) in labels)


def star(delta, i, sign):
    """Formula at a single occupied vertex in the origin cell."""
    k = max((i for i in axes if delta[i]), default=-1)
    fixed = (k, -1) if k >= 0 else None

    def unit(j, s):
        return () if (j, s) == fixed else (2 * j + (1 if s == 1 else 2),)

    def connector(e):
        if delta[:k + 1] == e[:k + 1]:
            for j in axes:
                if j > k and e[j]:
                    return unit(j, 1)
        return ()

    base = Counter(connector(e) for e in bits if e != delta)
    result = base.copy()
    result[unit(i, sign)] += 1
    if delta[i] == (sign == 1):
        a = connector(shift(delta, i, -sign))
        result[a] -= 1
        result[reduce_word(a + tuple(-x for x in unit(i, -sign)) + unit(i, sign))] += 1
    assert min(result.values()) >= 0
    return fixed, base, +result


def active(delta, i, sign):
    """Unfixed input letters, using the same left multiplier on all eight rows."""
    head = 2 if delta[0] else 1
    expected = Counter({(head,): 8, (3,): 4, (5,): 2, (7,): 1})
    v = 2 * i + (1 if sign == 1 else 2)
    if i == 0 and v == head or i > 0 and sign == 1:
        expected[v,] += 1
    else:
        expected[v,] += 2
        expected[head if i == 0 else 2 * i + 1,] -= 1
    return expected


def check_stars():
    for delta in bits:
        for i, sign in steps:
            fixed, base, predicted = star(delta, i, sign)
            paths = [tuple(path((0,) * 4, i, sign, e)) for e in bits]
            actual = Counter(word(p, delta, fixed) for p in paths)
            assert predicted == actual
            assert sum(base.values()) == 15
            if any(delta[1:]):
                assert 2 * base[()] - 15 >= 9
            else:
                rotation = (2,) if delta[0] else ()
                actual = Counter(reduce_word(rotation + word(p, delta, None)) for p in paths)
                assert actual == active(delta, i, sign)
    print("verified 16 site residues x 8 orientations x 16 ordered paths")


def check_critical_rows():
    """Keep arbitrary link letters in the tail. Each coefficient acts on the right."""
    for x in ((0, 0, 0, 0), (1, 0, 0, 0)):
        for i in (1, 2, 3):
            counts = Counter()
            for e in bits:
                vertices = list(path((0,) * 4, i, 1, e))
                if x[0]:
                    # Prepend the head rotation and cancel the immediate reversal.
                    vertices = ([x] + vertices if not e[0] else vertices[1:])
                assert vertices[0] == x and x not in vertices[1:]
                j = next(j for j in axes if x[j] != vertices[1][j])
                assert vertices[1] == shift(x, j, -1 if j == 0 and x[0] else 1)
                counts[j] += 1
            assert counts == Counter({0: 8, 1: 4, 2: 2, 3: 1}) + Counter({i: 1})
    print("verified critical transverse rows with all exterior letters retained")


def check_boxes():
    # State 2 is the split at -1,0.  State 0 or 1 is the residue of a singleton.
    nout, nshared = 0, 0
    for state in product((0, 1, 2), repeat=4):
        sites = dict()
        for c in product(*[(-1, 0) if s == 2 else (0,) for s in state]):
            sites[c] = tuple(x if s == 2 else s for x, s in zip(c, state))
        cluster = set(sites.values())
        for c, x in sites.items():
            for i, sign in steps:
                dest = shift(c, i, sign)
                shared_paths = 0
                for e in bits:
                    p = tuple(path(c, i, sign, e))
                    assert all(tuple(t // 2 for t in y) in {c, dest} for y in p)
                    shared = [(y, z) for y, z in zip(p, p[1:])
                              if y in cluster and z in cluster]
                    if dest not in sites:
                        assert cluster.intersection(p) <= {x}
                        assert not shared
                    else:
                        assert cluster.intersection(p) <= {x, sites[dest]}
                        assert shared in ([], [(x, sites[dest])])
                        shared_paths += bool(shared)
                if dest in sites:
                    assert shared_paths == 2
                    nshared += 1
                else:
                    nout += 1
    print(f"verified 81 corner boxes, {nout} exterior and {nshared} internal oriented rows")


def centered(side, i, sign, t, order):
    """Path from the origin to the next center with displacement t."""
    x = (0,) * 4
    vertices = [x]
    for j in order:
        for _ in range(abs(t[j])):
            x = shift(x, j, 1 if t[j] > 0 else -1)
            vertices.append(x)
    assert x == t
    start = len(vertices) - 1
    for _ in range(side):
        x = shift(x, i, sign)
        vertices.append(x)
    for j in reversed(order):
        for _ in range(abs(t[j])):
            x = shift(x, j, -1 if t[j] > 0 else 1)
            vertices.append(x)
    assert x == tuple(side * sign * (i == j) for j in axes)
    return vertices, start


def check_centered(side):
    radius = side // 2
    assert side == 2 * radius + 1 and radius >= 1
    baseline = (side ** 4 - 1) // 8
    origin = (0,) * 4
    translations = tuple(product(range(-radius, radius+1), repeat=4))
    orders = tuple(permutations(axes))
    count = len(translations) * len(orders)
    worst = 0
    for i, sign in steps:
        incidence, crossing, central = Counter(), Counter(), Counter()
        for t, order in product(translations, orders):
            v, start = centered(side, i, sign, t, order)
            # Every visit to a noncentral vertex in the first cell is
            # internal to this path, giving two successive incident edges.
            initial = [x for x in v if max(map(abs, x)) <= radius]
            assert initial == v[:len(initial)] and initial.count(origin) <= 2
            incidence.update(initial)
            assert start <= len(initial) - 1 < start + side
            crossing[initial[-1]] += 1
            q = word(v, origin, None)
            assert len(q) == 1
            central.update(q)
        del incidence[origin]
        worst = max(worst, max(incidence.values()))
        assert max(crossing.values()) == count // side**3 and len(crossing) == side**3
        # Each nonzero displacement contributes one initial departure.
        head = 2 * i + (1 if sign == 1 else 2)
        other = 2 * i + (2 if sign == 1 else 1)
        assert all(central[k] == len(orders) *
                   (baseline + (radius+1) * (k == head) - radius * (k == other)) for k in range(1, 9))
    ratio = Fraction(worst, count)
    assert ratio <= Fraction(1, 8) + Fraction(1, side**3) < Fraction(1, 6)
    print(f"verified {8 * count} paths of side {side}, worst noncentral visits {ratio}, "
          f"intercell crossing fraction 1/{side**3}, central weights "
          f"{baseline + radius + 1}, {baseline - radius} and six copies of {baseline}")


if __name__ == "__main__":
    check_stars()
    check_critical_rows()
    check_boxes()
    check_centered(3)
    check_centered(5)
