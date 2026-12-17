#!/usr/bin/env python3
"""Exact path arithmetic for a local defect under the sixteen-path block.

The symbols are oriented link letters in a free group.  Integer linear
combinations record the unnormalized quaternion sums before taking polar
directions.  The corner box has one or two consecutive sites per coordinate
and stays separated in each doubled coordinate during the step.
"""

from collections import Counter
from itertools import product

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


if __name__ == "__main__":
    check_stars()
    check_boxes()
