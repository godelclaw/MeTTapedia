"""A three-round lower bound and a constructive bond on punctured spheres.

The exterior is the live part of the sphere after deleting the triangle.
All six labelled rim sites remain. Run without Python optimization.
"""

from itertools import product

from batch_distance import bit, parts, restore, two_rounds
from phase_contacts import START
from triangle_contacts import (build, check_separators, check_sphere, fills,
                               proper, reach, switch)


def sphere(flips, degrees):
    faces, _ = build(START + (("01111", "2013"), ("1011", "032")), "1")
    f = set(map(frozenset, faces))
    for u, v, x, y in flips:
        assert all({x, y} - a for a in f)
        for i in (x, y):
            f.remove(frozenset((u, v, i)))
        for i in (u, v):
            f.add(frozenset((x, y, i)))
    full = check_sphere([tuple(a) for a in f], degrees)
    check_separators(full)
    live = set(range(len(full)-3))
    g = {i: live & full[i] for i in live}
    assert restore(g) == full
    return full, g


def trapped_for_two(full, g, p, counts):
    assert proper(g, p) and p[:6] == (0, 1, 2)*2
    for d, n in zip((3, 1, 2), counts, strict=True):
        assert two_rounds(full, g, p, d) == (n, 0)


def frozen():
    flips = ((22, 23, 7, 37), (28, 29, 13, 42),
             (24, 38, 23, 39), (52, 57, 51, 53))
    full, g = sphere(flips, {5: 26, 6: 22, 7: 12, 8: 1})
    p = tuple(map(int, "0120121323031321323130210120210201023032310312310210212023"))
    trapped_for_two(full, g, p, (32, 32, 32))
    for d in (1, 2, 3):
        cc = list(parts(g, p, d))
        assert len(cc) == 3 and all(min(a) < 6 for a in cc)
        # Even allowing a global palette change, preserving opposite
        # equalities in a round forces a global change on the live graph.
        for flags in product(range(2), repeat=3):
            mask = {v: b for a, b in zip(cc, flags, strict=True) for v in a}
            q = tuple(p[i] ^ (d*mask[i]) for i in range(len(p)))
            assert proper(g, q)
            if q[:3] == q[3:6]:
                assert all(q[i] == q[j] for i in g for j in g if p[i] == p[j])
    r = p
    for seed, colour in ((0, 1), (1, 2), (1, 3)):
        r, _ = switch(g, r, seed, colour)
    assert r[:6] == (1, 3, 0, 2, 1, 3)
    assert proper(full, r+(2, 3, 0))
    print("Three rounds are necessary and sufficient on the modified sphere.")


ROWS = {"001010": [(2, 4)], "001101": [(2, 5)], "010001": [(0, 3)],
        "010110": [(1, 4)], "010101": [(0, 2), (2, 4), (1, 5)]}


def bond(g, p):
    cc = list(parts(g, p, 3))
    for flags in product(range(2), repeat=len(cc)-1):
        y = {i: b ^ (p[i] != p[min(a)])
             for a, b in zip(cc, (0,) + flags, strict=True) for i in a}
        key = "".join(str(y[i]) for i in range(6))
        for i, j in ROWS.get(key, ()):
            a = reach(g, i, {v for v in g if y[v] == y[i]})
            if j in a:
                continue
            b = reach(g, j, set(g) - a)
            assert reach(g, i, set(g)-b) == set(g)-b
            assert sum((k in b) != ((k+1) % 6 in b) for k in range(6)) == 2
            assert all(y[v] != y[w] for v in g for w in g[v]
                       if p[v] ^ p[w] == 3 or (v in b) != (w in b))
            # The same bit labels satisfy the row pins, all old
            # direction-3 edges and all crossing edges.
            q = tuple(h ^ (3*y[v]) for v, h in enumerate(bit(3, p)))
            assert proper(g, q)
            assert all(len({q[v] ^ p[v] for v in c}) == 1 for c in cc)
            r, changed = switch(g, q, i, q[i] ^ 1)
            assert changed == a and fills(r)
            yield key, (i, j), r, fills(r)[0]


def prepared():
    full, g = sphere((), {5: 24, 6: 27, 7: 9, 9: 1})
    p = tuple(map(int, "0120121232030121323102301321230201030132030132313213132120"))
    trapped_for_two(full, g, p, (64, 64, 128))
    assert not list(bond(g, p))
    q, part = switch(g, p, 14, 3)
    assert min(part) >= 6 and q[:6] == p[:6]
    key, pair, r, patch = next(bond(g, q))
    assert (key, pair) == ('001101', (2, 5))
    assert proper(full, r + patch)
    print("Prepared bond", key, pair, r[:6], patch)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    frozen()
    prepared()
