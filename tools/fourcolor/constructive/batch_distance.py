"""Sharp round counts for four exteriors of a triangle of pentagons.

Run with assertions enabled. A round simultaneously switches any
subset of whole components of one nonzero Klein difference.
"""

from itertools import product

from phase_contacts import START, exterior
from triangle_contacts import component, proper, reroute, switch


def restore(g):
    n = len(g)
    full = {i: set(a) for i, a in g.items()}
    for j in range(3):
        v = n+j
        full[v] = {n+(j+1) % 3, n+(j+2) % 3}
        for w in (2*j, 2*j+1, (2*j+2) % 6):
            full[v].add(w)
            full[w].add(v)
    return full


def parts(g, p, d):
    unseen = set(g)
    while unseen:
        u = min(unseen)
        part = component(g, p, u, p[u] ^ d)
        assert part <= unseen
        yield part
        unseen -= part


def bit(d, p):
    return tuple(int(x not in (0, d)) for x in p)


def other(full, b):
    # Bipartition of the union of both side graphs, or a contradiction.
    y = [None] * len(full)
    for i in full:
        if y[i] is not None:
            continue
        y[i] = 0
        queue = [i]
        for j in queue:
            for k in full[j]:
                if b[k] != b[j]:
                    continue
                if y[k] is None:
                    y[k] = y[j] ^ 1
                    queue.append(k)
                elif y[k] == y[j]:
                    return None
    return tuple(y)


def two_rounds(full, g, c, d):
    # The next bit must separate every d-edge. Propagate its value
    # from one seed per component, fixing the first up to complement.
    cc = list(parts(g, c, d))
    tried = successes = 0
    for flags in product(range(2), repeat=len(cc)-1):
        exterior_cut = [None] * len(c)
        for part, value in zip(cc, (0,) + flags, strict=True):
            seed = min(part)
            for i in part:
                exterior_cut[i] = value ^ (c[i] != c[seed])
        assert all(exterior_cut[i] != exterior_cut[j] for i in g
                   for j in g[i] if c[i] ^ c[j] == d)
        for missing in product(range(2), repeat=3):
            b = tuple(exterior_cut) + missing
            tried += 1
            if other(full, b) is not None:
                successes += 1
    return tried, successes


def reconstruct(full, g, c, axes, cuts):
    # Include the deleted vertices as isolated sites until the last test.
    h = dict(g)
    for v in set(full) - set(g):
        h[v] = set()
    p = c + (0, 0, 0)
    for d, e, b in zip(axes, axes[1:] + (1 + (axes[-1] == 1),), cuts, strict=True):
        assert d != e
        q = tuple(y if s == t else y ^ d for y, s, t in zip(p, bit(e, p), b, strict=True))
        assert bit(e, q) == b and proper(h, q)
        r = p
        for part in parts(h, p, d):
            i = min(part)
            if p[i] != q[i]:
                r, changed = switch(h, r, i, p[i] ^ d)
                assert part == changed
        assert r == q
        p = q
    assert proper(full, p)


def check(full, g, c, moves, patch, distance):
    assert restore(g) == full
    assert all(other(full, bit(d, c) + missing) is None
               for d in (1, 2, 3) for missing in product(range(2), repeat=3))
    rows = [two_rounds(full, g, c, d) for d in (1, 2, 3)]
    assert any(hits for _, hits in rows) == (distance == 2)

    # Read the cuts at changes of direction, then reconstruct each
    # alternating schedule of the same length and initial direction.
    p = c
    directions = []
    cuts = []
    for i, colour in moves:
        d = p[i] ^ colour
        assert d
        if not directions or directions[-1] != d:
            if directions:
                cuts.append(bit(d, p) + (0, 0, 0))
            directions.append(d)
        p, _ = switch(g, p, i, colour)
    assert proper(full, p + patch) and len(directions) == distance
    cuts[-1] = bit(directions[-1], p + patch)
    cuts.append(other(full, cuts[-1]))
    count = 0
    for tail in product((1, 2, 3), repeat=distance-1):
        axes = (directions[0],) + tail
        if all(a != b for a, b in zip(axes, axes[1:])):
            reconstruct(full, g, c, axes, cuts)
            count += 1
    assert count == 2 ** (distance-1)
    print(len(full), "vertices, (cuts, hits) by first difference", rows,
          "minimum", distance, "schedules replayed", count)


def replay():
    check(*exterior(START + (("01101", "203"),), "1", {5: 21, 6: 21, 7: 6, 9: 1}),
          [(37, 1), (1, 2)], (1, 2, 3), 2)
    check(*exterior(START + (("01111", "2013"), ("1011", "032")), "1",
                    {5: 24, 6: 27, 7: 9, 9: 1}), [(21, 1), (0, 2), (2, 3)], (0, 2, 3), 3)
    g, c = reroute()
    check(restore(g), g, c, [(0, 2), (2, 3), (1, 0)], (1, 2, 0), 3)
    layers = START + (("11111", "32032"), ("11111", "10320"),
                      ("10110", "321"), ("111", "213"))
    check(*exterior(layers, "0", {5: 27, 6: 48, 7: 12, 9: 1}),
          [(51, 0), (68, 0), (1, 3)], (1, 2, 3), 2)


if __name__ == "__main__":
    replay()
