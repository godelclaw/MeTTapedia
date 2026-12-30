"""Two adjacent hexagons on spheres with a variable number of annuli.

Each supplied field has exactly one bad edge. Recompute the exterior
components after every exchange. Search the erased sites only.
"""

import sys

from double_return import component, ends, proper, switch
from port_surface import sphere
from readback import require

# h, j, w, x, z, u, v, t. In the seven-site example z moves outside.
SPOKES = ((0, 1, 6), (0,), (0, 3), (3, 4), (4,), (4, 2, 1, 5), (5, 7), (7,), (7, 6))
STEPS = (1, 3, 2, 2, 3, 1, 2, 3, 2)
CASES = (
    (7, (0, 9), "0121203330201012121321031303230303030320321201201212121210320301231303030310210121201021212123",
     ((1, 10), (2, 9))),
    (8, (0, 2), "0102120323130302101210302132123131031230212302103102032030230312303203132121210212012101202103",
     ((1, 8), (1, 10))),
)


def base(count):
    edges = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 5), (1, 6),
             (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)}
    edges.update((i, j) for j, sites in enumerate(SPOKES, 8) for i in sites)
    # A nine-cycle, four nineteen-cycles, and a pole.
    def ring(start, n):
        arc = range(start, start + n)
        edges.update(ends(arc[i-1], v) for i, v in enumerate(arc))
        return arc

    rim = ring(8, 9)
    for steps in (STEPS,) + ((1,) * 19,) * 3:
        outer = ring(rim.stop, sum(steps))
        t = 0
        for v, length in zip(rim, steps, strict=True):
            edges.update((v, outer[d % len(outer)]) for d in range(t, t + length + 1))
            t += length
        rim = outer
    edges.update((v, rim.stop) for v in rim)
    if count == 7:
        # Flip a diagonal opposite z. This changes degree(z) from five to six.
        edges.remove((12, 13))
        edges.add((4, 28))
        name = (0, 1, 2, 3, 7, 4, 5, 6) + tuple(range(8, 94))
        edges = {ends(name[i], name[j]) for i, j in edges}
    return edges


def unfold(count, k):
    """Repeat one annulus, alternately traversing it forwards and backwards."""
    require(k >= 0, "negative repetition count")
    source = base(count)
    fold = (list(range(55)) + (list(range(55, 74)) + list(range(36, 55))) * k
            + list(range(55, 94)))

    def shift(v):
        return v if v < 55 else v + 38 * k

    edges = set()
    for i, j in source:
        if 36 <= i < 55 <= j < 74:
            for d in range(2*k + 1):
                a, b = (i, j) if d % 2 == 0 else (j-19, i+19)
                edges.add((a + 19*d, b + 19*d))
        elif 36 <= i < j < 55:
            edges.update((i + 19*d, j + 19*d) for d in range(2*k + 1))
        else:
            edges.add((shift(i), shift(j)))
    require(all(ends(fold[i], fold[j]) in source for i, j in edges), "annulus map")
    return edges, fold


def complete(adj, outside):
    """Try every possible interior colouring until one extends the given exterior."""
    q = outside.copy()
    count = len(adj) - len(q)

    def visit(i):
        if i == count:
            return q.copy()
        forbidden = {q[j] for j in adj[i] if j in q}
        for c in sorted({0, 1, 2, 3} - forbidden):
            q[i] = c
            result = visit(i+1)
            del q[i]
            if result is not None:
                return result
        return None

    return visit(0)


def replay(count, fault, word, turns, k):
    edges, fold = unfold(count, k)
    adj = sphere(len(fold), edges)
    degree = list(map(len, adj))
    require(degree[:count] == [6, 6] + [5] * (count-2), "patch degrees")
    require(degree[7] == (6 if count == 7 else 5), "outer tip")
    require(sum(d >= 7 for d in degree) == 10, "large vertices")
    for h, j in edges:
        if degree[h] == degree[j] <= 6:
            require(sum(degree[w] == 5 for w in adj[h] & adj[j]) < 2,
                    "earlier four-site reduction applies")
    require(len(word) == 94 and set(word) == set("0123"), "paint alphabet")
    paint = {v: int(word[i]) for v, i in enumerate(fold)}
    a, b = fault
    require(fault in edges and paint[a] == paint[b], "opening")
    proper(edges - {fault}, paint)
    rim = sorted({j for i, j in edges if i < count <= j})
    require(len(rim) == 9, "interface width")
    exterior = {(i, j) for i, j in edges if count <= i}
    out = {i: paint[i] for i in range(count, len(adj))}
    require(complete(adj, out) is None, "direct extension")
    # Only components meeting the rim can change a constraint on the interior.
    tries = 0
    for diff in (1, 2, 3):
        done = set()
        for v in rim:
            if v not in done:
                part = component(exterior, out, diff, v)
                done.update(part)
                require(complete(adj, switch(out, diff, part)) is None, "one turn")
                tries += 1
    sizes = []
    for diff, v in turns:
        part = component(exterior, out, diff, v)
        sizes.append(len(part))
        out = switch(out, diff, part)
        proper(exterior, out)
    result = complete(adj, out)
    require(result is not None and all(result[i] == c for i, c in out.items()), "joint extension")
    proper(edges, result)
    print(f"{count} erased, {tries} single turns fail, component sizes {sizes}, complete")


if __name__ == "__main__":
    for length in map(int, sys.argv[1:] or ["0", "1", "4"]):
        for case in CASES:
            replay(*case, length)
