"""Construct integral visits by bipartite matching and check the whole path family."""

from collections import Counter
from itertools import product
from math import comb


def cover(arcs):
    # Match the outgoing and incoming copies of each vertex.
    back = {}

    def place(u, tried):
        for v in arcs[u]:
            if v in tried:
                continue
            tried.add(v)
            if v not in back or place(back[v], tried):
                back[v] = u
                return True
        return False

    for u in arcs:
        assert place(u, set())
    return {u: v for v, u in back.items()}


def generate(m, g):
    if not m:
        return [[0] for _ in range(g)]
    full = (1 << m) - 1
    slots = {}
    for x in range(full + 1):
        c = comb(m, x.bit_count())
        slots[x] = [(x, i) for i in range((g + c - 1) // c)]
    arcs = {}
    for x, group in slots.items():
        dest = [x | 1 << i for i in range(m) if not x >> i & 1] or [0]
        forward = [v for y in dest for v in slots[y]]
        for u in group:
            optional = (u[1] + 1) * comb(m, x.bit_count()) > g
            arcs[u] = ([u] if optional else []) + forward
    sigma = cover(arcs)
    used = set()
    paths = []
    for start in slots[0]:
        path = []
        u = start
        for r in range(m + 1):
            assert u not in used
            used.add(u)
            path.append(u[0])
            u = sigma[u]
        assert u[0] == 0
        paths.append(path)
    assert used == {u for u in sigma if sigma[u] != u}
    return paths


def verify(m, g, paths):
    assert len(paths) == g
    for p in paths:
        assert len(p) == m + 1
        assert p[0] == 0 and p[-1] == (1 << m) - 1
        assert all((u & v) == u and (u ^ v).bit_count() == 1 for u, v in zip(p, p[1:]))
    count = Counter(x for path in paths for x in path)
    for x in range(1 << m):
        c = comb(m, x.bit_count())
        assert g // c <= count[x] <= (g + c - 1) // c


def main():
    pairs = chains = visits = 0
    for m, g in product(range(8), [*range(21), 23, 29, 53]):
        paths = generate(m, g)
        verify(m, g, paths)
        pairs += 1
        chains += len(paths)
        visits += sum(map(len, paths))
    print("instances", pairs, "chains", chains, "visits", visits)
    # Locally balanced counts can still fail inclusion across ranks.
    broken = [[0, 1, 6, 7]]
    try:
        verify(3, 1, broken)
    except AssertionError:
        pass
    else:
        raise AssertionError("an incompatible pair of ranks was accepted")
    print("independent layer control rejected as expected")


if __name__ == "__main__":
    main()
