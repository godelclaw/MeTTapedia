"""Direct accounting on adaptive transcripts of bipartite graph tests."""

from itertools import product, permutations

V = set(range(6))
L = range(3)
R = range(3, 6)


def queries(g, x, order, cache):
    # Read a vertex on the first side, and if on, check all its neighbors.
    seen = set()
    for i in order:
        yield i
        if i in x:
            for j in sorted(g[i]):
                if not cache or j not in seen:
                    yield j
                seen.add(j)
                if j in x:
                    return False
    return True


def run(g, x, order, cache):
    t = []
    it = queries(g, x, order, cache)
    while True:
        try:
            t.append(next(it))
        except StopIteration as stop:
            return t, stop.value


def accounting(g, x, t, k):
    blocks = [set(t[j : j + k]) for j in range(0, len(t), k)]
    visits = {v: {j for j, b in enumerate(blocks) if v in b} for v in V}
    skipped = V - set(t)
    assert all(not (g[v] & skipped) for v in skipped)
    r = {v for v in V if len(visits[v]) >= 2}
    assert len(r) <= len(t) - len(set(t))
    live = {v for v in V - x if not g[v] & x}
    spare = live & skipped
    pools = [b & live - r for b in blocks]
    owner = {v: i for i, p in enumerate(pools) for v in p}
    centers = [{z for z in spare if g[z] & p} for p in pools]
    across = shared = kept = pairs = discarded = 0
    for a, c in permutations(range(len(blocks)), 2):
        shared += sum(h == {a, c} for h in visits.values())
        across += sum(len(g[v] & pools[c]) for v in pools[a])
        arms = set()
        for z in centers[a] & centers[c]:
            pairs += 1
            u, v = (min(g[z] & pools[j]) for j in (a, c))
            if min(g[v] & centers[a]) == z and min(g[u] & centers[c]) == z:
                assert not {u, v} & arms
                arms.update((u, v))
                kept += 1
        for z in centers[a] & centers[c]:
            v = min(g[z] & pools[c])
            discarded += min(g[v] & centers[a]) != z
    assert pairs <= kept + 2 * discarded
    assert shared == 2 * sum(len(h) == 2 for h in visits.values()) <= 2 * len(r)
    d = [sum(z in C for C in centers) for z in spare]
    assert pairs == sum(y * (y - 1) for y in d)
    assert across == sum(
        1 for v in owner for w in g[v] if w in owner and owner[v] != owner[w]
    )
    extra = sum(
        max(0, len(g[v] & C) - 1) for C, p in zip(centers, pools) for v in V - p - C
    )
    assert discarded <= extra
    arcs = [(v, w) for v in live for w in g[v] & live]
    incident = sum(v in r or w in r for v, w in arcs)
    internal = sum(len(g[v] & p) for p in pools for v in p)
    stars = sum(len(g[v] & spare) for v in owner)
    assert len(arcs) == incident + across + internal + 2 * stars
    return (
        bool(skipped),
        bool(r),
        kept,
        discarded,
        any(len(h) > 2 for h in visits.values()),
    )


def main():
    stats = [0] * 5
    tested = accepted = histories = 0
    for flags in product((False, True), repeat=9):
        g = {i: set() for i in V}
        for (u, v), on in zip(product(L, R), flags):
            if on:
                g[u].add(v)
                g[v].add(u)
        for mask in range(64):
            x = {v for v in V if mask >> v & 1}
            legal = all(not (g[i] & x) for i in x)
            for order, cache in product((L, R), (True, False)):
                t, ok = run(g, x, order, cache)
                tested += 1
                assert ok == legal
                if ok:
                    accepted += 1
                    for k in (1, 2, 3):
                        histories += 1
                        stats = [a + b for a, b in zip(stats, accounting(g, x, t, k))]
    assert min(stats) > 0
    print(tested, "runs,", accepted, "acceptances,", histories, "partitions")
    print("skips, repetitions, kept stars, charged deletions, triple reads", stats)


if __name__ == "__main__":
    main()
