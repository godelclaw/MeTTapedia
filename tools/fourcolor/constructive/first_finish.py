"""An opening has to move if the *first* finish is prescribed.

The graph, source and old trace come from persistent.py. The new target
can be reached in six directed rounds. Require all four colours on the
rim at each round boundary until the last. No choice of a single opening
works, even up to permutation of the target colours and with no bound on
the number of rounds. One change suffices. If an earlier vacancy is
allowed, each opening can reach this same target without moving.

The search covers this particular source on the punctured graph.
A round can exchange multiple components of a single difference.
Run with Python 3.10+.
"""
from collections import deque
from itertools import permutations

from persistent import cylinder

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

EDGES = cylinder()
HOLE = {e for e in EDGES if 0 not in e}
RIM = range(1, 6)
V = range(1, 17)
TRACE = [
    "1230231210030312",
    "1230331210030312",
    "1210333212010312",
    "1210300212310312",
    "1201301302301312",
    "1201301302321310",
    "1201201303321210",
]
def field(w):
    return (0, *map(int, w))

S, T = field(TRACE[0]), field(TRACE[-1])


def proper(p, edges):
    return all(p[i] != p[j] for i, j in edges)


def full_rim(p):
    return len(set(p[1:6])) == 4


def openings(p):
    assert full_rim(p)
    return {i for i in RIM if p[1:6].count(p[i]) == 1}


def missing(p):
    return next(iter(set(range(4)) - set(p[1:6])))


def recolour(p, c):
    return (c, *p[1:])


def round_ok(p, q, d, edges):
    if not (proper(p, edges) and proper(q, edges)):
        return False
    if not all(p[i] ^ q[i] in (0, d) for i in range(len(p))):
        return False
    return all((p[i] == q[i]) == (p[j] == q[j])
               for i, j in edges if p[i] ^ p[j] == d)


def witness():
    path = list(map(field, TRACE))
    for k, (p, q, d) in enumerate(zip(path[:-1], path[1:], [1, 2, 3, 1, 2, 1], strict=True)):
        assert full_rim(p) and round_ok(p, q, d, HOLE)
        if k == 5:
            assert not full_rim(q)
            break
        # Change only the pole between the second and third rounds.
        mark = 4 if k < 2 else 2
        op = EDGES - {(0, mark)}
        assert mark in openings(p) & openings(q)
        assert round_ok(recolour(p, p[mark]), recolour(q, q[mark]), d, op)
    assert missing(T) == 3 and proper(recolour(T, 3), EDGES)
    # The last round uses difference 1. The pole follows the pair {2,3}.
    a = path[-2]
    h = recolour(a, a[2])
    op = EDGES - {(0, 2)}
    b = tuple((w if w in (2, 3) else z) for z, w in zip(a, T))
    assert round_ok(h, recolour(b, 3), 1, op)
    assert round_ok(recolour(b, 3), recolour(T, 3), 1, EDGES)
    # The old four-round trace ends at a different target, accessible in three.
    shorter = list(map(field, [TRACE[0], TRACE[1], "3012113030212130", "3013112020313120"]))
    for p, q, d in zip(shorter, shorter[1:], [1, 2, 1]):
        assert 4 in openings(p) and round_ok(p, q, d, HOLE)
    assert not full_rim(shorter[-1])

# A different check. Generate *every* proper exterior field with the triangle
# (1,2,6) pinned. Its three distinct colours eliminate all 24 permutations.
# Every permutation preserves the partition into the three pairs of
# complementary colour pairs, so existence of a round descends to these orbits.
ANCHOR = (1, 2, 6)
assert {(1, 2), (1, 6), (2, 6)} <= HOLE
def canon(p):
    names = [p[i] for i in ANCHOR]
    assert len(set(names)) == 3
    names.append(next(iter(set(range(4)) - set(names))))
    return (0, *(names.index(p[i]) for i in V))


def fields():
    names = {1: 0, 2: 1, 6: 2}
    adj = {v: {u for i, j in HOLE for u, w in ((i, j), (j, i)) if w == v} for v in V}
    def visit():
        if len(names) == len(V):
            p = (0, *(names[i] for i in V))
            assert proper(p, HOLE) and canon(p) == p
            yield p
            return
        i = max(set(V) - names.keys(), key=lambda v: len(adj[v] & names.keys()))
        for c in set(range(4)) - {names[u] for u in adj[i] if u in names}:
            names[i] = c
            yield from visit()
            del names[i]
    yield from visit()


def check_all():
    pool = list(fields())
    live = {p for p in pool if full_rim(p)}
    exits = set(pool) - live
    # Compare fields directly. A zero-or-d pointwise difference along a
    # proper colouring must be constant on every d-edge, since changing
    # just one endpoint would make that edge monochrome.
    def related(p, q):
        for perm in permutations(range(4)):
            diff = {p[i] ^ perm[q[i]] for i in V}
            if len(diff - {0}) <= 1:
                return True
        return False
    graph = {p: [q for q in pool if related(p, q)] for p in live}
    def walk(mark):
        dist = {canon(S): 0}
        queue = deque(dist)
        while queue:
            p = queue.popleft()
            if p in exits:
                continue
            for q in graph[p]:
                if q in dist or (mark and q in live and mark not in openings(q)):
                    continue
                dist[q] = dist[p] + 1
                queue.append(q)
        return dist
    free = walk(None)
    fixed = [walk(i) for i in sorted(openings(S))]
    first = set(free) & exits
    common = set.union(*(set(d) for d in fixed)) & exits
    print(len(pool), "total patterns,", len(live), "saturated,", len(exits), "vacant")
    print("first exits", len(first), "fixed", len(common), "new", len(first - common))
    print("reachable saturated, by mark", [len(set(d) & live) for d in fixed])
    assert free[canon(T)] == 6 and canon(T) not in common
    assert len(set(pool)) == len(pool) == 68 and len(live) == 46
    assert (len(first), len(common)) == (19, 15)
    assert min(free[t] for t in first) == 1
    assert min(free[t] for t in first - common) == 6
    print("six rounds attain the specified target. Fixed openings fail at every length.")


def after_earlier_finish(mark):
    # Independent named-component search on the graph with just one edge open.
    edges = EDGES - {(0, mark)}
    start = recolour(S, S[mark])
    goal = recolour(T, 3)
    seen = {start: None}
    todo = deque([start])
    while todo:
        p = todo.popleft()
        if p == goal:
            break
        for d in (1, 2, 3):
            links = [(i, j) for i, j in edges if p[i] ^ p[j] == d]
            left = set(range(17))
            while left:
                c = {min(left)}
                while True:
                    up = c | {v for pair in links if c.intersection(pair) for v in pair}
                    if c == up:
                        break
                    c = up
                left -= c
                q = tuple(w ^ d if v in c else w for v, w in enumerate(p))
                assert round_ok(p, q, d, edges)
                if q not in seen:
                    todo.append(q)
                    seen[q] = p
    route = [goal]
    while route[-1] != start:
        route.append(seen[route[-1]])
    assert any(not full_rim(p) for p in route[1:-1])
    print("Fixed mark", mark, "can reach it via an earlier vacancy in", len(route)-1, "component moves.")


if __name__ == "__main__":
    witness()
    check_all()
    for mark in sorted(openings(S)):
        after_earlier_finish(mark)
