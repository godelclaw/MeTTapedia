"""Independent exact controls for the one-dimensional edge quotient."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import factorial, gcd

from layers import ALL


def project(row):
    d = tuple(
        row[i] - row[i % 4] - row[i // 4 * 4] + row[0]
        for i in range(16)
        if i % 4 and i // 4
    )
    h = gcd(*d)
    if not h:
        return ()
    return min(tuple(y // h for y in d), tuple(-y // h for y in d))


def partitions(allowed):
    # The parts are unordered. Two empty parts would leave at most 12 cells.
    for a, b, c in combinations(sorted(allowed), 3):
        if a & b or (a | b) & c:
            continue
        d = ALL ^ a ^ b ^ c
        if d > c and d in allowed:
            yield a, b, c, d


def graph_check():
    """Each edge occurs in at most six distinct labels. Two edges at
    different inputs occur together in at most two labels. This ignores
    all sign and determinant conditions and even drops image consistency.
    """
    lines = defaultdict(set)
    for m in range(ALL + 1):
        if m.bit_count() <= 6:
            lines[project([(m >> j) & 1 for j in range(16)])].add(m)
    constant = lines.pop(())
    assert len(lines) == 9445 and len(constant) == 9
    stats = Counter()
    for masks in lines.values():
        parts = list(partitions(constant | masks))
        # A partition cannot recur. Each has a part larger than two.
        adj = {v: set() for v in parts}
        for a, b in combinations(parts, 2):
            if all((x & y).bit_count() <= 2 for x in a for y in b):
                adj[a].add(b)
        triangles = 0
        for a in parts:
            for b in adj[a]:
                for c in adj[a] & adj[b]:
                    triangles += 1
                    assert not (adj[a] & adj[b] & adj[c])
        stats[triangles] += 1
    assert stats == {0: 9436, 3: 9}
    print(len(lines), "directions, no four partitions")


def build(n, seed, active):
    def labels(p):
        for suffix in permutations([i for i in range(n) if i not in active]):
            q = list(map(int, p)) + list(range(4, n))
            inactive = [i for i in range(n) if i not in active]
            for a, b in zip(inactive, suffix):
                q[a] = int(p[b]) if b < 4 else b
            yield tuple(q)

    return [[q for p in row for q in labels(p)] for row in seed]


def one_dimension(rows):
    # Check that all column differences against row zero are collinear
    # after subtracting their first-column values. Test all n^2 coordinates.
    def delta(p, q):
        return tuple(
            int(u == a) - int(v == a) for u, v in zip(p, q) for a in range(len(p))
        )

    pivot = None
    for row in rows[1:]:
        first = delta(row[0], rows[0][0])
        for p, q in zip(row, rows[0]):
            v = tuple(a - b for a, b in zip(delta(p, q), first))
            if any(v):
                if pivot is None:
                    pivot = v
                    i = next(i for i, a in enumerate(v) if a)
                if any(a * pivot[i] != b * v[i] for a, b in zip(v, pivot)):
                    return False
    return True


def constructions():
    pair = (("0123", "2301"), ("1023", "3201"))
    triple = (
        ("0123", "3021", "1023"),
        ("0132", "3102", "1032"),
        ("0231", "3201", "1203"),
    )
    for n in range(4, 9):
        for k, seed, active in [(2, pair, {0, 1}), (3, triple, {1, 2, 3})]:
            rows = build(n, seed, active)
            labels = [p for row in rows for p in row]
            assert all(sorted(q) == list(range(n)) for q in labels)
            assert len(set(labels)) == len(labels) == k * k * factorial(n - k)
            assert one_dimension(rows)
            print(n, k, len(rows[0]))
    rows = build(4, triple, {1, 2, 3})
    used = {q for row in rows for q in row}
    extra = [p for p in permutations(range(4)) if p not in used]
    assert not any(
        one_dimension([r + [p] for r, p in zip(rows, col)])
        for col in permutations(extra, 3)
    )
    # Dropping either row or column distinctness permits arbitrary repetition.
    many = list(permutations(range(4)))
    assert one_dimension([many] * 3)
    assert one_dimension([[p] * 24 for p in many[:3]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the checks")
    graph_check()
    constructions()
