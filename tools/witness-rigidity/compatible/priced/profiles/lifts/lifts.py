"""Independently verify two partially subdivided cubic graphs and their certificates."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import re

LABELS = range(3)
CASES = [
    ([1, 4, 0, 2, 3], [4, 0, 3, 1, 2], 4),
    ([9, 10, 3, 5, 6, 0, 8, 1, 7, 4, 2], [7, 6, 0, 10, 2, 3, 4, 9, 1, 5, 8], 9),
]
LEAN = (
    Path(__file__).resolve().parents[6]
    / "lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity"
)


def generate(b, c, k):
    """Three matchings, subdividing where the end labels differ."""
    t = len(b)
    rows = [[u] * 3 for u in range(2 * t)]

    def connect(u, v, i):
        assert u != v and rows[u][i] == u and rows[v][i] == v
        rows[u][i], rows[v][i] = v, u

    for u, ns in enumerate(zip(range(t), b, c, strict=True)):
        assert len(set(ns)) == 3
        for i, v in enumerate(ns):
            j = ((-i) if v < k else (i + 1)) % 3
            if i == j:
                connect(u, v + t, i)
            else:
                x = len(rows)
                rows.append([x] * 3)
                connect(u, x, i)
                connect(x, v + t, j)
    return rows


def decode(n):
    source = (LEAN / f"ProfileLiftExample{n}.lean").read_text()
    raw = re.findall(r"0x[0-9a-f_]+", source)
    assert len(raw) == 1
    data = int(raw[0], 16).to_bytes(12 * n, "little")
    adj, p, q = [], {}, {}
    for u in range(n):
        row = []
        for i in LABELS:
            k = 4 * (3 * u + i)
            v = data[k]
            assert v < n
            row.append(v)
            if v != u:
                assert (v, u) not in p
                p[v, u] = int.from_bytes(data[k + 1 : k + 3], "little")
                q[v, u] = data[k + 3]
        adj.append(row)
    return adj, p, q


def verify(rows, p, q):
    """Compute on oriented edges of the unlabelled graph."""
    adj = [set(row) - {i} for i, row in enumerate(rows)]
    arcs = {(v, u) for u, ns in enumerate(adj) for v in ns}
    assert all(rows[v][i] == u for u, row in enumerate(rows) for i, v in enumerate(row))
    assert arcs == p.keys() == q.keys() and arcs
    assert min(p.values()) >= 1 and 1 <= min(q.values()) <= max(q.values()) <= 200
    a = F(14999, 10000)
    assert all(sum(p[u, v] for v in ns) <= a * 50000 for u, ns in enumerate(adj))

    def total(w, u, v):
        return sum(w[v, t] for t in adj[v] - {u})

    def price(u, v):
        ns = adj[v] - {u}
        ordinary = F(total(q, u, v), q[u, v])
        if len(ns) != 1:
            return ordinary
        return min(ordinary, F(total(q, v, next(iter(ns))), 3 * q[u, v]))

    growth = max(F(total(p, u, v), p[u, v]) for u, v in arcs)
    decay = max(price(u, v) for u, v in arcs)
    assert growth <= a and decay <= F(99, 100)
    return len(arcs) // 2, growth, decay


def fails(rows, p, q):
    try:
        verify(rows, p, q)
    except AssertionError:
        return
    raise AssertionError("invalid certificate passed")


def examples():
    for b, c, k in CASES:
        ref = generate(b, c, k)
        n = len(ref)
        rows, p, q = decode(n)
        assert ref == rows
        edges, growth, decay = verify(rows, p, q)
        t = len(b)
        assert n == 5 * t - k and edges == 6 * t - k
        print(n, edges, "growth", growth, "contraction", decay)
        fails(rows, dict.fromkeys(p, 1), q)
        fails(rows, p, dict.fromkeys(q, 1))
        rows[0][0] = 0
        fails(rows, p, q)


def finite_rate():
    # Bound c^m by grouping 20,000 factors and applying Bernoulli to 1/c.
    r = F(999999, 1000000)
    a = F(14999, 10000)
    c = a * F(2, 3) / r
    m = 20000 * 100
    assert 0 < c < 1 and 1 + 20000 * (1 / c - 1) >= 2
    assert 2 * 50000**2 * (m + 1) <= (1 - r) * 2**100
    # Likewise gamma^4000 <= 2^-40.
    assert 1 + 100 * (F(100, 99) - 1) >= 2
    factor = F(2, 3) * (1 + F(400, 2**40))
    x = F(128558, 100000)
    assert factor**57 * x**92 < r**46
    assert F(3, 2) ** 8 < x**13
    print("radii", m, 8000, "base", x)


def propagates(path, word):
    for first in LABELS:
        c = first
        for v in path:
            if word[v] == c:
                break
            c = (-c - word[v]) % 3
        else:
            return True
    return False


def projections():
    """Enumerate extensions independently of propagation on four vertices."""
    vertices = range(4)
    pairs = list(combinations(vertices, 2))
    words = list(product(LABELS, repeat=4))
    tested = safe = lost = 0
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        ok = [w for w in words if all(w[u] != w[v] for u, v in edges)]
        adj = [{j for e in edges if i in e for j in e if j != i} for i in vertices]
        paths = [(v,) for v in vertices]
        for m in range(1, 5):
            paths = [
                s + (j,) for s in paths for j in adj[s[-1]] if len(s) < 2 or j != s[-2]
            ]
            simple = [s for s in paths if len(s) == len(set(s))]
            for word in words:
                if any(propagates(s, word) for s in simple):
                    continue
                ext = [w for w in ok if all(w[i] != word[i] for i in vertices)]
                full = all(len({w[i] for w in ext}) == 2 for i in vertices)
                if simple == paths:
                    safe += 1
                    assert full
                else:
                    lost += not full
            tested += len(words)
    assert safe and lost
    print(
        "tests",
        tested,
        "safe",
        safe,
        "false positives when discarding walks with repeats",
        lost,
    )


if __name__ == "__main__":
    examples()
    finite_rate()
    projections()
