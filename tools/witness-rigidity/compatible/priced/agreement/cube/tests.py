"""Exact controls for paired windows, linear rank, cuts and robustness."""

from fractions import Fraction
from itertools import combinations, product
from collections import Counter


def cost(N, edges):
    # For unhalved L1, evaluate both the best free constant and the
    # prescribed mean on every cut. A threshold decomposition suffices.
    best = avg = Fraction(0)
    for mask in range(1, 1 << (N - 1)):
        k = mask.bit_count()
        cut = sum(((mask >> x) ^ (mask >> y)) & 1 for x, y in edges)
        if not cut:
            return None
        best = max(best, Fraction(min(k, N - k), cut))
        avg = max(avg, Fraction(2 * k * (N - k), N * cut))
    return best, avg


def edges(n):
    return [(x, x ^ (1 << i)) for i in range(n) for x in range(1 << n) if (x >> i) & 1]


def windows(n):
    for x, z in edges(n):
        bit = x ^ z
        for y in range(1 << n):
            if not y & bit:
                yield (x, z, y, y ^ bit)


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [c / v[i] for c in v]
                break
            v = [a - v[i] * b for a, b in zip(v, basis[i])]
    return len(basis)


def analyze(n):
    N = 1 << n
    W = list(windows(n))
    k = N * (N - 1) // 2
    assert len(W) * 4 == n * N * N
    histogram = Counter()
    for m in range(1 << len(W)):
        # Include the disagreement probabilities, and use the original
        # row and column readings, without diagonalizing any window.
        cells = list(product(range(N), repeat=2))
        rows = [[int(i ^ j == d) for i, j in cells] for d in range(N)]
        graphs = [[] for _ in range(N)]
        for t, (x, z, y, w) in enumerate(W):
            if (m >> t) & 1:
                rows.append(
                    [(int(i == x) - int(i == z)) * (j in (y, w)) for i, j in cells]
                )
                rows.append(
                    [(int(j == y) - int(j == w)) * (i in (x, z)) for i, j in cells]
                )
                graphs[x ^ y].append((x, z))
                graphs[x ^ w].append((x, z))
        data = [cost(N, g) for g in graphs]
        assert (rank(rows) == N * N) == (None not in data)
        if None in data:
            continue
        count = m.bit_count()
        loss = max(a for a, b in data)
        assert count >= k and 4 * loss * count >= n * N * N
        if count == k:
            assert loss * n >= N - 1
        histogram[count, loss] += 1
    assert min(histogram)[0] == k and histogram[len(W), 1] == 1
    print(
        n,
        "complete schedules",
        sorted((m, str(c), v) for (m, c), v in histogram.items()),
    )


def trees(n):
    N = 1 << n
    hist = Counter()
    for tree in combinations(edges(n), N - 1):
        pair = cost(N, tree)
        if pair:
            c, a = pair
            assert c * n >= N - 1 and a == 2 * c * (N - c) / N
            hist[int(c)] += 1
    assert sum(hist.values()) == 384 and min(hist) == 3
    print(n, "spanning trees", sorted(hist.items()))


def check(n, tree):
    N = 1 << n
    assert len(tree) == N - 1 and all(
        tuple(sorted(t, reverse=True)) in edges(n) for t in tree
    )
    c, a = cost(N, tree)
    print(n, "tree loss", c, "mean loss", a)
    assert a == 2 * c * (N - c) / N
    return c


if __name__ == "__main__":
    for n in (1, 2):
        analyze(n)
    trees(3)
    assert cost(16, edges(4)) == (1, 1)
    assert check(4, [(i, i & (i - 1)) for i in range(1, 16)]) == 8
    groups = ((1, 3, 7, 5), (2, 6, 14, 10), (4, 12, 13, 15), (8, 9, 11))
    assert (
        check(
            4,
            [(g[0], 0) for g in groups]
            + [(x, y) for g in groups for x, y in zip(g, g[1:])],
        )
        == 4
    )
