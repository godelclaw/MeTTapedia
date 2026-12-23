"""Independent finite tests for graded observers, using exact integer arithmetic."""

from itertools import combinations, permutations, product
from random import Random


def triples():
    # An input tick is six units. Halves and thirds of all input ticks are
    # integers, so the four thresholds can be tested on a common grid.
    cap = 24
    tables = list(product(range(cap + 1), repeat=3))
    metrics = [v for v in tables if 2 * max(v) <= sum(v)]
    seen = 0
    worst = {}
    for p in product(range(0, cap + 1, 6), repeat=3):
        pair = [max(abs(i - j) for i, j in zip(p, v)) for v in metrics]
        m = min(pair)
        for h in range(max(p), cap + 1, 6):
            r = min(max(abs(v[0] - p[0]), abs(v[1] - p[1]), abs(v[2] - p[2]),
                        abs(max(v) - h)) for v in tables)
            d = min(max(penalty, abs(max(v) - h)) for penalty, v in zip(pair, metrics))
            assert 2 * r == h - max(p)
            assert 3 * d <= max(3 * r, min(cap, 3 * m + 2 * r))
            worst[r, m] = max(worst.get((r, m), 0), d)
            seen += 1
    for r, m in worst:
        # The input grid need not include the extremal triple for a budget.
        # Test all exact budget pairs whose constructed witness is present.
        if (min(3 * m, cap - 2 * r) % 6 == 0) and (2 * r % 6 == 0):
            attained = max(d for (u, v), d in worst.items() if u <= r and v <= m)
            assert 3 * attained == max(3 * r, min(cap, 3 * m + 2 * r))
    print(f"Tested {seen} triples against {len(tables)} tolerances and {len(metrics)} metrics")


def matrix(g, size):
    return [[g[1 << i | 1 << j] for i in range(size)] for j in range(size)]


def path_thresholds(g, size, groups):
    a = matrix(g, size)
    # Enumerate simple paths directly, independent of the exact-length recurrence.
    paths = {}
    for i, j in combinations(range(size), 2):
        paths[i, j] = []
        rest = set(range(size)) - {i, j}
        for length in range(size - 1):
            for seq in permutations(rest, length):
                path = (i, *seq, j)
                cost = sum(a[x][y] for x, y in zip(path, path[1:]))
                paths[i, j].append((length + 2, cost))
    return {s: min(max((g[s] - cost) // denom for denom, cost in paths[i, j])
                   for i, j in combinations(vertices, 2)) for s, vertices in groups.items()}


def feasible(g, size, groups, cap, error):
    if error < 0:
        return False
    a = matrix(g, size)
    for i, j in permutations(range(size), 2):
        a[i][j] = min(cap, a[i][j] + error)
    for k in range(size):
        for i, j in permutations(range(size), 2):
            a[i][j] = min(a[i][j], a[i][k] + a[k][j])
    return all(abs(g[s] - max(a[i][j] for i, j in combinations(vertices, 2))) <= error
               for s, vertices in groups.items())


def paths():
    rng = Random(82977)
    cap = 600
    checked = 0
    for size in range(3, 7):
        full = {s: [i for i in range(size) if s >> i & 1]
                for s in range(1 << size) if s.bit_count() >= 2}
        for _ in range(100):
            # All path denominators from 2 through 6 divide 60.
            g = {1 << i: 0 for i in range(size)}
            for s, vertices in full.items():
                low = max(g[s ^ 1 << i] for i in vertices)
                g[s] = max(low, rng.randrange(11) * 60)
            radii = path_thresholds(g, size, full)
            m = max(radii[s] for s in full if s.bit_count() == 2)
            for b in range(2, size + 1):
                groups = {s: v for s, v in full.items() if len(v) <= b}
                d = max(radii[s] for s in groups)
                r = max((g[s] - max(g[1 << i | 1 << j] for i, j in combinations(v, 2))) // 2
                        for s, v in groups.items())
                assert max(m, r) <= d
                assert 3 * d <= max(3 * r, min(cap, 3 * m + 2 * r))
                assert feasible(g, size, groups, cap, d)
                assert not feasible(g, size, groups, cap, d - 1)
                checked += 1
    print(f"Checked exact metric thresholds at {checked} group cutoffs")


def sharp():
    # Integer scale 15 makes 1/5 and 1/3 exact. Order the edges as 01, 12, 02.
    p, h = (0, 0, 9), 15
    values = []
    for v in product(range(16), repeat=3):
        pair = max(abs(x - y) for x, y in zip(p, v))
        group = max(pair, abs(h - max(v)))
        values.append((pair, group, 2 * max(v) <= sum(v)))
    r = min(j for _, j, _ in values)
    m = min(i for i, _, metric in values if metric)
    d = min(j for _, j, metric in values if metric)
    assert (r, m, d) == (3, 3, 5)
    print("Three-point example has exact errors 1/5, 1/5 and 1/3")


if __name__ == "__main__":
    triples()
    sharp()
    paths()
