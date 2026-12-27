"""Cross-check the three-atom theorem on small products with exact integer arithmetic."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def comparable(a, b):
    return all(x <= y for x, y in zip(a, b)) or all(x >= y for x, y in zip(a, b))


def exchanges(points):
    for x, y in combinations(range(len(points)), 2):
        a, b = points[x], points[y]
        if comparable(a, b):
            continue
        u = tuple(map(min, a, b))
        v = tuple(map(max, a, b))
        aligned = tuple(
            i for i, z in enumerate(points) if comparable(u, z) and comparable(v, z)
        )
        yield x, y, points.index(u), points.index(v), aligned


def local(f, swaps):
    for x, y, u, v, z in swaps:
        a = f[x] + f[y]
        if a >= f[u] + f[v]:
            continue
        if a == 0 or any(a * f[i] < 0 for i in z):
            return False
    return True


def experiments(points):
    """Sort entire marginal samples, with no exchanges or comparisons of losses."""
    for size in range(2, 5):
        for xs in combinations_with_replacement(range(len(points)), size):
            ys = tuple(
                points.index(y)
                for y in zip(*(sorted(col) for col in zip(*(points[x] for x in xs))))
            )
            if xs != ys:
                yield xs, ys


def rejected(f, tests):
    for xs, ys in tests:
        if sum(f[i] for i in xs) <= 0 < sum(f[i] for i in ys):
            return len(xs)
    return 0


def check(shape):
    points = list(product(*(range(n) for n in shape)))
    swaps = list(exchanges(points))
    tests = list(experiments(points))
    tally = Counter()
    for f in product((-1, 0, 1), repeat=len(points)):
        k = rejected(f, tests)
        assert local(f, swaps) == (k == 0)
        if k:
            tally[k] += 1
        elif any(f[x] + f[y] < f[u] + f[v] for x, y, u, v, _ in swaps):
            tally["signed rise" if min(f) < 0 < max(f) else "one sign rise"] += 1
        else:
            tally["submodular"] += 1
    print(shape, len(tests), "changed histograms", dict(tally))
    return points, swaps, tests


def paths(n):
    for vertical in combinations(range(2 * n - 2), n - 1):
        a = b = 0
        path = [0]
        for j in range(2 * n - 2):
            if j in vertical:
                a += 1
            else:
                b += 1
            path.append(a * n + b)
        yield path


def prices(f, path, n):
    # For mixed paths the multiplier is 1. For nonnegative paths
    # require the charge at a positive site to be at least 1/(n+1).
    # All simple cycles have at most n such edges and integer slack.
    # Encode a_i - (-b_j) <= f_ij as an edge from column j to row i.
    if max(f[i] for i in path) <= 0:
        return True
    mixed = min(f[i] for i in path) < 0
    d = n + 1
    edges = [(n + y, x, d * f[x * n + y]) for x, y in product(range(n), repeat=2)]
    edges.extend(
        (i // n, n + i % n, -d * f[i] if mixed else -int(f[i] > 0)) for i in path
    )
    dist = [0] * (2 * n)
    for _ in range(2 * n):
        changed = False
        for a, b, w in edges:
            if dist[b] > dist[a] + w:
                dist[b] = dist[a] + w
                changed = True
        if not changed:
            return True
    return False


def grid(points, swaps, tests):
    ps = list(paths(3))
    for f in product((-1, 0, 1), repeat=9):
        assert local(f, swaps) == all(prices(f, path, 3) for path in ps)
    count = 0
    for a in product((-1, 0, 1), repeat=3):
        for v in product((False, True), repeat=3):
            f = tuple(a[x] if v[y] else 0 for x, y in points)
            both = local(f, swaps) and local(tuple(-i for i in f), swaps)
            opposed = not any(
                a[x] and v[y] and not a[u] and not v[w] and comparable((x, y), (u, w))
                for (x, y), (u, w) in product(points, repeat=2)
            )
            assert both == (
                len(set(v)) == 1 or (min(a) >= 0 or max(a) <= 0) and opposed
            )
            count += both
    print(
        "dual path tests agree on all grids, both directions safe on",
        count,
        "of 216 gates",
    )


if __name__ == "__main__":
    _, _, controls = check((2, 2))
    assert rejected((1, -1, -1, -1), controls) == 3
    _, swaps, _ = check((2, 3))
    f = (-1, -1, -1, 1, -1, 0)
    assert local(f, swaps) and f[2] + f[4] < f[1] + f[5]
    check((2, 2, 2))
    grid(*check((3, 3)))
