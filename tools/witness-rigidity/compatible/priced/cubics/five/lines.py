"""Independent checks for the saturated two-line case."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from nine import rank  # noqa: E402


def power(rows, n):
    if n == 0:
        return [[1] * len(rows[0])]
    return [
        [x * y for x, y in zip(r, s, strict=True)]
        for r in rows
        for s in power(rows, n - 1)
    ]


def saturated():
    # Ignore the cubic constraint, retain the two lines and all multiplicities.
    pts = (
        [(1, 0, 0)]
        + [(1, i, 0) for i in range(1, 4) for _ in range(3)]
        + [(1, i, 1) for i in range(4, 8)]
    )
    rows = list(zip(*pts, strict=True))
    assert rank(rows) == 3 and rank(power(rows, 2)) == 5
    spike = [1] + [0] * 13
    cube = power(rows, 3)
    assert rank(cube) == 7 and rank(cube + [spike]) == 8
    # Linear forms normalized at the target. Each kills a triple and an outsider.
    supports = {}
    for i in range(1, 4):
        for j in range(4, 8):
            values = [i * a - b + (j - i) * c for a, b, c in pts]
            assert values[0] == i
            supports[i, j] = {k for k, x in enumerate(values) if k and x}
    survivors = Counter()
    for x, y in combinations(supports, 2):
        s = supports[x] & supports[y]
        if len(s) == 5:
            survivors[tuple(sorted(s))] += 1
    assert len(survivors) == 18 and set(survivors.values()) == {2}
    for outsider in range(10, 14):
        assert {k for s in survivors if outsider in s for k in s} == set(range(1, 14))
    print(
        "18 survivor sets link all 13 sites to any outsider, ranks 3/5/7 without the spike"
    )


def puncture():
    # A nonminimal relation. Removing two equal columns saturates
    # orthogonality, and each remaining pair combines at that direction.
    a = [(1,) * 6, (0, 0, 1, 2, 0, 0), (0, 0, 0, 0, 1, 2)]
    h = [(1, 0, 1, 1, 0, 0), (0, 1, 0, 0, 1, 1)]
    w = (-1, -1, 2, -1, 2, -1)
    words = [
        [r * x * y for r, x, y in zip(row, b, c, strict=True)]
        for row in a
        for b in h
        for c in h
    ]
    assert rank(words) == 4

    def total(v):
        return sum(x * y for x, y in zip(w, v, strict=True))

    assert all(total(v) == 0 for v in words)
    f = [x + y for x, y in zip(a[1], a[2], strict=True)]
    assert all(f[2:])
    assert 2 * rank([x[2:] for x in h]) == 4
    assert all(
        total([x * y * z for x, y, z in zip(f, b, c, strict=True)]) == 0
        for b in h
        for c in h
    )
    for k, i, j in [(0, 2, 3), (1, 4, 5)]:
        assert all(w[i] * x[i] + w[j] * x[j] == (w[i] + w[j]) * x[k] for x in words)
    print(
        "nonminimal relation, punctured ranks 2+2=4, both pairs merge at the repeated direction"
    )


if __name__ == "__main__":
    saturated()
    puncture()
