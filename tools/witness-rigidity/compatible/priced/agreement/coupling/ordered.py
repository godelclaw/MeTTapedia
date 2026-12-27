"""Finite controls for ordered fairness and the bundled neutral exclusion."""

from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "threshold"))
from atoms import paths, prices

points = list(product(range(3), repeat=2))
bits = list(product((0, 1), repeat=3))
plans = list(paths(3))


def safe(f):
    return all(prices(f, p, 3) for p in plans)


def fair(u, v, x, y):
    # Scaled by 2. Negation tests the complementary assignment as well.
    return (
        tuple(u[i] * v[j] * (2 * x[i] - 1) for i, j in points),
        tuple(u[i] * v[j] * (2 * y[j] - 1) for i, j in points),
    )


def ordered(u, v, x):
    if len(set(v)) == 1:
        return True
    if len({x[i] for i in range(3) if u[i]}) > 1:
        return False
    return all(
        (i - k) * (j - l) < 0
        for i, j in points
        if u[i] and v[j]
        for k, l in points
        if not u[k] and not v[l]
    )


def run():
    samples = [
        s
        for size in range(3, 7)
        for s in combinations_with_replacement(range(9), size)
        if len({i // 3 for i in s}) == len({i % 3 for i in s}) == 3
    ]
    print("full-support histograms", len(samples))
    counts = [0] * 4
    for u, v, x, y in product(bits, repeat=4):
        a, b = fair(u, v, x, y)
        for f, condition in [(a, ordered(u, v, x)), (b, ordered(v, u, y))]:
            assert (safe(f) and safe(tuple(-t for t in f))) == condition
        if not (ordered(u, v, x) and ordered(v, u, y)):
            continue
        counts[0] += 1
        for js in samples:
            if sum(a[i] for i in js) or sum(b[i] for i in js):
                continue
            live = sum(abs(a[i]) for i in js)
            assert live in (0, len(js))
            counts[1] += 1
            counts[2] += live == len(js)
            counts[3] += live == 0
    print("4096 masks and label pairs, direct, fair, full, null", counts)
    # A non-null fair conditional violated by the unique increasing pairing.
    a, b = fair((1, 1, 1), (1, 1, 0), (0, 0, 1), (0, 1, 0))
    assert sum(a[i] for i in (0, 5, 7)) == sum(b[i] for i in (0, 5, 7)) == 0
    assert sum(a[i] for i in (0, 4, 8)) != 0
    # Public labels agree everywhere. A guarded relation may be a singleton.
    assert safe(tuple(int(i != j) for i, j in points))
    assert not safe(tuple(int((i, j) == (1, 2)) for i, j in points))
    print("partial conditioning and strict grouping controls passed")


if __name__ == "__main__":
    run()
