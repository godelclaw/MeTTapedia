"""Exact controls for ternary separating quadratic maps."""

from collections import Counter
from itertools import product


F = range(3)
T = tuple(product(F, repeat=3))


def marks(m):
    """Use the original pair coordinates, including both forbidden letters."""
    seen = {True: set(), False: set()}
    for p in product(product(F, F), repeat=m):
        good = all(u not in ((1, 2), (2, 1)) for u in p)
        z = tuple(((a + b) ** 2 - b**2) % 3 for a, b in p)
        seen[good].add(z)
    assert seen[True] == set(product(range(2), repeat=m))
    assert seen[False].isdisjoint(seen[True])
    assert len(seen[False]) + len(seen[True]) == 3**m
    return len(seen[True])


def directions(n):
    for v in product(F, repeat=n):
        if next((x for x in v if x), 0) == 1:
            yield v


def levels(d, extra):
    z = [0, *d]
    for e in extra:
        z.append(sum(a * b for a, b in zip(d, e)) % 3)
    return tuple(sorted(z.count(i) for i in F))


def geometry():
    """Enumerate projections after fixing 0 and three independent points.

    The remaining points may have equal projections. The order here is
    the order of the columns, whereas Lean enumerates barycentric rows.
    """
    ds = tuple(directions(3))
    assert len(ds) == 13
    total = Counter()
    for extra in product(T, repeat=3):
        hist = [levels(d, extra) for d in ds]
        if min(hist)[0] == 0:
            total["binary"] += 1
        else:
            assert (1, 1, 5) in hist
            total["two singletons"] += 1
    assert sum(total.values()) == 27**3
    return dict(total)


def four():
    """A control at dimension four. These nine points pass both tests."""
    rows = ((0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 0), (2, 0, 0, 1))
    extra = list(zip(*rows))
    hist = Counter(levels(d, extra) for d in directions(4))
    assert sum(hist.values()) == 40
    assert all(lo > 0 and mid >= 2 for lo, mid, _ in hist)
    return dict(sorted(hist.items()))


def centered():
    """Compare all scalar trit lines against the two endpoint constraints."""
    accepted = 0
    for a, d, b, e, r in product(F, repeat=5):
        if not a:
            continue
        if any((d + a * x**2) * (r + b * x + e * x**2) % 3 for x in F):
            continue
        assert (r + (1 + a * d) * e) % 3 == 0
        assert (d + a) * b % 3 == 0
        accepted += 1
    return accepted


if __name__ == "__main__":
    print("Attained legal counts at m = 0 through 5", [marks(m) for m in range(6)])
    print("Centered scalar and residual lines", centered())
    print("Three-dimensional frames", geometry())
    print("Four-dimensional control", four())
