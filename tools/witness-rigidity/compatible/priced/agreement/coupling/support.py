"""Direct checks of prefix support and arbitrary gauge disagreements."""

from itertools import product
from collections import Counter


def prefixes(n):
    yield from product((None, 0, 1), repeat=n)


def observed(u):
    return sum(1 << i for i, b in enumerate(u) if b is not None)


def matches(x, u):
    return all(b is None or (x >> i) & 1 == b for i, b in enumerate(u))


def submasks(n, mask):
    return [s for s in range(1 << n) if (s & mask) == 0]


def balanced(values, subset):
    counts = Counter(x & subset for x in values)
    return (
        not counts
        or len(counts) == 1 << subset.bit_count()
        and len(set(counts.values())) == 1
    )


def check(n):
    vals = range(1 << n)
    choices = list(prefixes(n))
    failed = cases = events = assignments = 0
    for u, s in product(choices, vals):
        live = [x for x in vals if matches(x, u)]
        ok = all(balanced(live, j) for j in submasks(n, s))
        assert ok == (observed(u) & ~s == 0)
        failed += not ok
        cases += 1
    # Each public bit, quotient, buffer and message factor has the same
    # multiplicity for all raw gauge values in any live window.
    for u, v, delta in product(choices, choices, vals):
        pairs = [
            (x, x ^ delta) for x in vals if matches(x, u) and matches(x ^ delta, v)
        ]
        if not pairs:
            continue
        events += 1
        for j in submasks(n, observed(u) | observed(v)):
            assert all(balanced([p[k] for p in pairs], j) for k in (0, 1))
            assignments += 1 << j.bit_count()
    print(n, cases, failed, events, assignments)


def full_world():
    # One bit per coordinate, with all phase samples and both possible masks.
    states = list(product((0, 1), repeat=5))
    a = [x for x in states if x[-1] == 0]
    b = [y for y in states if y[-1] == 1]
    count = active = 0
    labels = list(product((0, 1), (None, 0, 1), (None, 0, 1), (None, 0, 1)))
    for delta in (0, 1):
        pairs = [((p, z, g, r, t), (p, z, g ^ delta, r, 1 - t)) for p, z, g, r, t in a]
        assert sorted(y for x, y in pairs) == sorted(b)
        for u, v in product(labels, repeat=2):
            window = [
                (x, y)
                for x, y in pairs
                if all(k is None or k == b for k, b in zip(u + v, x[:4] + y[:4]))
            ]
            count += 1
            if not window:
                continue
            assert all(x[0] == y[0] and x[3] == y[3] for x, y in window)
            if u[2] is None and v[2] is None:
                active += 1
                assert all(balanced([p[k][2] for p in window], 1) for k in (0, 1))
    print("full worlds", count, active)


if __name__ == "__main__":
    print("bits, annotations, invalid, live raw windows, block assignments per side")
    for n in range(1, 5):
        check(n)
    full_world()
