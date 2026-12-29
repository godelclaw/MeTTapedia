"""Check exact feasibility by enumerating full labelings before seeing the list."""
from itertools import product
from math import factorial


def columns(n, q):
    # For each point, precompute identical success patterns only once.
    data = []
    for d in range(n):
        seen = set()
        for w in product(range(q), repeat=n - 1):
            groups = tuple(sum(1 << (i + (i >= d)) for i, x in enumerate(w) if x == a)
                           for a in range(q))
            seen.add(tuple(sorted(groups)))
        patterns = [0] * (1 << n)
        for i, groups in enumerate(sorted(seen)):
            for s in range(1 << n):
                if not s >> d & 1 or all(s & t for t in groups):
                    patterns[s] |= 1 << i
        data.append(patterns)
    return data


def check(n, q, k):
    data = columns(n, q)
    bad = cases = sharp = 0
    for f in product(range(1 << n), repeat=k):
        solved = False
        for d, patterns in enumerate(data):
            ok = -1
            for s in f:
                ok &= patterns[s]
            if ok:
                solved = True
                break
        partition = (all(c.bit_count() == q for c in f) and
                     all(sum(c >> d & 1 for c in f) == 1 for d in range(n)))
        assert solved != partition
        if not solved:
            bad += 1
            signatures = {tuple(c >> d & 1 for c in f) for d in range(n)}
            sharp += len(signatures) == n
        cases += 1
    assert bad == (factorial(n) // factorial(q) ** k if n == q * k else 0)
    assert sharp == (bad if q == 1 else 0)
    return cases, bad


if __name__ == "__main__":
    total = failures = 0
    for n, q, k in [(1, 1, 1), (4, 1, 4), (4, 2, 2), (5, 2, 2),
                    (6, 2, 3), (6, 3, 2), (7, 3, 2), (8, 4, 2)]:
        cases, bad = check(n, q, k)
        print(n, q, k, cases, bad)
        total += cases
        failures += bad
    # Below equality, pair separation alone need not suffice.
    f = (3, 6)
    points = range(3)
    assert len({tuple(c >> d & 1 for c in f) for d in points}) == 3
    assert not any(row[3] & row[6] for row in columns(3, 2))
    print(total, "lists,", failures, "partitions")
