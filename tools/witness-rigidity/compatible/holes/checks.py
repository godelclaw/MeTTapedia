"""Check private and shared isolation by enumerating the actual trit readings."""

from collections import Counter
from itertools import combinations, product


def zeros(row):
    # The d-th bit records a zero sum on support d.
    sums = [0]
    for a in row:
        sums += [(b + a) % 3 for b in sums]
    return sum(1 << d for d, s in enumerate(sums) if s == 0)


def detectors(m, r):
    masks = {zeros(row) for row in product(range(3), repeat=m)}
    choices = {(1 << (1 << m)) - 1}
    for _ in range(r):
        choices = {a & b for a in choices for b in masks}
    return {a ^ 1 for a in choices}  # remove the empty support


def check(m):
    tests = detectors(m, m // 2)
    assert 0 not in tests
    # A Cartesian half-cube is possible by killing just the singleton {0}.
    assert 2 in tests
    # Single nonempty support kernels have exactly the odd supports.
    single = {u.bit_length() - 1 for u in tests if u.bit_count() == 1}
    assert single == {d for d in range(1 << m) if d.bit_count() % 2}
    # Translation by the first omitted word reduces the problem to holes {0,d}.
    # For a present base point x, all nonzero kernel supports must go to holes.
    stats = Counter()
    for d in range(1, 1 << m):
        ok = True
        for x in range(1, 1 << m):
            if x == d:
                continue
            candidates = (1 << x) | (1 << (x ^ d))
            if not any(t & ~candidates == 0 for t in tests):
                ok = False
                break
        assert ok == (m == 3 or d.bit_count() % 2 == 1)
        stats[ok] += 1 << (m - 1)
    print("sites, detector patterns, feasible pairs, infeasible pairs",
          m, len(tests), stats[True], stats[False])


def controlled():
    # Build the private detector for every odd support through nine sites.
    seen = 0
    for m in (3, 5, 7, 9):
        for size in range(1, m + 1, 2):
            for target in combinations(range(m), size):
                pivot, *tail = target
                rest = [i for i in range(m) if i not in target]
                rows = []
                for block, active in ((tail, 1), (rest, 0)):
                    for i, j in zip(block[::2], block[1::2]):
                        v = [0] * m
                        v[i] = v[j] = 1
                        v[pivot] = active
                        rows.append(v)
                assert len(rows) == m // 2
                kernel = (1 << (1 << m)) - 1
                for v in rows:
                    kernel &= zeros(v)
                assert kernel == 1 | (1 << sum(1 << i for i in target))
                seen += 1
    print("verified odd support constructions", seen)


if __name__ == "__main__":
    check(3)
    check(5)
    controlled()
