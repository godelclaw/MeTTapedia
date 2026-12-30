"""Direct maximum coverage, matching and worst residuals for small label systems."""
from itertools import combinations
from functools import lru_cache


@lru_cache(maxsize=None)
def unions(family):
    """Pairs (mask, minimum label count achieving exactly that union)."""
    if not family:
        return {0: 0}
    last = family[-1]
    sub = unions(family[:-1])
    out = sub.copy()
    for x, v in sub.items():
        out[x | last] = min(out.get(x | last, len(family)), v + 1)
    return out


def check(n, family):
    hits = unions(family)
    tau = hits.get((1 << n) - 1)
    if tau is None:
        return None
    q, r = divmod(n, tau)
    best = [0]*(tau + 1)
    for x, cost in hits.items():
        if cost <= tau:
            best[cost] = max(best[cost], x.bit_count())
    for i in range(tau):
        best[i + 1] = max(best[i + 1], best[i])
    residual = [n - x for x in best]
    bound = [q*(tau - t) + max(r - t, 0) for t in range(tau + 1)]
    for t, (a, b) in enumerate(zip(residual, bound)):
        assert tau - t <= a <= b
        if t >= n - tau:
            assert a == tau - t
    large = [x for x in family if x.bit_count() == q + 1]
    no_packing = not any(all(not (x & y) for x, y in combinations(pack, 2))
                         for pack in combinations(large, r + 1))
    criterion = max(x.bit_count() for x in family) <= q + 1 and no_packing
    tests = residual[1] == bound[1], residual[r + 1] == bound[r + 1]
    assert (residual == bound) == all(tests) == criterion
    return tests


def exhaustive():
    count = tight = 0
    for n in range(1, 6):
        choices = range(1, 1 << n)
        for size in range(1, (len(choices) if n < 5 else 5) + 1):
            for family in combinations(choices, size):
                result = check(n, family)
                if result is not None:
                    count += 1
                    tight += all(result)
        if n == 4:
            assert count == 32412
        unions.cache_clear()
    print(count, "covering families,", tight, "with simultaneous equality")


def partition(sizes):
    out = []
    pos = 0
    for length in sizes:
        out.append(((1 << length) - 1) << pos)
        pos += length
    return check(pos, tuple(out))


if __name__ == "__main__":
    exhaustive()
    assert partition([3, 3, 1]) == (True, False)
    assert partition([4, 2, 2, 2]) == (False, True)
    for n in range(1, 65):
        for tau in range(1, min(n, 8) + 1):
            q, r = divmod(n, tau)
            assert all(partition([q + 1]*r + [q]*(tau - r)))
        unions.cache_clear()
    print("both tests necessary, balanced attainments through 64 observations")
