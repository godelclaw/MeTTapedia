"""Check the rank allocations and all lower-dimensional projections."""
from itertools import combinations, product


def thresholds():
    n = 0
    for b in range(6, 601, 6):
        for i in range(b):
            m = b * max(0, i - b // 2)
            assert m <= i**2
            assert i**4 - m**2 >= b**2 * max(0, i - b // 3)**2
            assert m**3 >= b**4 * max(0, i - 2 * b // 3)**2
            n += 1
    return n


def eligible(b, i, xs, marked=True):
    m = b * max(0, i - b // 2)
    if len(xs) == 1:
        return i**2 <= xs[0] < (i + 1)**2
    if len(xs) == 2:
        return max(xs) < i**2 and (not marked or max(xs) >= m)
    return max(xs) < m


def allocate():
    b = 6
    ell = b**2 + b
    r = 3
    cells = list(product(range(ell), repeat=r))
    supports = [s for h in range(1, r + 1) for s in combinations(range(r), h)]
    w = min(len(cells) * b**(2 * (h - 1)) // ell**h for h in range(1, r + 1))
    records = {}
    total = checks = 0
    for s in supports:
        h = len(s)
        a = (h - 1) * (b // 3)
        seen = set()
        escape = (b**2 + h - 1,) * r
        for i in range(b):
            need = w * (max(0, i - a)**2 - max(0, i - a - 1)**2)
            allowed = [x for x in cells if eligible(b, i, [x[j] for j in s])]
            available = [x for x in allowed if x not in seen]
            assert len(available) >= need and escape not in allowed
            seen.update(available[:need])
            total += need
            records[s, i] = allowed + [escape]
    for s, i in records:
        low = {tuple(x[j] for j in s) for x in records[s, i]}
        for t in supports:
            if set(s) < set(t):
                for f in range(i + 1):
                    assert all(tuple(x[j] for j in s) not in low for x in records[t, f])
                    checks += 1
    # Without the forbidden inner box a lower pair can reuse a triple's label.
    assert eligible(b, 5, (0, 0), marked=False) and eligible(b, 5, (0, 0, 0))
    assert not eligible(b, 5, (0, 0))
    return len(cells), total, checks


if __name__ == "__main__":
    print(f"{thresholds()} numerical thresholds")
    d, used, count = allocate()
    print(f"{d} cells, {used} placements, {count} ordered projection checks")
