"""Independent checks for families chosen before the filters."""

from itertools import product, combinations
from math import comb


def defect(d, g, q, subset):
    # All centers that this actual filter can defeat.
    mask = 0
    for i, center in enumerate(d):
        if subset >> center & 1:
            seen = {a for j, a in enumerate(g[i]) if j != center and subset >> j & 1}
            if len(seen) < q:
                mask |= 1 << i
    return mask


def universal(d, g, q, k):
    universe = (1 << len(d)) - 1
    bad = {defect(d, g, q, u) for u in range(1 << len(g[0]))}
    reached = {0}
    for _ in range(k):
        reached = {a | b for a in reached for b in bad}
    return universe not in reached


def every_coloring(d, g, q, k):
    for c in product(range(k), repeat=len(d)):
        for i, center in enumerate(d):
            seen = {g[i][z] for j, z in enumerate(d) if z != center and c[i] == c[j]}
            if len(seen) == q:
                break
        else:
            return False
    return True


def compare():
    total = 0
    for d in product(range(2), repeat=3):
        for rows in product(list(product(range(2), repeat=2)), repeat=3):
            for k in (1, 2):
                direct = universal(d, rows, 2, k)
                assert direct == every_coloring(d, rows, 2, k)
                total += 1
    m = 4
    d = list(range(m))
    for raw in product(range(2), repeat=m*(m-1)):
        it = iter(raw)
        g = [[0 if i == j else next(it) for j in d] for i in d]
        for k in (1, 2):
            assert universal(d, g, 2, k) == every_coloring(d, g, 2, k)
            total += 1
    return total


def ordered():
    for m in range(1, 9):
        d = list(range(m))
        g = [[int(i < j) for j in d] for i in d]
        for k in range(1, 5):
            assert universal(d, g, 2, k) == (2*k < m)


def cyclic():
    # Up to permuting the label names, enumerate every cyclic rule.
    results = []
    for q in (3, 4):
        m = 2*q + 1
        passed = tested = 0
        d = list(range(m))
        for a in product(range(q), repeat=m-1):
            if a[0] or len(set(a)) != q or any(a[i] > 1+max(a[:i]) for i in range(1, m-1)):
                continue
            tested += 1
            g = [[-1 if i == j else a[(j-i) % m - 1] for j in d] for i in d]
            # For m = 2q+1 every (q+1)-subset must have a successful center.
            stars = all(any(len({g[i][j] for j in s if j != i}) == q for i in s)
                        for s in combinations(d, q+1))
            assert every_coloring(d, g, q, 2) == stars
            if stars:
                assert universal(d, g, q, 2)
                passed += 1
        results.append((q, tested, passed))
    return results


def products():
    for q in range(2, 15):
        for k in range(1, 101):
            n = q * (4*((k*q-1).bit_length())+4)
            m = k*n+1
            assert m*q*(q-1)**n < q**n
    # Compare the product bound with exact counts on fixed sets.
    for q in range(2, 6):
        for r in range(1, 7):
            missing = sum(len(set(row)) < q for row in product(range(q), repeat=r))
            assert missing <= q * (q-1)**r
            for m in range(r+1, 10):
                assert comb(m, r+1) * missing**(r+1) <= (m*q*(q-1)**r)**(r+1)


if __name__ == "__main__":
    print(compare(), "filter and coloring comparisons")
    ordered()
    print(cyclic())
    products()
    print("32 order thresholds and 1300 dimension inequalities")
