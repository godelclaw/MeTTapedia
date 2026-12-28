"""Finite controls using direct domination by the coarse policy hull."""

from itertools import product, combinations_with_replacement
from fractions import Fraction


def below(x, a, b):
    # Check whether a convex combination dominates x, by interval intersection.
    lo, hi = 0, 1
    for target, start, end in zip(x, a, b):
        if max(start, end) < target:
            return False
        if start < target:
            lo = max(lo, Fraction(target - start, end - start))
        if end < target:
            hi = min(hi, Fraction(start - target, start - end))
    return lo <= hi


def outcomes(rows, policies):
    return {
        tuple(sum(rows[x][a][i] for x, a in enumerate(f)) for i in range(2))
        for f in policies
    }


def hull(rows, m):
    coarse = outcomes(rows, ([a] * len(rows) for a in range(m)))
    fine = outcomes(rows, product(range(m), repeat=len(rows)))
    # An upper boundary point of a planar polygon lies on a segment
    # between vertices (possibly a singleton).
    return all(
        any(below(x, a, b) for a, b in combinations_with_replacement(coarse, 2))
        for x in fine - coarse
    )


def common(rows, m):
    # For 0/1 payoffs all changes of optimal face are at 0, 1/2 or 1.
    for u, v in [(0, 1), (1, 2), (1, 1), (2, 1), (1, 0)]:
        table = [[u * a + v * b for a, b in row] for row in rows]
        upper = sum(max(r) for r in table)
        if max(map(sum, zip(*table))) != upper:
            assert all(any(r[j] < max(r) for r in table) for j in range(m))
            return False
    return True


def test_policies():
    count = good = 0
    for n, m in [(2, 3), (3, 2)]:
        possible = list(product(product([0, 1], repeat=2), repeat=m))
        for rows in product(possible, repeat=n):
            h = hull(rows, m)
            assert h == common(rows, m)
            good += h
            count += 1
    return count, good


def compatible(a, b):
    if not any(a) or not any(b):
        return True
    if min(a + b) >= 0 or max(a + b) <= 0:
        return True
    return sum(i * j for i, j in zip(a, b)) > 0 and all(
        a[i] * b[j] == a[j] * b[i] for i in range(3) for j in range(3)
    )


def signs():
    directions = [p for p in product(range(5), repeat=3) if p.count(0) >= 1]
    columns = list(product(range(-2, 3), repeat=3))
    scores = {
        a: [sum(i * j for i, j in zip(a, p)) for p in directions] for a in columns
    }
    good = 0
    for a, b in product(columns, repeat=2):
        test = all(x * y >= 0 for x, y in zip(scores[a], scores[b]))
        assert test == compatible(a, b)
        good += test
    assert not compatible((1, -1, 0), (1, -2, 0))
    return len(columns) ** 2, good


def sharp():
    checks = 0
    for m in range(2, 7):
        U = (1 << m) - 1
        for s, t in product(range(1 << m), repeat=2):
            # Histories in s are merged. Requests in t have positive price.
            penalty = [
                [int(i == a and (t >> i) & 1) for a in range(m)]
                for i in range(m)
                if (s >> i) & 1
            ]
            fine = sum(min(row) for row in penalty)
            coarse = min(map(sum, zip(*penalty)), default=0)
            assert (fine != coarse) == (s == t == U)
            checks += 1
    return checks


if __name__ == "__main__":
    print("policy systems, lossless", test_policies())
    print("column pairs, compatible", signs())
    print("support restrictions", sharp())
