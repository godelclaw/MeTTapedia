"""Independent enumeration of stop positions and restricted initial orders."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, perm


def cut(n, m):
    # Place m indistinguishable stops into a random word with n ordinary sites.
    return [Fraction(comb(n+m-k-1, m-1), comb(n+m, m)) for k in range(n+1)]


def distribution(n):
    for m in (1, 3, 5, 23, 100000):
        p = cut(n, m)
        assert sum(p) == 1
        for a in range(n+1):
            # First a given elements in any relative order must be marked.
            total = sum(v*comb(k, a) for k, v in enumerate(p)) / comb(n, a)
            assert total == Fraction(1, comb(a+m, a))
            assert total/factorial(a) == Fraction(1, perm(a+m, a))
            for r in range(1, n-a+1):
                assert m**r * Fraction(1, comb(a+r+m, a+r)) <= (
                    factorial(a+r) * total/factorial(a))


def check(n, t):
    universe = set(range(n))
    rows = list(map(frozenset, combinations(universe, t)))
    # All rows and all excluded sites outside the target maximize interference
    # at budget n. Use the blockers given by relative complements.
    stops = 2 * (1+2**(t+1)) * factorial(2*t+2)
    p = cut(n, n*stops)
    desired = Fraction(1, 2*perm(n*stops+t+1, t+1))
    orders = list(permutations(universe))
    for target in permutations(universe, t+1):
        chosen = set(target)
        forbidden = universe-chosen
        count = [0]*(n+1)
        for order in orders:
            if tuple(x for x in order if x in chosen) != target:
                continue
            for k in range(t+1, n+1):
                early = set(order[:k])
                if chosen <= early and early.isdisjoint(forbidden):
                    assert all(not a <= early or a <= chosen for a in rows)
                    count[k] += 1
        observed = sum(c*v for c, v in zip(count, p))/factorial(n)
        assert observed >= desired
    print(n, t, perm(n, t+1), "ordered targets, ratio to lower bound",
          round(float(observed/desired), 6))


if __name__ == "__main__":
    for n in range(1, 20):
        distribution(n)
    for t in (1, 2, 3):
        check(6, t)
