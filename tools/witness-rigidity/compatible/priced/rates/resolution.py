"""Direct tests of threshold precision and charges determined by history."""

from fractions import Fraction
from itertools import product, permutations
from math import inf
from repeat import tables, tensor, width


def stable(a, delta):
    # Test each subset directly for a column with a sufficient advantage.
    wins = 0
    for mask in range(1, 1 << len(a)):
        rows = [i for i in range(len(a)) if (mask >> i) & 1]
        if all(
            any(
                col[i] != inf and all(col[i] + delta <= col[j] for j in rows if j != i)
                for col in zip(*a)
            )
            for i in rows
        ):
            wins = max(wins, len(rows))
    return wins


def price(a, q):
    return [[z + t for z in row] for row, t in zip(a, q)]


def resolution():
    tests = 0
    for a in tables(2, (0, 1, inf)):
        b = tensor(a, a)
        assert stable(b, 1) == width(b)
        for delta in (1, 2, 3):
            trip = stable(b, delta)
            assert stable(a, delta) ** 2 <= trip
            for perm in permutations((0, 1, 2, 5)):
                costs = [Fraction(j, 3) for j in perm]
                w = width(price(b, costs))
                assert trip <= len({x // delta for x in costs}) * w
                tests += 1
    print(tests, "margin comparisons")


def sharp():
    a = tensor(((0, 1), (1, 0)), ((0, 1), (1, 0)))
    for k in range(1, 6):
        by_tags = [
            width(price(a, [3 * z for z in t])) for t in product(range(k), repeat=4)
        ]
        assert min(by_tags) == (4 + k - 1) // k
        assert min(
            width(price(a, t)) for t in product(range(7), repeat=4) if len(set(t)) <= k
        ) >= min(by_tags)
    d = Fraction(1, 10**40)
    assert width([[0] * 4 for _ in range(4)]) == 1
    assert width([[0 if i == j else d for i in range(4)] for j in range(4)]) == 4
    print("Five charge budgets and the small perturbation test passed")


if __name__ == "__main__":
    resolution()
    sharp()
