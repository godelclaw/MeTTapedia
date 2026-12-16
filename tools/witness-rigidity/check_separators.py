"""Audit grid separators on full truth tables and repeated carry examples."""

from itertools import product
from math import prod
from random import Random

from check_closures import direct, recurrent
from layer_closure import project, separators, slots, unproject


def boolean_degree(table, n, p):
    """Recover every squarefree coefficient by differences."""
    coeff = list(table)
    for k in range(n):
        bit = 1 << k
        for x in range(1 << n):
            if x & bit:
                coeff[x] = (coeff[x] - coeff[x ^ bit]) % p
    return max(x.bit_count() for x, c in enumerate(coeff) if c)


def audit(n, p, mask, full):
    layers = {j for j in range(n+1) if mask >> j & 1}
    answers = separators(n, p, layers)
    degrees = tuple(a.degree if a else n+1 for a in answers)
    expected = direct(n, p, mask) if full else recurrent(n, p, mask)
    assert degrees == expected, (n, p, layers, degrees, expected)
    count = 0
    for j, a in enumerate(answers):
        assert (a is None) == (j in layers)
        if a is None:
            continue
        count += 1
        assert sum(a.example) == j and a.evaluate(a.example)
        if full:
            table = [a.evaluate(bits) for bits in product((0, 1), repeat=n)]
            assert all(not v for x, v in enumerate(table) if x.bit_count() in layers)
            assert boolean_degree(table, n, p) == a.degree
    return count


def grid_tests(rng):
    total = 0
    for p in (2, 3, 5, 7, 11):
        for n in range(257):
            shape = tuple(slots(n, p))
            assert prod(a+1 for a, _ in shape) <= (n+1)**2
            assert sum(a*w for a, w in shape) == n
            for _ in range(10):
                y = tuple(rng.randrange(a+1) for a, _ in shape)
                x = unproject(y, n, p)
                assert project(x, p) == y
                assert len(x) == n and sum(x) == sum(v*w for v, (_, w) in zip(y, shape))
                total += 1
    print(f"grid round trips={total}")


def main():
    rng = Random(50137)
    grid_tests(rng)
    complete = larger = 0
    for p in (2, 3, 5, 7):
        for n in range(9):
            for mask in range(1 << (n+1)):
                complete += audit(n, p, mask, True)
        for n in range(9, 17):
            for _ in range(4):
                larger += audit(n, p, rng.randrange(1 << (n+1)), False)
        print(f"through p={p} truth tables={complete} larger certificates={larger}", flush=True)
    assert complete == 16388


if __name__ == "__main__":
    main()
