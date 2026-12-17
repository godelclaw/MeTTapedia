"""False positives for quadratic tests on repeated conference sections."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod

from check_equations import inputs, triple_polynomial
from check_golay import C
from check_traces import cross_polynomial, evaluate
from spin_certificate import code
from spins import pairs, residue

GOOD, TRIPLES, BAD = inputs()


def add(x, y):
    """Elements of F3 squared are indexed by their two base-three digits."""
    return (x + y) % 3 + 3*((x//3 + y//3) % 3)


def histogram(colors):
    counter = Counter(add(add(colors[i], colors[j]), colors[k]) for i, j, k in TRIPLES)
    return tuple(counter[x] for x in range(9))


def optimize_pair():
    # On a single block the two equations yield a vector color per position.
    # A common translation and a position permutation preserve each histogram.
    # Pin one color to zero and sort the five others independently per block.
    profiles = {histogram(u+(0,)) for u in combinations_with_replacement(range(9), 5)}
    negative = [add(i, i) for i in range(9)]
    costs = Counter()
    for a, b in product(profiles, repeat=2):
        one = len(GOOD) * (a[0] + b[0])
        both = sum(a[i]*b[j] for i, j in enumerate(negative))
        costs[one+both] += 1
    assert len(profiles) == 236 and min(costs) == 24
    print("Two equations on two copies", len(costs), "different costs,",
          sum(costs.values()), "histogram pairs,", costs[24], "attain the minimum 24")

    other = (1,) + tuple(residue(sum(C[k][i]*C[k][j] for k in (1, 2)))
                         for i, j in pairs(6))
    assert code(6, other) == 0x80c8d0e0d9e1e99ae2aaeb
    flags = [evaluate(cross_polynomial(), x) + 3*evaluate(other, x) for x in range(32)]
    assert sum(flags[x] << (4*j) for j, x in enumerate(BAD)) == 0x13443446671224454457
    passing = [(x, y) for x, y in product(range(32), repeat=2) if not add(flags[x], flags[y])]
    assert all((x in GOOD) == (y in GOOD) for x, y in passing)
    assert len(passing) == 144 + min(costs)


def local_bounds():
    # Recompute the signed moment certificates through degree two.
    reads = [()] + [(i,) for i in range(6)] + list(combinations_with_replacement(range(6), 2))
    for c in range(6):
        for monomial in reads:
            val = sum(all(i in t for i in monomial) for t in TRIPLES if c not in t)
            assert val % 3 == int(not monomial)
    assert all(sum(c not in t for c in range(6)) == 3 for t in TRIPLES)
    # Test all six colors without normalizing away translation.
    costs = Counter(sum((-1 + a[i] + a[j] + a[k]) % 3 for i, j, k in TRIPLES)
                    for a in product(range(3), repeat=6))
    assert min(costs) == 12
    print("Residue sums for 729 affine patterns", dict(sorted(costs.items())))


def odd_powers():
    # Group the diagonal words that survive the local equation by the second signal.
    left = triple_polynomial((0, 1, 2))
    cross = cross_polynomial()
    groups = Counter(evaluate(cross, x) for x in range(32) if not evaluate(left, x))
    assert groups == {0: 12, 1: 2}
    for r in range(1, 16, 2):
        total = 0
        for word in product(groups, repeat=r):
            if all((word[0] + word[i] + word[i+1]) % 3 == 0 for i in range(1, r, 2)):
                assert len(set(word)) == 1
                total += prod(groups[x] for x in word)
        assert total - 12**r == 2**r
    print("One equation short on 1, 3, ..., 15 copies, last error count", total - 12**r)


if __name__ == "__main__":
    local_bounds()
    optimize_pair()
    odd_powers()
