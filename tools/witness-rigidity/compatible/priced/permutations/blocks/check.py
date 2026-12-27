"""Directly enumerate ordered histories, including residual observations."""

from itertools import product
from math import comb, prod


def subsets(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s
    yield 0


def histories(s, allowed):
    yield (), s
    for b in subsets(s):
        if b and b in allowed:
            for tail, r in histories(s ^ b, allowed):
                yield (b, *tail), r


def count():
    for q in range(1, 8):
        tab = []
        for n in range(8):
            exact = 1 + sum(comb(n, k) * tab[n - k] for k in range(q, n + 1))
            s = (1 << n) - 1
            by_hand = sum(
                1 for _ in histories(s, {b for b in subsets(s) if b.bit_count() >= q})
            )
            assert by_hand == exact
            tab.append(exact)
        if q == 2:
            print("Ordered partial partitions", tab)


def evaluate(s, weights):
    sums = {}
    for path, r in histories(s, weights):
        sums[r] = sums.get(r, 0) + prod(-weights[b] for b in path)
    return sums


def test():
    checked = 0
    for n in range(6):
        s = (1 << n) - 1
        for obs in product(range(n), repeat=n):
            # Build the fibres from scratch and compare every residual coefficient.
            atoms = sorted(set(obs))
            d = (1 << len(atoms)) - 1
            image = {
                t: sum(1 << j for j, x in enumerate(obs) if t >> atoms.index(x) & 1)
                for t in subsets(d)
            }
            charges = [(i % 5) - 2 for i in atoms]
            cost = {
                t: prod(x for i, x in enumerate(charges) if t >> i & 1)
                for t in subsets(d)
            }
            got = evaluate(s, {image[t]: cost[t] for t in subsets(d) if t})
            assert got == {
                image[u]: (-1) ** ((d ^ u).bit_count()) * cost[d ^ u]
                for u in subsets(d)
            }
            checked += len(got)
    print("Signed residual coefficients", checked)
    # Even though both singleton charges equal one, a joint charge
    # of two breaks multiplicativity. The empty-residual sum is zero.
    assert evaluate(3, {1: 1, 2: 1, 3: 2})[0] == 0
    # Removing that union altogether leaves two histories.
    assert evaluate(3, {1: 1, 2: 1})[0] == 2
    assert evaluate(3, {1: 1, 2: 1, 3: 1})[0] == 1
    print("Empty-residual controls", 0, 2, 1)


if __name__ == "__main__":
    count()
    test()
