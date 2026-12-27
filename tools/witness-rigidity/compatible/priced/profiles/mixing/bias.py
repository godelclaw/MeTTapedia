"""Direct tests of the finite three-colouring bounds, including empty cases."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

C = range(3)


def bias(w):
    a, b = min(w), max(w)
    return Fraction(b - a, a + b) if b else Fraction(0)


def avoid(w):
    return tuple(sum(w) - x for x in w)


def local():
    tight = []
    vectors = list(product(range(9), repeat=3))
    for w in vectors:
        z = avoid(avoid(w))
        assert bias(avoid(w)) <= bias(w)
        assert 3 * bias(z) <= bias(w)
        if bias(w) and 3 * bias(z) == bias(w):
            tight.append(w)
    assert (1, 0, 0) in tight
    print(len(vectors), "local tests with", len(tight), "nonconstant equalities")


def path_counts(n, mask, cut):
    # In a cycle remove the edge from n-1 to zero. Retain the selected path edges.
    table = defaultdict(lambda: [0, 0, 0])
    for x in product(C, repeat=n):
        if all(not (mask >> i) & 1 or x[i] != x[i + 1] for i in range(n - 1)):
            table[x[cut:]][x[0]] += 1
    return table


def cycles():
    cases = empty = 0
    for n in range(3, 9):
        # With one child per directed edge the two-step weight is 1/3.
        k = (n - 2) // 2
        e = Fraction(1, 3) ** k
        cut = 2 * k + 1
        assert cut < n
        for mask in range(1 << (n - 1)):
            table = path_counts(n, mask, cut)
            for outside in product(C, repeat=n - cut):
                w = table[outside]
                cases += 1
                empty += int(not sum(w))
                assert bias(avoid(w)) <= e
                for a in avoid(w):
                    assert 2 * (1 - 2 * e) * sum(w) <= 3 * a <= 2 * (1 + 2 * e) * sum(w)
        # Compare the full cycle with the finite bounds.
        p = sum(all(x[i - 1] != x[i] for i in range(n)) for x in product(C, repeat=n))
        assert p <= (2 * (1 + 2 * e)) ** n
        if e <= Fraction(1, 2):
            assert (2 * (1 - 2 * e)) ** n <= p
    print(cases, "cycle tests including", empty, "impossible boundaries")
    # Conditioning the parent beyond the depth permitted by the girth.
    w = path_counts(3, 3, 2)[(0,)]
    assert w == [2, 1, 1]
    assert bias(avoid(w)) == Fraction(1, 5) > Fraction(1, 3) ** 2


def branch():
    # The two children can have correlated allowed assignments.
    pairs = list(product(C, repeat=2))
    for mask in range(1 << len(pairs)):
        allowed = [p for i, p in enumerate(pairs) if (mask >> i) & 1]
        z = [[sum(a != x and b != y for a, b in allowed) for y in C] for x in C]
        first = max(bias(row) for row in zip(*z))
        second = max(bias(row) for row in z)
        assert bias([z[i][i] for i in C]) <= first + second
    print(1 << len(pairs), "joint boundary relations")


if __name__ == "__main__":
    local()
    branch()
    cycles()
