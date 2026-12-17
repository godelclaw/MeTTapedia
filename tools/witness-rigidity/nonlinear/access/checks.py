"""Exact finite checks of the observation bounds. Python 3.10 or later."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def rank(rows):
    """Gaussian elimination over F_3."""
    pivots = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                pivots[i] = [(x * a[i]) % 3 for x in a]
                break
            a = [(x - a[i] * y) % 3 for x, y in zip(a, pivots[i])]
    return len(pivots)


def graded(states, costs, blocks, multiplicity, limit):
    """Boolean cells are idempotent, so squarefree monomials suffice."""
    cells = range(len(costs))
    assert all(sum(i in a for a in blocks) >= multiplicity for i in cells)
    patterns = [(sum(row[i] * 2**i for i in cells), row) for row in states]
    assert len({key for key, _ in patterns}) == len(states)
    columns = []
    for exps in product(range(2), repeat=len(costs)):
        support = {i for i in cells if exps[i]}
        cost = sum(costs[i] for i in support)
        col = tuple(prod(row[i] for i in support) for row in states)
        columns.append((support, cost, col))
    for d in range(limit + 1):
        dim = rank(c for _, p, c in columns if p <= d)
        local, profile = [], []
        for a in blocks:
            local.append(rank(c for s, p, c in columns if s <= a and p <= d))
            value = 0
            for k in range(d + 1):
                old = [c for _, p, c in columns if p < k]
                new = [c for s, p, c in columns if p == k and s <= a]
                value += rank(old + new) - rank(old)
            profile.append(value)
        assert dim**multiplicity <= prod(profile) <= prod(local)
    return dim, local, profile


def check_profiles():
    states = [x + (x[0] * x[1], x[2] * x[3]) for x in product(range(2), repeat=4)]
    pairs = [{0, 1}, {2, 3}, {4, 5}]
    cover = [set(range(6)) - a for a in pairs]
    a = graded(states, [1] * 6, pairs, 1, 6)
    assert a == (16, [4, 4, 4], [3, 3, 4])
    print("disjoint", a)
    for cost in ([1] * 6, [1] * 4 + [0, 0], [1] * 4 + [2, 2]):
        print("two covers per cell", cost, graded(states, cost, cover, 2, sum(cost)))
    samples = list(product(range(2), repeat=3))
    for mask in range(256):
        points = [x for i, x in enumerate(samples) if mask >> i & 1]
        for cost in ([1, 1, 1], [1, 0, 2], [0, 0, 0]):
            graded(points, cost, [{0, 1}, {0, 2}, {1, 2}], 2, sum(cost))


def check_responses():
    # Degree d=2 with two advice bits and public degree one.
    def response(x):
        c = [2 - x[0]*x[1] - x[2]*x[3], 2 - x[4] - x[5], 2 - x[6] - x[7]]
        return tuple((c[0]+a*c[1]+b*c[2]) % 3 for a, b in product(range(2), repeat=2))

    top = (1,) * 8
    for x in product(range(2), repeat=8):
        assert (response(x) == (0, 0, 0, 0)) == (x == top)
    # A single label is shared by all questions.
    readers = (lambda h: h, lambda h: h)
    sets = [{h for h in range(2) if read(h) == i} for i, read in enumerate(readers)]
    assert all(sets) and not set.intersection(*sets)
    # Uniform max-product score versus a threshold forcing one scarce label.
    labels = range(5)
    groups = [{0, i} for i in range(1, 5)]
    score = lambda weights, a: max(weights[i] * weights[j] for i in a for j in a)
    assert all(score([1]*5, g) == score([1]*5, set(labels)) for g in groups)
    passing = [set(g) for g in product(labels, repeat=2) if score([2, 1, 1, 1, 1], g) >= 4]
    assert all(0 in g for g in passing)
    print("response, common-label and score controls passed")


def affine_pair(length):
    """Each affine polynomial sees all bits in both blocks."""
    n = 2 * length
    words = list(product((-1, 1), repeat=n))
    mask = [set(), set()]
    targets = [(prod(x[:length]), prod(x[length:])) for x in words]
    for coeff in product(range(3), repeat=n):
        values = [sum(a*b for a, b in zip(coeff, x)) for x in words]
        rows = [[0] * 3 for _ in range(2)]
        for i, (val, target) in enumerate(zip(values, targets)):
            for j in (0, 1):
                rows[j][(target[j] - val) % 3] |= 1 << i
        for j in (0, 1):
            mask[j].update(rows[j])
    optimum = max((x & y).bit_count() for x in mask[0] for y in mask[1])
    print("two affine ternary responses, length", length, "maximum", optimum, "of", 2**n)
    return optimum


def compare(length, degree, blocks):
    # The published blockExcess uses natural subtraction above floor(length/2).
    counts = [comb(length, j) for j in range(length+1)]
    limit = degree * blocks
    hist = [sum(counts[:length//2+1])] + counts[length//2+1:length//2+1+limit]
    ways = [1] + [0] * limit
    for _ in range(blocks):
        ways = [sum(ways[j-i]*v for i, v in enumerate(hist[:j+1])) for j in range(limit+1)]
    old = sum(ways)
    new = sum(counts[:(length+degree)//2+1])**blocks
    total = 2**(length*blocks)
    assert new <= old <= total
    print(length, degree, blocks, *(f"{float(z):.8g}" for z in
          (Fraction(old, total), Fraction(new, total), Fraction(old, new))))


if __name__ == "__main__":
    check_profiles()
    check_responses()
    assert affine_pair(2) == 9
    assert affine_pair(3) == 36
    print("length degree blocks aggregate_fraction separate_fraction ratio")
    for args in [(2, 1, 2), (3, 1, 2), (15, 2, 8), (63, 4, 8),
                 (15, 1, 16), (255, 4, 32), (63, 63, 3)]:
        compare(*args)
