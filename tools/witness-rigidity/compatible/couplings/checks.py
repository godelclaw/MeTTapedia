"""Exact finite controls for simultaneous conditional tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def check_counts(a, b):
    # The special atom is labelled 0 on both sides.
    rows, cols = range(a + 1), range(b + 1)
    pairs = list(product(rows, cols))
    interior = {(i, j) for i, j in pairs if i and j}
    tests = {
        (i, j): [(x == i) != (y == j) for x, y in pairs]
        for i, j in interior
    }
    tests[0] = [(x == 0) != (y != 0) for x, y in pairs]
    d = a * b
    assert len(tests) == d + 1
    p, q = Q(1, 2*a), Q(1, 2*b)
    # Sum all mismatch columns. Its mixed second differences vanish.
    total = {z: sum(t[k] for t in tests.values()) for k, z in enumerate(pairs)}
    assert all(total[i, j] == total[i, 0] + total[0, j] - total[0, 0] for i, j in pairs)
    optimum, budget = (p+q)*d/(d+1), (p+q)*(d-1)/d
    assert 0 <= budget < optimum <= 1

    def plan(drop):
        t = (p+q)/(2*len(tests)) if drop is None else (p+q)/(2*d)
        mass = {z: t if z != drop else Q(0) for z in interior}
        mass[0, 0] = sum(mass.values())
        for i in range(1, a+1):
            mass[i, 0] = p - sum(mass[i, j] for j in range(1, b+1))
        for j in range(1, b+1):
            mass[0, j] = q - sum(mass[i, j] for i in range(1, a+1))
        assert min(mass.values()) >= 0
        assert [sum(mass[i, j] for j in cols) for i in rows] == [Q(1, 2)] + a*[p]
        assert [sum(mass[i, j] for i in rows) for j in cols] == [Q(1, 2)] + b*[q]
        costs = {z: dot([mass[x] for x in pairs], v) for z, v in tests.items()}
        assert sum(costs.values()) == (d+1)*optimum
        if drop is None:
            assert set(costs.values()) == {optimum}
        else:
            assert costs.pop(drop) > budget and set(costs.values()) == {budget}

    plan(None)
    for z in tests:
        plan(z)
    return d + 2


def check_conditionals(p, q):
    # A two by two plan with prescribed first row and first column has
    # a single free value t at (0,0). A conditional inequality cuts its
    # feasible interval. Exact lower and upper cuts suffice in dimension one.
    low, high = max(Q(0), p+q-1), min(p, q)
    samples = [low, (low+high)/2, high]
    mass = [(t, p-t, q-t, 1-p-q+t) for t in samples]
    subsets = list(product([0, 1], repeat=4))
    cuts = {}
    counts = Counter()
    for event, given in product(subsets, repeat=2):
        numerator = [x*y for x, y in zip(event, given)]
        for direction, limit in product([-1, 1], [Q(0), Q(1, 2), Q(1)]):
            loss = tuple(direction*(v-limit*g) for v, g in zip(numerator, given))
            for z in mass:
                c = dot(z, given)
                passed = c == 0 or direction*(dot(z, numerator)/c-limit) <= 0
                assert passed == (dot(z, loss) <= 0)
                counts['null' if c == 0 else 'active'] += 1
            intercept = dot((0, p, q, 1-p-q), loss)
            slope = dot((1, -1, -1, 1), loss)
            if slope:
                split = -intercept / slope
                if low <= split <= high:
                    cuts[slope, split] = loss
    # For contradictory cuts with both active over the original interval,
    # combine their losses so the slope cancels. Read off additive prices.
    for (a, upper), u in cuts.items():
        for (b, lower), v in cuts.items():
            if not (a > 0 > b and lower > upper):
                continue
            g = [-b*x+a*y for x, y in zip(u, v)]
            left = g[0], g[2]
            right = 0, g[1]-g[0]
            rebate = dot((p, 1-p), left) + dot((q, 1-q), right)
            assert all(x+y-rebate < c for (x, y), c in zip(product(left, right), g))
            counts['certificates'] += 1
    return counts


if __name__ == "__main__":
    print(sum(check_counts(a, b) for a, b in product(range(1, 8), repeat=2)),
          "joint distributions on 49 shapes")
    vals = [Q(i, 4) for i in range(5)]
    counts = sum((check_conditionals(p, q) for p, q in product(vals, repeat=2)), Counter())
    assert all(counts[k] > 0 for k in ('null', 'active', 'certificates'))
    print(dict(counts))
