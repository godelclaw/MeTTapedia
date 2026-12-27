"""Direct cover searches and checks of product and order bounds on small tables."""

from itertools import permutations, product
from math import inf


def width(a):
    # For every offered subset explicitly minimize over all its submenus.
    reports = [
        tuple(
            min((p for i, p in enumerate(col) if (s >> i) & 1), default=inf)
            for col in zip(*a)
        )
        for s in range(1 << len(a))
    ]
    return max(
        min(t.bit_count() for t in range(s + 1) if t & s == t and reports[t] == report)
        for s, report in enumerate(reports)
    )


def restrictions(a, q):
    return tuple(tuple(inf if y == inf else p for y in row) for row, p in zip(a, q))


def counts(a):
    return width(restrictions(a, [0] * len(a))), max(
        width(restrictions(a, q)) for q in permutations(range(len(a)))
    )


def fraction(a):
    orders = list(permutations(range(len(a))))
    d = len(orders)
    for col in zip(*a):
        for i, p in enumerate(col):
            if p == inf:
                continue
            d = min(
                d,
                sum(
                    all(y == inf or q[j] > q[i] or y <= p for j, y in enumerate(col))
                    for q in orders
                ),
            )
    return d, len(orders)


def tables(n, alphabet):
    return product(product(alphabet, repeat=n), repeat=n)


def context():
    tight, changed, disjoint = 0, 0, 0
    supports = {}
    for a in tables(3, (0, 1, inf)):
        s = restrictions(a, [0] * 3)
        if s not in supports:
            supports[s] = counts(a)
        u, t = supports[s]
        w = width(a)
        d, m = fraction(a)
        assert u <= w and w * d <= t * m
        tight += w > t and w * d == t * m
        changed += w > t
        disjoint += u < t < w
    assert len(supports) == 512 and changed and tight
    print(
        "19683 ternary cost tables,",
        changed,
        "exceed static,",
        tight,
        "sharp after order discount,",
        disjoint,
        "strict at both comparisons",
    )


def tensor(a, b):
    return tuple(tuple(x + y for x in r for y in s) for r in a for s in b)


def repetition():
    sizes = {a: counts(a) for a in tables(2, (0, inf))}
    strict = [0, 0]
    for (a, (u, t)), (b, (v, s)) in product(sizes.items(), repeat=2):
        i, j = counts(tensor(a, b))
        assert i >= u * v and j >= t * s
        strict[0] += i > u * v
        strict[1] += j > t * s
        if a == b and t:
            assert t * t <= (2 * (t - 1) + 1) * i
    print("256 products, strict gains for free and ordered", strict)
    a = ((0, 1), (1, 0))
    assert counts(tensor(a, a)) == (1, 1)
    assert width(tensor(a, a)) == 4
    visible = tuple(
        tuple(inf if i // 3 != j // 3 else int(i != j) for j in range(6))
        for i in range(6)
    )
    assert counts(visible) == (2, 2) and width(visible) == 6
    assert fraction(visible) == (240, 720)
    print("Four binary words and six visible pairs attain their predicted bounds")


if __name__ == "__main__":
    context()
    repetition()
