"""Check all coefficients in signed subset formulas and detect sign mistakes."""

from itertools import product
from math import prod


def test(n):
    rows = range(n)
    subsets = [s for s in range(1 << n) if s.bit_count() != 1]
    assert len(subsets) == 2**n - n
    weight = {s: (-1) ** (n - s.bit_count()) for s in subsets}
    matrices = {
        s: [[(int(bool(s & (1 << j))) - int(i == j)) for j in rows] for i in rows]
        for s in subsets
    }
    seen = set()
    sign_needed = False
    for u in product(rows, repeat=n):
        target = int(len(set(u)) == n)
        values = []
        for s, a in matrices.items():
            v = prod(a[i][u[i]] for i in rows)
            if v:
                values.append((s, v))
        value = sum(weight[s] * v for s, v in values)
        assert value == target
        if target:
            assert len(values) == 1
            assert values[0][0] == sum(1 << i for i in rows if u[i] != i)
            seen.add(values[0][0])
        else:
            j = next(j for j in rows if j not in u)
            assert {(s ^ (1 << j), v) for s, v in values} == set(values)
        unsigned = sum(v for _, v in values)
        assert (unsigned - target) % 2 == 0
        if unsigned != target:
            sign_needed = True
        for d in (-3, -1, 1, 3, 7):
            assert sum((d * weight[s] * v) % 4 for s, v in values) % 4 == d * target % 4
    assert seen == set(subsets)
    if n >= 3:
        assert sign_needed
    print(n, n**n, len(subsets), sign_needed)


if __name__ == "__main__":
    print("dimension maps active_terms sign_matters")
    for n in range(7):
        test(n)
