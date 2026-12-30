"""Enumerate simple incidence families and test the finite leading bounds."""
from itertools import combinations


def obstruction(columns, size):
    """Minimum size of a nonempty subfamily with no private column."""
    value = [size+1]*(1 << size)
    for mask in range(1, len(value)):
        if all((column & mask).bit_count() != 1 for column in columns):
            value[mask] = mask.bit_count()
        sub = mask
        while sub:
            bit = sub & -sub
            value[mask] = min(value[mask], value[mask ^ bit])
            sub ^= bit
    return value


def census(K, points):
    # A point is represented by its set of incident column indices.
    cols = [sum(1 << i for i, x in enumerate(points) if x & 1 << k) for k in range(K)]
    single = sum(1 << i for i, x in enumerate(points) if x.bit_count() == 1)
    pair = sum(1 << i for i, x in enumerate(points) if x.bit_count() == 2)
    stop = obstruction(cols, len(points))
    bounds = 0
    for family, first in enumerate(stop):
        M = family.bit_count()
        loads = [(column & family).bit_count() for column in cols]
        s = (family & single).bit_count()
        p = (family & pair).bit_count()
        assert s <= K and first > 2
        assert 3*M <= sum(loads)+2*K+p
        for t in range(1, min(5, (first-1)//2)+1):
            D = next(d for d in range(K+1) if K < (d+1)**t)
            assert p <= (D+t)*K
            assert 3*M <= K*(max(loads)+D+t+2)
            bounds += 1
    print(K, "columns,", len(stop), "families,", bounds, "bounds")


def cycle():
    # Path sets can share endpoints with different edges without
    # selectivity on the full symmetric difference.
    points = [(1 << i) | (1 << ((i+1) % 10)) for i in range(10)]
    cols = [sum(1 << i for i, x in enumerate(points) if x & 1 << k) for k in range(10)]
    assert obstruction(cols, 10)[-1] == 10
    left, right = 31, 31 << 5

    def odd(side):
        return {k for k, col in enumerate(cols) if (col & side).bit_count() % 2}

    assert odd(left) == odd(right) == {0, 5}
    assert left != right
    print("ten-cycle has distinct five-edge routes with identical odd endpoints")


def squeeze():
    for c in range(1, 101):
        lower = max(42*c, 3*(6*c)**5)
        q = 1 << (lower-1).bit_length()
        D, P = q//(6*c), q*q//512
        assert (D+1)**5 > 3*q**4
        assert 3*c*(D+7) <= q
        K = (3*q**5+q+D+6)//(q+D+7)
        assert 3*c*q**4 <= c*K+q**4
        assert c*(3*q**4+8*q*(P+1)) <= 3*c*q**4+q**4
    print(c, "finite precision parameters")


if __name__ == "__main__":
    census(4, list(range(1, 16)))
    census(6, [(1 << i) | (1 << j) for i, j in combinations(range(6), 2)])
    cycle()
    squeeze()
