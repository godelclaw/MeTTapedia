"""Direct tests of separate and simultaneous width one over residue rings."""

from itertools import product


def tuples(m, n):
    return product(range(m), repeat=n)


def test(m):
    # All width-one factorizations for the first and the second split.
    left = {
        tuple(i * j % m for i in a for j in b)
        for a, b in product(tuples(m, 2), tuples(m, 4))
    }
    right = {
        tuple(i * j % m for i in a for j in b)
        for a, b in product(tuples(m, 4), tuples(m, 2))
    }
    global_tables = {
        tuple(i * j * k % m for i, j, k in product(a, b, c))
        for a, b, c in product(tuples(m, 2), repeat=3)
    }
    assert left & right == global_tables
    assert left - right and right - left
    print(m, len(left), len(right), len(global_tables))
    if m == 4:
        # Nonzero matrix, all order-two minors zero, no width-one factorization.
        small = {
            tuple(i * j % m for i in a for j in b)
            for a, b in product(tuples(m, 2), repeat=2)
        }
        a, b, c, d = 2, 0, 0, 2
        assert (a * d - b * c) % m == 0 and (a, b, c, d) not in small
        assert {k % 2 for k in (a, b, c, d)} == {0}
        assert (2, 0, 0, 0) in small


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for verification")
    for modulus in range(2, 9):
        test(modulus)
