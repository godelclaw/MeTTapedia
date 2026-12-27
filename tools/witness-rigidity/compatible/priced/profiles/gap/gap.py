"""Direct small tests of the growth gap using exact arithmetic."""

from fractions import Fraction as F
from itertools import combinations, product


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            bit = x & -x
            if bit not in basis:
                basis[bit] = x
                break
            x ^= basis[bit]
    return len(basis)


def compatible(x, y):
    return all(a != b for a, b in zip(x, y, strict=True))


def census():
    total = exact = 0
    for n in range(7):
        words = list(product(range(3), repeat=n))
        pairs = list(combinations(range(n), 2))
        edge_masks = [
            sum(1 << j for j, y in enumerate(words) if y[u] != y[v]) for u, v in pairs
        ]
        # Symmetry of the unrestricted table lets us read each column as a row.
        tests = [
            sum(1 << j for j, y in enumerate(words) if compatible(x, y)) for x in words
        ]
        best = F(0)
        low = 2**n
        losses = 0
        for mask in range(1 << len(pairs)):
            live = (1 << len(words)) - 1
            for i, edge in enumerate(edge_masks):
                if mask >> i & 1:
                    live &= edge
            d = len({r & live for r in tests} - {0})
            z = live.bit_count()
            cols = []
            while live:
                bit = live & -live
                cols.append(tests[bit.bit_length() - 1])
                live ^= bit
            r = rank(cols)
            assert r <= min(2**n, z)
            total += 1
            if d == 3**n:
                exact += 1
                assert r**4 >= 12**n and z >= 2**n
                if n:
                    assert d * 100 ** (2 * n) < r * 127 ** (2 * n)
                low = min(low, r)
            elif r and r**4 < 12**n:
                losses += 1
            if r:
                best = max(best, F(d, r))
        print(
            "size",
            n,
            "min binary rank at full D",
            low,
            "max D/r",
            best,
            "violations without full D",
            losses,
        )
    assert (total, exact) == (33868, 4940)


def cycles():
    for m in (4, 6, 8, 10):
        paths = [(c,) for c in range(3)]
        for _ in range(m - 1):
            paths = [w + (c,) for w in paths for c in range(3) if w[-1] != c]
        words = [w for w in paths if w[0] != w[-1]]
        choices = [w for w in words if w[0] != 2]
        assert len(words) == 2**m + 2
        assert 3 * len(choices) == 2 * len(words)
        assert len(choices) ** 4 >= 12**m
        for y in choices:
            x = (1 - y[0],) + tuple(
                3 - a - b for a, b in zip(y[:-1], y[1:], strict=True)
            )
            assert [w for w in choices if compatible(x, w)] == [y]
        print("cycle", m, "words", len(words), "identity", len(choices))
    assert 5**4 < 12**3 and 6 < 2**3  # triangle
    assert 15 < 2**4  # square


def rates():
    a = F(127, 100)
    b = F(128558, 100000)
    assert F(3) ** 4 < 12 * a**8
    assert a < b and b**92 < F(3, 2) ** 57
    assert 12**6 * 3**4 <= (2**7) ** 4
    assert b**13 > F(3, 2) ** 8
    print("full ceiling", a, "strictly below", b)


if __name__ == "__main__":
    rates()
    cycles()
    census()
