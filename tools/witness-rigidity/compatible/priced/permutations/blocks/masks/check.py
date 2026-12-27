"""Check signs, masks, and both matrix expansions with integer arithmetic."""

from itertools import product, permutations
from math import factorial, prod


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        yield (*p, (n - 1,))
        for i, b in enumerate(p):
            yield (*p[:i], (*b, n - 1), *p[i + 1 :])


def table(n):
    for partition in partitions(n):
        p = [b for b in partition if len(b) > 1]
        selected = set().union(*p)
        sgn = prod((-1) ** (1 + len(b)) for b in p)
        rows = [
            next((set(b) - {i} for b in p if i in b), selected | {i}) for i in range(n)
        ]
        yield rows, sgn * factorial(len(p)), p, selected


def expansion(X, signed):
    if not X:
        return 1
    return sum(
        v
        * (-1 if signed and j % 2 else 1)
        * expansion([row[:j] + row[j + 1 :] for row in X[1:]], signed)
        for j, v in enumerate(X[0])
        if v
    )


def sign(x):
    return (-1) ** sum(a > b for i, a in enumerate(x) for b in x[i + 1 :])


def check(n):
    terms = list(table(n))
    count = sum(abs(w) for _, w, _, _ in terms)
    assert count == [1, 1, 2, 5, 18, 77, 408][n]
    values = {}
    for rows, w, p, s in terms:
        for x in product(*rows):
            values[x] = values.get(x, 0) + w
        for x in permutations(range(n)):
            good = {i for i in range(n) if x[i] != i} == s and all(
                x[i] in b for b in p for i in b
            )
            assert all(x[i] in rows[i] for i in range(n)) == good
            assert all(i in rows[x[i]] for i in range(n)) == good
    for x in product(range(n), repeat=n):
        assert values.get(x, 0) == (sign(x) if len(set(x)) == n else 0)
    for k in range(3):
        X = [
            [
                ((7 * i + 11 * j + 2 * i * j + i * j * j + k * (i + j + 3) + 2) % 13)
                - 6
                for j in range(n)
            ]
            for i in range(n)
        ]
        total = 0
        det = 0
        for rows, w, _, _ in terms:
            Y = [
                [x if j in a else 0 for j, x in enumerate(row)]
                for row, a in zip(X, rows)
            ]
            total += w * expansion(Y, True)
            det += w * prod(map(sum, Y))
        assert total == expansion(X, False)
        assert det == expansion(X, True)
    print(n, len(terms), count, n**n)


if __name__ == "__main__":
    print("n families ordered maps")
    for n in range(7):
        check(n)
    # Dropping the ordering multiplicity fails on two disjoint transpositions.
    x = (1, 0, 3, 2)
    raw = sum(
        1 if w > 0 else -1
        for rows, w, _, _ in table(4)
        if all(x[i] in rows[i] for i in range(4))
    )
    assert raw == 0 and sign(x) == 1
