"""Integer row reconstruction by elementary operations. Python 3.10+."""

from itertools import product

from powers import rank


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def combine(row, table):
    return [sum(x * a for x, a in zip(row, col, strict=True)) for col in zip(*table)]


def generators(table):
    """Keep both the change of generators and its inverse until deletion."""
    n = len(table)
    basis = [list(row) for row in table]
    change = identity(n)
    inverse = identity(n)
    d = 0
    for j in range(len(table[0])):
        while any(row[j] for row in basis[d:]):
            p = min(
                (i for i in range(d, n) if basis[i][j]), key=lambda i: abs(basis[i][j])
            )
            for a in (basis, change):
                a[d], a[p] = a[p], a[d]
            for row in inverse:
                row[d], row[p] = row[p], row[d]
            for i in range(d + 1, n):
                q = basis[i][j] // basis[d][j]
                for a in (basis, change):
                    a[i] = [x - q * y for x, y in zip(a[i], a[d])]
                for row in inverse:
                    row[d] += q * row[i]
            if not any(row[j] for row in basis[d + 1 :]):
                d += 1
                break
    assert not any(any(row) for row in basis[d:])
    assert d == rank([dict(enumerate(row)) for row in table], 0)
    width = max(1, d)
    right = basis[:width]
    left = [row[:width] for row in inverse]
    assert [combine(row, table) for row in change[:width]] == right
    assert [combine(row, right) for row in left] == [list(row) for row in table]
    return left, right


def reconstruct(values, n):
    table = [values]
    layers = []
    for i in range(n - 1):
        split = len(table[0]) // 2
        table = [block for row in table for block in (row[:split], row[split:])]
        l, table = generators(table)
        layers.append([l[::2], l[1::2]])
        cut = [
            dict(enumerate(values[k : k + split])) for k in range(0, len(values), split)
        ]
        assert len(table) == max(1, rank(cut, 0))
    layers.append([[[row[i]] for row in table] for i in range(2)])
    for word, v in zip(product((0, 1), repeat=n), values, strict=True):
        row = [1]
        for x, m in zip(word, layers, strict=True):
            row = combine(row, m[x])
        assert row == [v]


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for verification")
    for v in product((-1, 0, 1), repeat=8):
        reconstruct(v, 3)
    print(3**8, "integer tables reconstructed at the rational cut widths")
    l, b = generators([[2], [3]])
    assert abs(b[0][0]) == 1 and len(b) == 1
    print("generating 2 and 3", l, b)
    for m in range(1, 127):
        reconstruct([((m + i) ** 3 - 25 * m * i) % 37 - 18 for i in range(16)], 4)
    for m in range(2, 10):
        # The three rows [1,0,0], [0,2,0], [0,0,1] generate this many vectors.
        image = {(a, 2 * b % m, c) for a, b, c in product(range(m), repeat=3)}
        if m == 2:
            assert len(image) == m**2
        else:
            assert len(image) > m**2
    print("126 four-bit tables and square minors modulo 2 through 9 verified")


if __name__ == "__main__":
    main()
