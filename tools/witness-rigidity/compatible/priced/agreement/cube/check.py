"""Check balance by direct conditioning and the distance bound by integer arithmetic."""

from itertools import product


def check(n, table):
    size = 1 << n
    vals = range(size)
    weights = [sum(table[x * size + (x ^ d)] for x in vals) for d in vals]
    discrepancy = sum(
        abs(size * table[x * size + y] - weights[x ^ y])
        for x, y in product(vals, repeat=2)
    )
    total = 0
    for i in range(n):
        bit = 1 << i
        for u, v in product((x for x in vals if not x & bit), repeat=2):
            a, b, c, d = [
                table[(u | f) * size + (v | g)] for f, g in product((0, bit), repeat=2)
            ]
            total += max(abs(a + b - c - d), abs(a + c - b - d))
    assert (total == 0) == (discrepancy == 0)
    assert discrepancy <= size * total
    if not total:
        assert all(
            sum(table[x * size + y] for x in vals) * size == sum(table) for y in vals
        )
    return total == 0, total > 0 and discrepancy == size * total


def main():
    for n, alphabet in [(1, range(-3, 4)), (2, range(2))]:
        tested = exact = tight = 0
        for table in product(alphabet, repeat=4**n):
            fair, sharp = check(n, table)
            tested += 1
            exact += fair
            tight += sharp
        print(n, "bits", tested, "tables", exact, "fair", tight, "nonzero equalities")
    for n in range(1, 8):
        size = 1 << n
        t = [x & 1 for x, y in product(range(size), repeat=2)]
        assert check(n, t) == (False, True)
    # Both vectors are uniform, but one coordinate of the right vector
    # reveals a different coordinate of the left vector.
    swap = [int(y == (x >> 1) + 2 * (x & 1)) for x, y in product(range(4), repeat=2)]
    assert all(sum(swap[4 * i : 4 * i + 4]) == sum(swap[i::4]) == 1 for i in range(4))
    assert not check(2, swap)[0]

    # The binary assumption matters. Reflection on three labels has
    # uniform marginals and is not invariant under diagonal translation.
    def w(i, j):
        return int((i + j) % 3 == 0)

    assert all(
        sum(w(i, j) for i in range(3)) == sum(w(j, i) for i in range(3)) == 1
        for j in range(3)
    )
    assert w(0, 0) != w(1, 1)


if __name__ == "__main__":
    main()
