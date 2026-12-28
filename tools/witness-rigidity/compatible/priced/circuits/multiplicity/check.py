"""Independent finite checks of prime-power filters and collision verifiers."""

from collections import Counter
from itertools import product, combinations
from math import comb, prod


def less(a, b, m):
    result = False
    for i in range(m):
        u, v = (a >> i) & 1, (b >> i) & 1
        result = (not u and v) or ((not u or v) and result)
    return bool(result)


def signed(c, q):
    return sum((-1) ** i * comb(c, i) for i in range(q))


def slots(m, p, q):
    words = range(1 << m)
    options = list(product((0, 1), words))
    legal = Counter()
    for row in product(options, repeat=q - 1):
        if any(not a and x for a, x in row):
            continue
        if any(
            b and (not a or not less(x, y, m)) for (a, x), (b, y) in zip(row, row[1:])
        ):
            continue
        selected = tuple(x for a, x in row if a)
        legal[selected] += 1
    assert legal == Counter(xs for j in range(q) for xs in combinations(words, j))
    for mask in range(1 << len(words)):
        rows = [xs for xs in legal if all(mask >> x & 1 for x in xs)]
        assert sum((-1) ** len(xs) for xs in rows) == signed(mask.bit_count(), q)
        codes = range(1 << p.bit_length())
        value = sum(z < p - 1 if len(xs) % 2 else z == 0 for xs in rows for z in codes)
        assert value % p == (mask.bit_count() % q == 0)
    return len(options) ** (q - 1)


def invert(n, p, q):
    # Recover coefficients without using the prime-power identity.
    a = [int(t.bit_count() % q == 0) for t in range(1 << n)]
    for i in range(n):
        for t in range(1 << n):
            if (t >> i) & 1:
                a[t] = (a[t] - a[t ^ (1 << i)]) % p
    for t, b in enumerate(a):
        j = t.bit_count()
        assert b == ((-1) ** j if j < q else 0) % p


def collisions():
    pairs = list(combinations(range(4), 2))
    masses = Counter()
    for row in product(range(16), repeat=4):
        a = sum(row[i] == row[j] for i, j in pairs)
        b = sum(row[i] in row[:i] for i in range(4))
        d = len(set(row)) == 4
        assert (a == 0) == (b == 0) == d
        assert signed(a, 4) * signed(b, 2) % 2 == (a % 4 == 0 and b % 2 == 0)
        masses[a, b] += 1
    assert masses[0, 0] == 16 * 15 * 14 * 13
    assert masses[2, 2] and masses[6, 3]
    assert all(not a or a % 4 or b % 2 for a, b in masses)
    return masses


def main():
    for m in range(9):
        for x, y in product(range(1 << m), repeat=2):
            assert less(x, y, m) == (x < y)
    pp = [(p, p**r) for p in (2, 3, 5, 7, 11) for r in range(8) if p**r <= 128]
    for p, q in pp:
        invert(12, p, q)
        for c in range(1001):
            assert signed(c, q) % p == (c % q == 0)
    cases = sum(slots(m, p, q) for p, q in pp if q <= 5 for m in range(3))
    for counts in product(range(30), repeat=3):
        levels = (3, 9, 27)
        assert prod(signed(c, q) for c, q in zip(counts, levels)) % 3 == all(
            c % q == 0 for c, q in zip(counts, levels)
        )
    # A dummy bit can create divisibility. Unordered encodings with
    # multiplicity or repeated witnesses ruin the alternating count.
    assert 2 * 1 % 2 == 0 and 1 % 2
    assert (1 - 2 + 2) % 3 != signed(2, 3) % 3
    assert (1 - 1 + 1) % 3 != signed(1, 3) % 3
    assert signed(4, 3) % 2 != int(4 % 3 == 0)
    print(f"{cases} padded rows, {len(pp)} filters, 27000 joint tests")
    print(
        "Pair witnesses and duplicate positions on four words",
        sorted(collisions().items()),
    )


if __name__ == "__main__":
    main()
