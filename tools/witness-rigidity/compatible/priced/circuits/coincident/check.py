"""Check the two-block extension against subset sums and cycle enumeration."""

from itertools import permutations


def transform(a, p=2):
    b = a.copy()
    d = 1
    while d < len(b):
        for i in range(len(b)):
            if i & d:
                b[i] = (b[i] + b[i ^ d]) % p
        d *= 2
    return b


def check(f):
    m = len(f)
    u = m - 1
    a = [f[s] * int(s & t == s) for s in range(m) for t in range(m)]
    b = [a[t * m + s] for s in range(m) for t in range(m)]
    assert transform(a) == b
    c = [x ^ y for x, y in zip(a, b)]
    if f[u]:
        assert c[-1] != f[u]
    c[-1] ^= f[u]
    assert transform(c) == c
    assert c[u::m] == f
    assert [sum(c[i : i + m]) % 2 for i in range(0, m * m, m)] == transform(f)
    want = [
        f[s & t] if (s != t and s & t in (s, t)) or s == t == u else 0
        for s in range(m)
        for t in range(m)
    ]
    assert c == want


def single(m, mask):
    if mask.bit_count() != m:
        return 0
    i = 0
    seen = set()
    for _ in range(m):
        row = (mask >> (i * m)) & ((1 << m) - 1)
        if i in seen or row.bit_count() != 1:
            return 0
        seen.add(i)
        i = row.bit_length() - 1
    return int(i == 0)


def cycles(m):
    expected = set()
    for perm in permutations(range(1, m)):
        walk = (0,) + perm + (0,)
        expected.add(sum(1 << (i * m + j) for i, j in zip(walk, walk[1:])))
    f = [single(m, i) for i in range(1 << (m * m))]
    assert {i for i, b in enumerate(f) if b} == expected
    check(f)
    assert {
        i for i, b in enumerate(transform(f)) if b and i.bit_count() <= m
    } == expected
    return len(f) ** 2


def main():
    count = 0
    for v in range(4):
        for mask in range(1 << (1 << v)):
            check([(mask >> i) & 1 for i in range(1 << v)])
            count += 1
    for v in range(4, 7):
        for mask in range(1 << v):
            check([int(i == mask) for i in range(1 << v)])
    assert transform([1, 1, 1, 1], 3) != [1, 1, 1, 1]
    assert transform([0, 1, 1, 0], 3) != [0, 1, 1, 0]
    pairs = sum(cycles(m) for m in range(1, 4))
    print(count, "truth tables, 112 additional basis vectors,", pairs, "matrix pairs")


if __name__ == "__main__":
    main()
