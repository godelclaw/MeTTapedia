"""Cross-check the register scan against a full table computation."""

from itertools import product

from marker import value


def reference(x, z, y, second, p, q):
    data = sum(bit << (i + 1) for i, bit in enumerate(second))
    key = z
    for i, bit in enumerate(x):
        if bit:
            key ^= i + 1
    table = [sum(t**j for t in range(p) if y >> t & 1) % p for j in range(q + 1)]
    return value(data, table[key + 1], table[0])


def scan(x, z, y, second, p, q):
    key = 0
    for i, bit in enumerate(x, start=1):
        if bit:
            key ^= i
    for i in range(q.bit_length() - 1):
        if z >> i & 1:
            key ^= 1 << i
    high = low = 0
    for t in range(p):
        if y >> t & 1:
            high = (high + pow(t, key + 1, p)) % p
            low = (low + 1) % p
    if high == 0:
        if 1 <= low <= len(x):
            return second[low - 1], [low - 1]
        return 0, []
    return (low == 0 if high == 1 else high == 2), []


def main():
    checks = 0
    for b, p in ((1, 5), (2, 5), (3, 7)):
        q = 1 << b.bit_length()
        words = list(product((0, 1), repeat=b))
        reached = set()
        for x, z, y, second in product(words, range(q), range(1 << p), words):
            out, extra = scan(x, z, y, second, p, q)
            assert out == reference(x, z, y, second, p, q)
            assert len(extra) <= 1
            if second == x:
                reached.update(extra)
            checks += 1
        assert reached == set(range(b))
    print(checks, "physical inputs, every possible final position reached")


if __name__ == "__main__":
    main()
