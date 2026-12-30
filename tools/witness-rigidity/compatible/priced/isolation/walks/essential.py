"""Essential-site checks for shared addresses without parity."""

from itertools import product

from marker import value


def main():
    p = 5
    vectors = list(product(range(p), repeat=3))

    def table(word, shift=(0, 0, 0)):
        key = word.bit_count() & 1
        data = (word & 1) << 1
        return bytes(value(data, (v[1 + key] + shift[1 + key]) % p,
                           (v[0] + shift[0]) % p) for v in vectors)

    for word in range(4):
        for bit in (1, 2):
            assert table(word) != table(word ^ bit)
        for t in range(p):
            assert table(word) != table(word, (1, t, t**2 % p))
    # Altering only the unselected high coordinate can be invisible.
    assert table(0) == table(0, (0, 0, 1))
    # Any three distinct column types, with four slots per type, span
    # every table. The other types can supply the site being toggled.
    for a, b, c in product(range(p), repeat=3):
        if len({a, b, c}) != 3:
            continue
        sums = {tuple((x * a**i + y * b**i + z * c**i) % p for i in range(3))
                for x, y, z in vectors}
        assert sums == set(vectors)
    print("28 essential-bit checks, one invisible shift, 60 completion checks")


if __name__ == "__main__":
    main()
