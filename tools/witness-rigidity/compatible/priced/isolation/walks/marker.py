"""Direct translation and reachability tests for the address table."""

from itertools import product


def value(x, high, low, marker=True):
    if high == 0:
        return (x >> low) & 1
    if high == 1:
        return marker and low == 0
    return high == 2


def tables(p, marker):
    inputs = list(product(range(p), repeat=2))
    return {bytes(value(x, (i + a) % p, (j + b) % p, marker) for i, j in inputs)
            for x, a, b in product(range(1 << p), range(p), range(p))}


def main():
    for p in (4, 5, 6, 7):
        total = (1 << p) * p * p
        assert len(tables(p, True)) == total
        assert len(tables(p, False)) < total
    masks = 0
    for b in range(1, 10):
        k = b.bit_length()
        weights = list(range(1, b + 1)) + [1 << i for i in range(k)]
        for unread in range(1 << len(weights)):
            keys = {0}
            for i, t in enumerate(weights):
                if unread >> i & 1:
                    keys |= {s ^ t for s in keys}
            assert unread.bit_count() + 2 <= 2 * len(keys)
            masks += 1
    # A single zero weight destroys the strengthened baseline inequality.
    assert 1 + 2 > 2 * len({0, 0 ^ 0})
    print(masks, "masks, all translations for moduli 4 through 7")


if __name__ == "__main__":
    main()
