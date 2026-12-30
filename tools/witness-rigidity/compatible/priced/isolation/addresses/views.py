"""Direct truth tables for translated addresses and shared low bits."""

from collections import Counter
from itertools import product


def value(q, x, address, marker=True):
    high, low = divmod(address, q)
    return ((x >> low) & 1, marker and low == 0, 0, 1)[high]


def translations(q, marker):
    return {tuple(value(q, x, i ^ z, marker) for i in range(4 * q))
            for x, z in product(range(1 << q), range(4 * q))}


def span_with_parity(columns):
    values = {0}
    for v in columns:
        values |= {w ^ (32 | v) for w in values}
    return values


def answer(word, total):
    # The first word has two data bits and one auxiliary bit.
    key = ((word >> 1) ^ (word >> 2)) & 1
    high = (total >> (1 + 2 * key)) & 3
    return ((word.bit_count() & 1) == total >> 5 and
            value(2, word & 3, 2 * high + (total & 1)))


def main():
    for q in (2, 4, 8):
        assert len(translations(q, True)) == 4 * q * 2**q
        assert len(translations(q, False)) < 4 * q * 2**q
    checked = 0
    peak = 0
    for normal in range(1, 32):
        # Observe twelve of the sixteen columns in an arbitrary hyperplane.
        seen = [i for i in range(32) if (i & normal).bit_count() % 2 == 0][:12]
        partial = span_with_parity(seen)
        assert len(partial) == 32
        assert len(span_with_parity(set(range(32)) - set(seen))) == 64
        for mask in range(8):
            # All inputs have equal mass. A partial sum has equal-size fibers.
            counts = Counter()
            for word, prefix in product(range(8), partial):
                table = tuple(answer((word & mask) | (z & ~mask), prefix ^ t)
                              for z in range(8) if not (z & mask)
                              for t in range(64))
                assert any(table) and not all(table)
                counts[table] += 1
            most = max(counts.values())
            peak = max(peak, most)
            assert most * 8 * 2 <= 2 * sum(counts.values())
            checked += 1
    print(checked, "partial observation patterns, peak", peak, "of 256")


if __name__ == "__main__":
    main()
