"""An integer Walsh check on the complete 14-bit family example."""

from collections import Counter
from itertools import permutations
from math import isqrt


def spectrum(values):
    # A projection on S can see exactly the characters supported within S.
    m = len(values)
    step = 1
    while step < m:
        for i in range(0, m, 2 * step):
            for j in range(i, i + step):
                x, y = values[j], values[j + step]
                values[j], values[j + step] = x + y, x - y
        step *= 2
    return {i: v for i, v in enumerate(values) if v}


def label(x):
    return sum(((x & m).bit_count() & 1) << i
               for i, m in enumerate((0b1010101, 0b1100110, 0b1111000)))


def change(a):
    # Independently tabulated. The low bit selects between two permutations.
    return (0, 1, 2, 5, 4, 7, 6, 3)[a]


def pairs(x):
    u, v = label(x & 127), label(x >> 7)
    a, b = u == v, change(u) == v
    bit = (x.bit_count() & 1) == 0
    return (bit ^ a, 7 if a else 1), (bit ^ b, 7 if b else 1)


def threshold(records, channel):
    event = set(channel(row) for values in records for row in values)
    layers = Counter()
    best = None
    for target in event:
        def diff(value):
            return int(channel(value) == target)
        coefs = spectrum([diff(a) - diff(b) for a, b in records])
        layers.update(i.bit_count() for i in coefs)
        if coefs:
            mask = min(coefs, key=int.bit_count)
            if best is None or mask.bit_count() < best.bit_count():
                best = mask
    assert best is not None
    # Count projected records directly on this first distinguishing subset.
    def project(i, mask):
        return Counter((x & mask, channel(row[i])) for x, row in enumerate(records))
    assert project(0, best) != project(1, best)
    for i in range(14):
        if best >> i & 1:
            sub = best ^ (1 << i)
            assert project(0, sub) == project(1, sub)
    print(f"nonzero coefficients by order={dict(sorted(layers.items()))} "
          f"example positions={[i for i in range(14) if best >> i & 1]}")
    return sorted(layers)


def prices():
    # Exhaust all 8! relabelings of the colors. The designated position
    # swaps colors 2j and 2j+1. Count the largest partner frequency.
    freq = Counter()
    for change_of_color in permutations(range(8)):
        hist = Counter(change_of_color[x] ^ change_of_color[x ^ 1] for x in range(8))
        freq[512 * max(hist.values())] += 1
    assert min(freq) == 1024 and max(freq) == 4096
    prediction = isqrt(min(freq) * max(freq))
    assert prediction == 2048
    assert all(v <= 2 * prediction and prediction <= 2 * v for v in freq)
    print(f"fixed rewards over all permutations={dict(sorted(freq.items()))}")


if __name__ == "__main__":
    data = [pairs(x) for x in range(1 << 14)]
    assert threshold(data, lambda z: z[0]) == [6]
    assert threshold(data, lambda z: z[1]) == [8]
    assert threshold(data, lambda z: z) == [6, 8]
    prices()
