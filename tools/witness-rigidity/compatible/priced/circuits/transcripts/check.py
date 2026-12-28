"""Cross-check common ranks, the simultaneous decoder and transcript restrictions."""

from collections import Counter
from itertools import product
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).resolve().parents[1] / "layers" / "check.py"))
costs = base["monotone_costs"]()
ALL = 255


def nested(length, head=ALL):
    if length == 0:
        yield (0,)
        return
    for f in costs:
        if f & ~head == 0:
            for tail in nested(length - 1, f):
                yield (f,) + tail


def all_prices(q):
    # Test every common monotone phase by listing its positive cuts.
    # An odd cut equals the next even cut OR (this even cut AND the output).
    best = [[9] * 256 for _ in range(256)]
    families = 0
    for chain in nested((1 << q) - 1):
        families += 1
        bounds = [max(costs[t] for t in chain)] * 256
        for hi, lo in zip((ALL,) + chain, chain):
            for f in range(256):
                bounds[f] = max(bounds[f], costs.get(lo | (hi & f), 9))
        available = [(f, b) for f, b in enumerate(bounds) if b < 9]
        for f, b in available:
            row = best[f]
            for g, c in available:
                row[g] = min(row[g], max(b, c))
    return families, best


def phase(f, g):
    # Least feasible phase from every strict comparison, independently of cuts.
    least = []
    for y in range(8):
        least.append(
            max(
                [0]
                + [
                    least[x] + any((p >> x) & 1 > (p >> y) & 1 for p in (f, g))
                    for x in range(y)
                    if x & ~y == 0
                ]
            )
        )
    return least[-1] + 1


def decode(q, rank, out):
    d = len(out)
    n = 1 << q
    common = [1] + [int(rank >= i) for i in range(1, n)] + [0]
    odd = [[int(2 * rank + b >= 2 * i + 1) for i in range(n)] for b in out]
    binary = nots = 0
    while n > 1:
        n //= 2
        pivot = 1 - common[n]
        nots += 1
        common = [1] + [(common[i] & pivot) | common[i + n] for i in range(1, n)] + [0]
        odd = [[(row[i] & pivot) | row[i + n] for i in range(n)] for row in odd]
        binary += 2 * ((d + 1) * n - 1)
    assert (binary, nots) == (2 * ((d + 1) * ((1 << q) - 1) - q), q)
    assert tuple(row[0] for row in odd) == out


def jump(d, a):
    if d == 0:
        return a + 1
    half = 1 << (d - 1)
    return (a // half + 2) * half


def columns(q):
    total = 0
    for a in range(1 << q):
        # Normalize the first bit to zero. A column and its complement then agree.
        patterns = [0] * q
        for b in range(a, 1 << q):
            for i in range(q):
                patterns[i] = 2 * patterns[i] + (((a ^ b) >> i) & 1)
            distinct = len(set(patterns) - {0})
            assert distinct == sum(jump(d, a) <= b for d in range(q))
            total += 1
    return total


def product_height(m, b):
    # The marker is a sorted bank of b bits. Inputs and outputs are packed words.
    limit = (1 << (m + b)) - 1
    height = {}
    for y in range(b + 1):
        for x in range(1 << m):
            word = x | (((1 << y) - 1) << m)
            out = limit ^ word
            lower = [
                h + (1 if (limit ^ w) & ~out else 0)
                for w, h in height.items()
                if not w & ~word
            ]
            height[word] = max([1] + lower)
            assert height[word] == 1 + y + x.bit_count()
    return max(height.values())


def reserve(q, d):
    b = (1 << q) - (1 << d)
    m = 1 << d
    assert product_height(m - 1, b) <= 1 << q < product_height(m, b)
    # Delete one marker. The joint circuit now fits, yet retaining the data bits
    # at fixed marker zero still requires more than d negations.
    assert product_height(m, b - 1) <= 1 << q
    assert product_height(m, 0) > 1 << d


if __name__ == "__main__":
    phases = [[phase(f, g) for g in range(256)] for f in range(256)]
    for q in range(3):
        size, best = all_prices(q)
        for f, g in product(range(256), repeat=2):
            assert (best[f][g] < 9) == (phases[f][g] <= 1 << q)
        single = base["minmax"](costs, q)
        assert [best[f][f] for f in range(256)] == [
            single.get(f, 9) for f in range(256)
        ]
        if q == 1:
            a, b = (ALL ^ v for v in base["inputs"][:2])
            assert best[a][a] == best[b][b] == 0 and best[a][b] == 9
        print(
            "NOT budget",
            q,
            "chains",
            size,
            "pair prices (9 means impossible)",
            dict(sorted(Counter(x for row in best for x in row).items())),
        )
    for q in range(9):
        for d in range(5):
            for v in product((0, 1), repeat=d):
                for i in range(1 << q):
                    decode(q, i, v)
    print("intervals", sum(columns(q) for q in range(10)))
    for q in range(1, 6):
        for d in range(min(q, 3)):
            reserve(q, d)
