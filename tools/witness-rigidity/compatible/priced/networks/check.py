"""Direct checks of rank sums and sparse switching patterns. Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod


def rank(rows, p):
    pivots = {}
    for raw in rows:
        row = {
            j: (x % p if p else Fraction(x))
            for j, x in raw.items()
            if (x % p if p else x)
        }
        while row:
            i = min(row)
            a = row[i]
            if i not in pivots:
                inv = pow(a, -1, p) if p else 1 / a
                pivots[i] = {j: x * inv % p if p else x * inv for j, x in row.items()}
                break
            for j, x in pivots[i].items():
                v = row.get(j, 0) - a * x
                if p:
                    v %= p
                if v:
                    row[j] = v
                else:
                    row.pop(j, None)
    return len(pivots)


def routes(sizes):
    return [
        tuple((i, u, v) for i, (u, v) in enumerate(zip(path, path[1:])))
        for path in product(*(range(n) for n in sizes))
    ]


def split_words(valid, d):
    # Label every edge by a fresh X variable plus a fresh Y variable.
    for path in valid:
        for mask in range(1 << d):
            yield (
                mask,
                tuple(e for e in path if mask >> e[0] & 1),
                tuple(e for e in path if not (mask >> e[0] & 1)),
                tuple(e[2] for e in path[:-1] if (mask >> e[0]) & 3 in (1, 2)),
            )


def graph(sizes, valid):
    d = len(sizes) - 1
    rows = defaultdict(Counter)
    samples = {}
    for mask, x, y, boundary in split_words(valid, d):
        rows[x][y] += 1
        samples.setdefault((mask, boundary), (set(x), set(y)))
    n = len(samples)
    for p in (0, 2, 3):
        assert rank(rows.values(), p) == n

    # Evaluate independently by path multiplication at 0/1 points.
    order = sorted(samples)
    for i, tag in enumerate(order):
        x = samples[tag][0]
        for j in range(i, len(order)):
            y = samples[order[j]][1]
            val = sum(prod(int(e in x) + int(e in y) for e in path) for path in valid)
            assert val == int(i == j)
    return n


def cuts():
    for d, w in product(range(1, 5), range(1, 4)):
        sizes = (1,) + (w,) * (d - 1) + (1,)
        n = graph(sizes, routes(sizes))
        assert n == 2 * (w + 1) ** (d - 1)
        print("layers", d, "width", w, "evaluation minor", n)
    for sizes in [(1, 2, 3, 2, 1), (1, 3, 1, 2, 1)]:
        assert graph(sizes, routes(sizes)) == 2 * prod(w + 1 for w in sizes[1:-1])
    sizes = (1, 2, 2, 1)
    paths = routes(sizes)
    edges = sorted({e for path in paths for e in path})
    histogram = Counter()
    for mask in range(1 << len(edges)):
        allowed = {e for j, e in enumerate(edges) if mask >> j & 1}
        valid = [path for path in paths if set(path) <= allowed]
        histogram[graph(sizes, valid)] += 1
    assert histogram == {0: 161, 8: 68, 12: 20, 14: 2, 16: 4, 18: 1}
    print(
        "All",
        sum(histogram.values()),
        "subgraphs of widths",
        sizes,
        sorted(histogram.items()),
    )


def check_tensor(weights, q, k, fields):
    # The input point picks either no symbol or exactly one per coordinate.
    partial = list(product(range(-1, q), repeat=k))
    matrix = []
    for x in partial:
        row = {}
        for y in partial:
            if all(a >= 0 or b >= 0 for a, b in zip(x, y)):
                row[y] = sum(
                    c * prod(int(e == a) + int(e == b) for e, a, b in zip(word, x, y))
                    for word, c in weights.items()
                    if c
                )
        matrix.append(row)
    result = []
    for p in fields:
        full = rank(matrix, p)
        total = 0
        for mask in range(1 << k):
            split = defaultdict(dict)
            for word, c in weights.items():
                x = tuple(e for j, e in enumerate(word) if mask >> j & 1)
                y = tuple(e for j, e in enumerate(word) if not (mask >> j & 1))
                split[x][y] = c
            total += rank(split.values(), p)
        assert full == total
        result.append(full)
    return tuple(result)


def tensors():
    words = list(product(range(2), repeat=3))
    hist = Counter()
    for weights in product((0, 1), repeat=len(words)):
        hist[check_tensor(dict(zip(words, weights)), 2, 3, (0, 2, 3))] += 1
    assert hist == {(0, 0, 0): 1, (8, 8, 8): 27, (12, 12, 12): 54, (14, 14, 14): 174}
    print("Boolean tensors, joint rank histogram over Q, F2, F3", sorted(hist.items()))
    # An inequality is not a trace equality, and the rank sum now depends on the field.
    neq = {(i, j): int(i != j) for i, j in product(range(3), repeat=2)}
    assert check_tensor(neq, 3, 2, (0, 2, 3)) == (8, 6, 8)
    signed = dict(zip(words, [-2, -1, 3, 0, 1, 1, 2, -1]))
    print("Signed tensor over Q, F2, F3, F5", check_tensor(signed, 2, 3, (0, 2, 3, 5)))


def triangle():
    # Three links on a cycle. Every local symbol is an incident pair of bits.
    # Bit j of a state specifies link j, from site j to the next site.
    sites = range(3)
    all_states = list(product(range(2), repeat=3))
    cap = 0
    for laws in product(range(16), repeat=3):
        histories = [
            x
            for x in all_states
            if all(laws[i] >> (2 * x[i - 1] + x[i]) & 1 for i in sites)
        ]
        local = True
        total = capacity = 0
        for s in range(8):
            links = [i for i in sites if (s >> i ^ s >> ((i + 1) % 3)) & 1]
            realized = {tuple(x[i] for i in links) for x in histories}
            total += len(realized)
            capacity += 2 ** len(links)
            if s.bit_count() == 1 and len(realized) < 2 ** len(links):
                local = False
        assert local == (len(histories) == 8) == (total == capacity)
        cap += local
    print("Triangle constraints checked", 16**3, "attaining all capacities", cap)


if __name__ == "__main__":
    cuts()
    tensors()
    triangle()
