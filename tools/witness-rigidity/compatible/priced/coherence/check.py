"""Independent finite controls for simultaneous width and rank-one cuts."""

from itertools import permutations, product
from random import Random


def words(q, n):
    return list(product(range(q), repeat=n))


# In a monomial (u, t), u is the X-degree. The sorted tuple t retains
# multiplicities and lists the position and letter of each variable.
one = (0, ())


def times(a, b):
    return a[0] + b[0], tuple(sorted(a[1] + b[1]))


def marked(pairs):
    return 1, tuple(sorted(pairs))


def layers(q, order):
    """Sparse matrices with nonnegative integral polynomial entries."""
    h = len(order) // 4
    states = words(q, h)
    d = len(states)

    def edge(i, j, t=one):
        assert t[0] > 0 or not t[1]
        return i, j, t

    def mask(start):
        for r in range(h):
            yield [
                [edge(i, i) for i, x in enumerate(states) if x[r] == a]
                for a in range(q)
            ]

    def bridge(start):
        return [
            edge(i, j, marked(zip(order[start : start + 2 * h], x + y)))
            for i, x in enumerate(states)
            for j, y in enumerate(states)
        ]

    # Fixed interlayer matrices are multiplied into adjacent layers.
    def compose(m, n):
        return [edge(i, k, times(t, v)) for i, j, t in m for l, k, v in n if j == l]

    def segment(start):
        p = list(mask(start)) + list(mask(start + h))
        p[0] = [compose([edge(0, i) for i in range(d)], m) for m in p[0]]
        p[h] = [compose(bridge(start), m) for m in p[h]]
        p[-1] = [compose(m, [edge(i, 0) for i in range(d)]) for m in p[-1]]
        return p

    return segment(0) + segment(2 * h)


def compute(program, word):
    paths = [(0, one)]
    for m, a in zip(program, word, strict=True):
        paths = [(k, times(t, v)) for i, t in paths for j, k, v in m[a] if i == j]
    return [t for i, t in paths if i == 0]


def verify(q, order):
    n = len(order)
    p = layers(q, order)
    assert len(p) == n
    table = words(q, n)
    targets = set()
    for x in table:
        pairs = tuple(zip(order, x))
        target = (2, tuple(sorted(pairs)))
        assert compute(p, x) == [target]
        targets.add(target)
    assert len(targets) == q**n
    for side in words(2, n):
        # Each factor is indexed only by the letters assigned to it.
        left, right = {}, {}
        for x in table:
            pairs = tuple(zip(order, x))
            a, b = (tuple(p for p, r in zip(pairs, side) if r == s) for s in (0, 1))
            left[a] = marked(a)
            right[b] = marked(b)
            assert times(left[a], right[b]) == (2, tuple(sorted(pairs)))
        assert len(left) * len(right) == q**n
    return len(table), len(table) * 2**n


def relation(scalars):
    # These are the constant coefficients of one block. Search the
    # small controls directly for a nonzero relation over the rationals.
    for a in product((0, 1, -1), repeat=len(scalars)):
        if any(a) and all(
            sum(x * y for x, y in zip(a, col)) == 0 for col in zip(*scalars)
        ):
            return a
    raise AssertionError("missing small relation")


def contraction(bits):
    # Three width-one binary blocks, lengths 1, 2 and 1. Enumerate
    # all zero/one scalar readings. Evaluate the Y's on the graph of
    # a word selected by the three independently computed relations.
    blocks = [bits[:2], bits[2:6], bits[6:]]
    weights = [relation([[x] for x in group]) for group in blocks]
    picked = [next(i for i, x in enumerate(a) if x) for a in weights]
    observed = 0
    candidate = 0
    for ix in product(range(2), range(4), range(2)):
        a, b, c = (v[i] for v, i in zip(weights, ix))
        observed += a * b * c * int(list(ix) == picked)
        # Give each entry arbitrary first and second coefficients.
        poly = [1, 0, 0]
        for j, i in enumerate(ix):
            factor = [blocks[j][i], 2 + i - j, i * j - 3]
            poly = [
                sum(poly[k] * factor[d - k] for k in range(d + 1)) for d in range(3)
            ]
        candidate += a * b * c * poly[2]
    assert candidate == 0 and abs(observed) == 1


def main():
    cases = [(2, p) for p in permutations(range(4))]
    rng = Random(27)
    for q, n in [(1, 4), (2, 8), (3, 4)]:
        cases.append((q, list(range(n))))
        if q > 1:
            cases.append((q, rng.sample(range(n), n)))
    total, entries = map(sum, zip(*(verify(q, order) for q, order in cases)))
    print(len(cases), "orders,", total, "words,", entries, "bipartition entries")
    for bits in words(2, 8):
        contraction(bits)
    print("256 scalar patterns separated")
    # Colliding position labels destroy independent detection.
    assert marked([(0, 0), (0, 1)]) == marked([(0, 1), (0, 0)])


if __name__ == "__main__":
    main()
