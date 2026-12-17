"""Cross-check fair faces, positive odds and ternary count digits."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from fair_faces import Face, interior, smallest


def all_sums(w):
    # Index by the mask of the true set of a Boolean query.
    values = [0]
    for v in w:
        values += [x+v for x in values]
    return values


def tests():
    for mask in range(8):
        for pins in range(8):
            if not pins & mask:
                yield mask.bit_count(), [int(x & ~mask == pins) for x in range(8)]
    for odds in product((1, 2, 3), repeat=3):
        yield 4, [prod(r for j, r in enumerate(odds) if x >> j & 1) for x in range(8)]


def exhaustive():
    """Compare both families of priors on all 256 times 3^8 profiles."""
    probes = [(d, w, all_sums(w)) for d, w in sorted(tests())]
    answers = [tuple(q >> x & 1 for x in range(8)) for q in range(256)]
    hist = Counter()
    for counts in product((1, 2, 3), repeat=8):
        first = [None]*256
        grid = [False]*256
        for d, w, a in probes:
            b = all_sums([u*v for u, v in zip(w, counts, strict=True)])
            m, n = a[-1], b[-1]
            for q in range(256):
                if a[q]*n != b[q]*m:
                    if d == 4:
                        grid[q] = True
                    elif first[q] is None:
                        first[q] = d
        for q, query in enumerate(answers):
            assert (first[q] is not None) == grid[q]
            face = smallest(query, counts)
            assert first[q] == (None if face is None else face.free.bit_count())
            hist[first[q]] += 1
            if face is not None and 3 not in counts:
                x, y = face.frequencies(query, counts)
                assert x != y
                _, a, b = interior(face, query, counts)
                assert (a-b)*(x-y) > 0
    return hist


def example():
    counts = [0]*4
    for x in range(16):
        if x.bit_count() % 3 == 0:
            counts[x & 3] += 1
    assert counts == [1, 1, 1, 2]
    query = [1, 0, 0, 0]
    f = smallest(query, counts)
    assert f == Face(0, 3)
    assert f.frequencies(query, counts) == (Fraction(1, 4), Fraction(1, 5))
    # A quadratic with a jump invisible in the first ternary digit.
    hidden = [sum((int(y == 3)+int(z == 3)) % 3 != 0 for z in range(4)) for y in range(4)]
    assert hidden == [1, 1, 1, 4]
    assert smallest(query, [v % 3 for v in hidden]) is None
    assert smallest(query, hidden) == f
    for m in range(2, 13):
        size = 1 << m
        query = [int(x == 0) for x in range(size)]
        for excess in (size, size-2):
            counts = [1]*(size-1)+[1+excess]
            f = smallest(query, counts)
            assert f == Face(0, size-1)
            assert f.frequencies(query, counts) == (Fraction(1, size),
                                                   Fraction(1, size+excess))
    return size


def digits():
    # The complete coefficient at degree 2jr need not vanish modulo 3^j.
    # Take the nonzero test on a sum of disjoint degree-r monomials.
    hits = 0
    for r in range(1, 4):
        for j in range(1, 4):
            for t in (2*j, 2*j+1):
                blocks = [((1 << r)-1) << (r*i) for i in range(t)]
                coeff = sum((-1)**x.bit_count() for x in range(1 << (r*t))
                            if sum(x & b == b for b in blocks) % 3)
                assert (coeff % (3**j) == 0) == (t > 2*j)
                hits += 1
    return hits


if __name__ == "__main__":
    print("Largest opposite-corner example", example(), flush=True)
    print("Ternary digit boundary checks", digits(), flush=True)
    print("Minimum face dimensions, None means safe", dict(exhaustive()))
