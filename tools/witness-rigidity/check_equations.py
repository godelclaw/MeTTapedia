"""An interpolation certificate for the twelve points and the twenty triples.

Fix the first sign to +1. The twelve full words are read in this section.
For any quadratic on the five input bits, its values on the other twenty
inputs are linear combinations of eleven of the first values plus an
additive function of three-subsets of a six-element set.
"""
from collections import Counter
from itertools import combinations, product

from check_golay import C, FORM, encode
from spin_certificate import books, code
from spins import evaluate, pairs, residue


def basis():
    yield ()
    yield from combinations(range(5), 1)
    yield from combinations(range(5), 2)


def evaluations(x):
    return [int(all(x >> i & 1 for i in term)) for term in basis()]


def inputs():
    good, missing = [], {}
    for x in range(32):
        s = (1,) + tuple(-1 if x >> i & 1 else 1 for i in range(5))
        t = encode(s)[6:]
        if 0 not in t:
            good.append(x)
        else:
            missing[tuple(i for i, z in enumerate(t) if z == 0)] = x
    triples = list(combinations(range(6), 3))
    if sorted(missing) != triples or len(good) != 12:
        raise AssertionError("incorrect partition")
    return good, triples, [missing[t] for t in triples]


def eliminate(a, b):
    """Solve A X = B with free variables set to zero over F3."""
    matrix = [x+y for x, y in zip(a, b, strict=True)]
    width = len(a[0])
    pivots = []
    for col in range(width):
        j = len(pivots)
        k = next((i for i in range(j, len(matrix)) if matrix[i][col]), None)
        if k is None:
            continue
        pivots.append(col)
        matrix[j], matrix[k] = matrix[k], matrix[j]
        matrix[j] = [residue(z*matrix[j][col]) for z in matrix[j]]
        for i in range(len(matrix)):
            if i != j:
                matrix[i] = [residue(x-y*matrix[i][col])
                             for x, y in zip(matrix[i], matrix[j], strict=True)]
    if any(any(row) for row in matrix[len(pivots):]):
        raise AssertionError("inconsistent system")
    solution = [[0]*len(b[0]) for _ in range(width)]
    for i, col in enumerate(pivots):
        solution[col] = matrix[i][width:]
    return solution


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def interpolation():
    good, triples, bad = inputs()
    samples = [evaluations(x) for x in good]
    if any(sum(row) % 3 for row in transpose(samples)):
        raise AssertionError("sample moments")
    eye = [[int(i == j) for j in range(11)] for i in range(11)]
    lift = eliminate(samples[:11], eye)
    y = [evaluations(b) for b in bad]
    recon = [[residue(sum(a*b for a, b in zip(row, col, strict=True)))
              for col in transpose(lift)] for row in y]
    residual = [[residue(z-sum(a*b for a, b in zip(row, col, strict=True)))
                 for z, col in zip(feature, transpose(samples[:11]), strict=True)]
                for row, feature in zip(recon, y, strict=True)]
    incidence = [[int(i in t) for i in range(5)] for t in triples]
    weights = transpose(eliminate(incidence, residual))
    affine = transpose(eliminate(transpose([row[:6] for row in samples[:11]]),
                                 transpose([row[:6] for row in y])))
    return good, bad, triples, recon, weights, affine


def pack(values, stride):
    return sum(a << (stride*i) for i, a in enumerate(values))


def certificate():
    good, bad, triples, recon, weights, affine = interpolation()
    labels = [sum(1 << i for i in t) for t in triples]
    rows = {m: w for m, w in zip(basis(), weights, strict=True)}

    def weight(i, j):
        return rows[tuple(sorted({i, j} - {5}))]

    w = [weight(i, j) for j in range(6) for i in range(6)]
    result = {"good": pack(good, 5), "bad": pack(bad, 5), "labels": pack(labels, 6)}
    for name, matrix in [("recon", recon), ("weights", w), ("affine", affine)]:
        result[name] = pack([z % 3 for row in matrix for z in row], 2)
    return result


def zeros(n, truth):
    """Enumerate all homogeneous quadratics vanishing on truth, up to scale."""
    width = 1+len(pairs(n))
    matrix = [[1]+[(-1)**(((x >> i) ^ (x >> j)) & 1) for i, j in pairs(n)]
              for x in range(1 << (n-1)) if truth >> x & 1]
    pivots = []
    for col in range(width):
        k = len(pivots)
        for i in range(k, len(matrix)):
            if not matrix[i][col]:
                continue
            matrix[i], matrix[k] = matrix[k], matrix[i]
            matrix[k] = [residue(z*matrix[k][col]) for z in matrix[k]]
            for j in range(len(matrix)):
                if j != k:
                    matrix[j] = [residue(x-y*matrix[j][col])
                                 for x, y in zip(matrix[j], matrix[k], strict=True)]
            pivots.append(col)
            break
    free = [j for j in range(width) if j not in pivots]
    for v in product(range(-1, 2), repeat=len(free)):
        if next((a for a in v if a), 0) != 1:
            continue
        x = [0]*width
        for j, y in zip(free, v, strict=True):
            x[j] = y
        for j, row in zip(pivots, matrix[:len(pivots)], strict=True):
            x[j] = residue(-sum(a*b for a, b in zip(row, x, strict=True)))
        p, m = evaluate(n, x)
        if (p | m) & truth:
            raise AssertionError(("bad vanishing equation", n, truth, x))
        yield p | m, tuple(x)


def triple_polynomial(t):
    # Sum 1 - (Cs)_i^2 over the three positions in t.
    return (0,) + tuple(residue(sum(C[k][i]*C[k][j] for k in t)) for i, j in pairs(6))


def equations():
    count = 0
    for n, b in enumerate(books()):
        if not 3 <= n <= 6:
            continue
        for q in b:
            p, m = evaluate(n, q)
            truth = p | m
            missing = ((1 << (1 << n))-1) ^ truth
            candidates = list(zeros(n, truth))
            single = [x for s, x in candidates if s == missing]
            if single:
                sol = min(single, key=lambda x: sum(map(abs, x)))
                terms = (code(n, sol), 0)
                count += 1
            else:
                if n != 6 or q != FORM:
                    raise AssertionError(("unexpected obstruction", n, q))
                if len(candidates) != 121 or max(s.bit_count() for s, x in candidates) != 36:
                    raise AssertionError("incorrect dimension or number of false positives")
                polys = [triple_polynomial(t) for t in [(0, 1, 2), (0, 1, 3)]]
                masks = [p | m for p, m in (evaluate(6, x) for x in polys)]
                if masks[0] | masks[1] != missing:
                    raise AssertionError("two equations failed")
                terms = tuple(code(n, y) for y in polys)
            print(f"{code(n, q):#x} -> {terms[0]:#x}, {terms[1]:#x}")
    if count != 17:
        raise AssertionError(("wrong number of single-equation classes", count))


def histogram():
    _, triples, _ = inputs()
    counts = Counter()
    for colors in product(range(3), repeat=5):
        w = colors + (0,)
        counts[sum(sum(w[i] for i in t) % 3 == 0 for t in triples)] += 1
    if counts != {2: 20, 4: 30, 7: 120, 8: 60, 10: 12, 20: 1}:
        raise AssertionError(counts)
    print("Zeros per normalized coloring", dict(sorted(counts.items())))


if __name__ == "__main__":
    equations()
    histogram()
    for name, value in certificate().items():
        print(name, hex(value))
