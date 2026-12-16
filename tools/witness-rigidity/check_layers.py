"""Cross-field tests of the signed normal form, Python 3.10+.

One side enumerates all solutions to signed moment tests. The other
side builds oriented layers and output columns. The equality test
uses tables up to scale, not just weight histograms.
"""

from itertools import combinations, product
from math import comb

from check_fields import order_three, order_two


def normalized(table, p):
    points = tuple(sorted(table))
    c = pow(table[points[0]], -1, p)
    return points, tuple(table[x]*c % p for x in points)


def width(points, n):
    """Count varying columns up to equality and inversion."""
    cols = {tuple(((x ^ points[0]) >> i) & 1 for x in points) for i in range(n)}
    cols.discard((0,)*len(points))
    return len(cols)


def assignments(positions):
    masks = [0]
    for i in positions:
        masks += [x | 1 << i for x in masks]
    return masks


def oriented(n, m, w, p):
    if p == 2:
        return
    for s in combinations(range(n), m+1):
        outside = [i for i in range(n) if i not in s]
        for k in range(3, m+2):
            levels = range(3) if p == 3 else sorted({k//2, (k+1)//2})
            for t in combinations(s, k):
                mask = sum(1 << i for i in t)
                for flip, level in product(assignments(t), levels):
                    rows = []
                    for z in assignments(s):
                        score = (((z ^ flip) & mask).bit_count()-level) % p
                        if score:
                            cols = [0] + [(z >> i) & 1 for i in s]
                            if p == 3:
                                cols.append(score-1)
                            cols += [1-u for u in cols]
                            rows.append((z, score*(-1)**z.bit_count() % p, cols))
                    if len(rows) != w:
                        continue
                    for outputs in product(range(len(rows[0][2])), repeat=len(outside)):
                        yield {z | sum(cols[j] << i for i, j in zip(outside, outputs)): v
                               for z, v, cols in rows}


def compare(n, m, w, p):
    brute = order_three(p, w) if m == 3 else order_two(n, w, p)
    reference = {normalized(table, p) for table in brute}
    generated = {normalized(table, p) for table in oriented(n, m, w, p)}
    if reference != generated:
        raise AssertionError((n, m, w, p, next(iter(reference ^ generated))))
    supports = {x for x, _ in reference}
    indicators = {x for x, v in reference
                  if len({a*(-1)**b.bit_count() % p for b, a in zip(x, v)}) == 1}
    if len(supports) != len(reference):
        raise AssertionError("scale ambiguity")
    return supports, indicators


def check_fields(n, m, w, primes):
    results = {p: compare(n, m, w, p) for p in primes}
    a, b = results[3][0], results[5][0]
    if results[2][0] or any(results[p][0] != b for p in primes if p > 3):
        raise AssertionError("field dependence")
    if a & b != {x for x in a if 4*w == 5*(1 << m) and width(x, n) == m+1}:
        raise AssertionError("ternary to large")
    if a & b != (b if 4*w == 5*(1 << m) else set()):
        raise AssertionError("large to ternary")
    if any(width(x, n) != m+2 for x in results[3][1]):
        raise AssertionError("indicator")
    print(n, m, w, len(a), len(b), len(a & b), len(results[3][1]))
    return sum(len(x) for x, _ in results.values())


def reads(k, p, level):
    """Enumerate all affine reads on a layer complement.

    The domain has an all-zero point except when the excluded residue
    is zero. In either case all offsets and slopes are enumerated.
    """
    points = list(range(1 << k))
    scores = [(x.bit_count()-level) % p for x in points]
    active = [x for x in points if scores[x]]
    allowed = {(0,)*len(active)}
    allowed.update(tuple((x >> i) & 1 for x in active) for i in range(k))
    if p == 3:
        allowed.add(tuple(scores[x]-1 for x in active))
    allowed |= {tuple(1-v for v in col) for col in allowed}
    observed = set()
    for b in product(range(p), repeat=k):
        values = [0]
        for j in b:
            values += [(x+j) % p for x in values]
        for a in range(p):
            if all((a+values[x]) % p < 2 for x in active):
                observed.add(tuple((a+values[x]) % p for x in active))
    if observed != allowed:
        raise AssertionError((k, p, level, observed ^ allowed))
    return p**(k+1)


def controls():
    # At exactly 3/4 the affine x+y-1 is a new bit on x+y != 0.
    # This holds over every odd prime, even outside characteristic three.
    points = [(1, 0), (0, 1), (1, 1)]
    col = tuple(x+y-1 for x, y in points)
    simple = {(0,)*3, (1,)*3, *zip(*points)}
    if col in simple or tuple(1-v for v in col) in simple:
        raise AssertionError("endpoint")
    # Same weight 22 on five bits, different supports. Ternary roots
    # occupy levels 1 and 4 and are closed under global inversion.
    a = {x for x in range(32) if x.bit_count() % 3 != 1}
    b = {x for x in range(32) if x.bit_count() != 2}
    if len(a) != len(b) or a != {31-x for x in a} or b == {31-x for x in b}:
        raise AssertionError("five-bit collision")


def main():
    controls()
    print("n m w F3 F5 intersection F3_indicators")
    cases = [(4, 2, 5, [2, 3, 5, 7, 11]), (5, 2, 5, [2, 3, 5, 7]),
             (5, 3, 10, [2, 3, 5]), (5, 3, 11, [2, 3, 5])]
    print("tables", sum(check_fields(*c) for c in cases))
    checked = 0
    for p, limit in [(3, 8), (5, 7), (7, 5), (11, 4)]:
        for k in range(3, limit+1):
            for level in range(min(p, k+1)):
                roots = sum(comb(k, j) for j in range(level, k+1, p))
                if (1 << k) < 4*roots and 2*roots < (1 << k):
                    checked += reads(k, p, level)
    print("affine reads", checked)


if __name__ == "__main__":
    main()
