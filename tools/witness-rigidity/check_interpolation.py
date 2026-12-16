"""Audit local coefficient queries against independent full truth tables."""
from collections import Counter
from random import Random

from check_counting import models
from check_fields import order_two, order_three
from check_small import candidates
from interpolate import interpolate
from witness import Code


def coefficients(values, p):
    """Boolean Möbius inversion on every variable."""
    v = list(values)
    b = 1
    while b < len(v):
        for i in range(len(v)):
            if i & b:
                v[i] = (v[i] - v[i ^ b]) % p
        b *= 2
    return v


def support(code):
    return {sum(b << i for i, b in enumerate(x)) for x in models(code)}


def verify(v, p, counts, boolean=False, all_seeds=False):
    n = len(v).bit_length()-1
    coeff = coefficients(v, p)
    d = max(i.bit_count() for i, a in enumerate(coeff) if a)
    m = n-d
    truth = {x for x, val in enumerate(v) if val}
    if not (1 << m) <= len(truth) < 3*(1 << m)/2:
        raise AssertionError((p, v))
    seeds = [None]
    if boolean:
        seeds.extend(sorted(truth) if all_seeds else [min(truth)])

    for top, c in enumerate(coeff):
        if not c or top.bit_count() != d:
            continue
        for seed in seeds:
            seen = set()

            def read(mask):
                if mask in seen or mask.bit_count() not in (d, d-1):
                    raise AssertionError(("redundant query", n, d, top, mask))
                if (mask ^ top).bit_count() > (4 if mask.bit_count() == d else 1):
                    raise AssertionError(("locality", n, d, top, mask))
                seen.add(mask)
                return coeff[mask]

            chart = interpolate(n, p, top, read, seed)
            upper = 1 + d*m + max(d-1, 0)
            n_top = sum(mask.bit_count() == d for mask in seen)
            if n_top > upper or len(seen)-n_top != (d if seed is None else 0):
                raise AssertionError(("budget", n, d, top, seen))
            if any(chart.value(x) != y for x, y in enumerate(v)):
                raise AssertionError(("readout", p, v, chart, seed))
            if boolean and support(chart.ternary_code()) != truth:
                raise AssertionError(("compile", v, chart, seed))
            counts["seeded" if seed is not None else "ordinary"] += 1
            counts["queries"] += len(seen)
    counts["tables"] += 1


def signed():
    counts = Counter()
    for n, m, w, primes in [(4, 2, 5, [2, 3, 5, 7, 11]), (5, 2, 5, [2, 3, 5, 7]),
                            (5, 3, 10, [2, 3, 5]), (5, 3, 11, [2, 3, 5])]:
        for p in primes:
            tables = order_two(n, w, p) if m == 2 else order_three(p, w)
            for table in tables:
                v = [table.get(x, 0)*(-1)**x.bit_count() % p for x in range(1 << n)]
                verify(v, p, counts)
    print("Signed", dict(counts), flush=True)


def indicators():
    counts = Counter()
    for n in range(4, 7):
        for d in range(2, n-1):
            m = n-d
            for w in range((1 << m)+1, 3 << (m-1)):
                for a in candidates(n, d, w):
                    v = [int(x in a) for x in range(1 << n)]
                    verify(v, 3, counts, True, n <= 5)
    print("Indicators", dict(counts), flush=True)


def minima():
    counts = Counter()
    rng = Random(37841)
    for n in range(8):
        for m in range(n+1):
            for _ in range(5):
                columns = list(range(m)) + [None]*(n-m)
                choices = [None] + list(range(m))
                for i in range(m, n-1, 2):
                    columns[i] = columns[i+1] = rng.choice(choices)
                rng.shuffle(columns)
                code = Code(tuple((j, rng.randrange(2)) for j in columns), (0,)*m)
                points = support(code)
                verify([int(x in points) for x in range(1 << n)], 3, counts, True)
                # Binary affine graphs can also mix several pivot bits.
                rows = [rng.randrange(1 << m) for _ in range(n-m)]
                translate = rng.randrange(1 << n)
                points = {(x | sum(((x & r).bit_count() % 2) << j
                                  for j, r in enumerate(rows, m))) ^ translate
                          for x in range(1 << m)}
                verify([int(x in points) for x in range(1 << n)], 2, counts)
    print("Minimum", dict(counts), flush=True)


def control():
    cases = []
    for labels in [(0, 1, 2, 2, 2, 3), (0, 1, 2, 2, 3, 2)]:
        code = Code(tuple((j, 0) for j in labels), (1, 1, 1, 1))
        points = support(code)
        c = coefficients([int(x in points) for x in range(64)], 3)
        cases.append((points, c))
    (a, f), (b, g) = cases
    top = 60
    if not (a != b and len(a) == len(b) == 5 and 0 in a & b and f[top] == g[top] != 0
            and all(f[i] == g[i] for i in range(64) if (i ^ top).bit_count() <= 2)):
        raise AssertionError(cases)
    print("Indistinguishable within radius two", sorted(a), sorted(b), flush=True)


if __name__ == "__main__":
    control()
    minima()
    indicators()
    signed()
