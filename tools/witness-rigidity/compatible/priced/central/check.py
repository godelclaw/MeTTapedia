"""Direct coefficient checks for a central letter and two ordinary letters."""

from collections import defaultdict
from functools import cache
from itertools import product
from math import comb
from random import Random


@cache
def words(alphabet, d):
    return ["".join(w) for w in product(alphabet, repeat=d)]


def ordinary(d):
    return [w for k in range(d + 1) for w in words("ac", k)]


def rank(rows, p):
    # Dense elimination over a prime field. Keep each pivot normalized.
    pivots = {}
    for row in rows:
        work = [x % p for x in row]
        for j in range(len(work)):
            if not work[j]:
                continue
            if j not in pivots:
                inv = pow(work[j], -1, p)
                pivots[j] = [inv * x % p for x in work]
                break
            work = [(x - work[j] * y) % p for x, y in zip(work, pivots[j])]
    return len(pivots)


def raw_profile(d, f, p):
    return [
        rank(
            ([f.get(x + y, 0) for y in words("abc", d - i)] for x in words("abc", i)), p
        )
        for i in range(d + 1)
    ]


def trace_profile(d, f, p):
    return [
        rank(([f.get(x + y, 0) for y in ordinary(d - i)] for x in ordinary(i)), p)
        for i in range(d + 1)
    ]


def collect(f, p):
    g = defaultdict(int)
    for w, t in f.items():
        g[w.replace("b", "")] += t
    return {w: x % p for w, x in g.items() if x % p}


def validate(d, f, p):
    # f is a raw table. Its free-word rank sum is an attainable
    # program size. The canonical representative need not be optimal.
    g = collect(f, p)
    canonical = {w + "b" * (d - len(w)): v for w, v in g.items()}
    assert collect(canonical, p) == g
    h = trace_profile(d, g, p)
    raw = raw_profile(d, f, p)
    lift = raw_profile(d, canonical, p)
    assert max(h) <= sum(raw)
    assert all(x <= y + int(0 < i < d) for i, (x, y) in enumerate(zip(lift, h)))
    return sum(raw), sum(h), sum(lift)


def exhaustive(d, p):
    minima = {}
    for bits in product(range(p), repeat=len(words("abc", d))):
        f = dict(zip(words("abc", d), bits))
        g = tuple(sorted(collect(f, p).items()))
        size, _, _ = validate(d, f, p)
        minima[g] = min(minima.get(g, size), size)
    tight = 0
    for g, s in minima.items():
        if not g:
            continue
        r = sum(trace_profile(d, dict(g), p))
        assert r <= (d + 1) * s and s <= r + d - 1
        tight += s == r + d - 1
    geometric = tuple(("a" * i, 1) for i in range(d + 1))
    uniform = tuple(sorted((w, 1) for w in ordinary(d)))
    assert minima[geometric] == minima[uniform]
    assert trace_profile(d, dict(uniform), p) == [1] * (d + 1)
    if p == 3 and d == 2:
        product_square = {w: (-1) ** w.count("b") for w in words("abc", 2)}
        assert collect(product_square, p) == dict(uniform)
        assert raw_profile(d, product_square, p) == [1, 1, 1]
    print(
        "degree",
        d,
        "mod",
        p,
        len(minima),
        "traces,",
        tight,
        "nonzero traces attain upper bound, uniform and geometric size",
        minima[geometric],
    )
    return minima[geometric]


def program(rng, widths, p):
    # Multiply arbitrary short layered matrices in the free algebra.
    f = {"": [1]}
    for a, b in zip(widths, widths[1:]):
        edges = {
            x: [[rng.randrange(p) for j in range(b)] for i in range(a)] for x in "abc"
        }
        f = {
            w + x: [sum(c * row[j] for c, row in zip(v, m)) % p for j in range(b)]
            for w, v in f.items()
            for x, m in edges.items()
        }
    return {w: v[0] for w, v in f.items() if v[0]}


def main():
    assert exhaustive(2, 2) == 4
    assert exhaustive(2, 3) == 3
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        # Shift the projected 1 + ... + X^(q-1) by 1. Check the
        # Eisenstein conditions on the coefficients independently.
        shift = [sum(comb(i, j) for i in range(j, q)) for j in range(q)]
        assert shift[-1] == 1 and shift[0] % (q * q) != 0
        assert all(t % q == 0 for t in shift[:-1])
    print("11 shifted polynomials")
    rng = Random(9)
    samples = 0
    for p, d in product([2, 3, 5, 7], range(1, 7)):
        for _ in range(10):
            widths = [1] + [rng.randint(1, 4) for _ in range(d - 1)] + [1]
            f = program(rng, widths, p)
            s, r, c = validate(d, f, p)
            assert s <= sum(widths) and r <= (d + 1) * sum(widths) and c <= r + d - 1
            samples += 1
    print(samples, "products")
    cases = 0
    for d in range(1, 9):
        for m in range(d + 1):
            u = ("ac" * m)[:m]
            h = trace_profile(d, {u: 1}, 2)
            assert h == [min(i, m) + 1 - max(0, m - d + i) for i in range(d + 1)]
            assert sum(h) == (m + 1) * (d - m + 1)
            cases += 1
    print(cases, "monomials")


if __name__ == "__main__":
    main()
