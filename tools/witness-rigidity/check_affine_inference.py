"""Direct comparisons for both forms of the quadratic inference theorem."""
from collections import Counter
from itertools import product
from math import prod
from random import Random

from affine_inference import compile_support, Direct
from check_bias import reconstruct
from check_filtration import signed_four
from quadratic import Quadratic
from check_syndrome import total
from syndrome import dot


def all_forms(n, models):
    for d in product(range(3), repeat=n):
        values = {dot(d, x) for x in models}
        for b in range(3):
            if (2-b) % 3 not in values:
                yield b, d


def verify(q, models, rng, stats):
    n = q.n
    forms = tuple(all_forms(n, models))
    p = compile_support(q, forms)
    simple = tuple((b, d) for b, d in forms if sum(a != 0 for a in d) <= 1)
    literal = compile_support(q, simple)
    assert isinstance(literal, Direct)
    w = [(rng.randint(1, 3), rng.randint(1, 3)) for _ in range(n+len(forms))]
    if n and rng.random() < .5:
        w[rng.randrange(n)] = (1, 0)
    brute = 0
    sw = w[:n] + [pair for pair, row in zip(w[n:], forms) if row in simple]
    plain = 0
    for x in models:
        actual = x+tuple((b+dot(d, x)) % 3 for b, d in forms)
        brute += prod(a[b] for a, b in zip(w, actual))
        small = x+tuple((b+dot(d, x)) % 3 for b, d in simple)
        plain += prod(a[b] for a, b in zip(sw, small))
    assert p.partition(w) == brute
    assert literal.partition(sw) == plain
    stats["literal runs"] += 1
    stats["forms"] += len(forms)
    if isinstance(p, Direct):
        stats["direct"] += 1
        return
    stats["two sites"] += 1
    stats["peak controls"] = max(stats["peak controls"], len(p.controls))
    stats["peak branches"] = max(stats["peak branches"], len(p.branches))
    assert len(p.controls) <= 6
    edges = {(a.bits, a.target): a.wires for a in p.branches}
    for x in product(range(2), repeat=n):
        key = tuple(x[i] for i in p.controls), total(3, [p.columns[i] for i in p.free],
                                                     [x[i] for i in p.free])
        assert (key in edges) == (x in models)
        if key in edges:
            out = tuple(b if i is None else b ^ x[i] for i, b in edges[key])
            assert out == tuple((b+dot(d, x)) % 3 for b, d in forms)


def large(n):
    # q = (sum of first three bits - 1) * (sum of remaining bits - 2).
    # Attach the two affine residue bits. Compare to independent
    # three-state scans on the two disjoint groups.
    q = Quadratic(2, (1,)*3+(2,)*(n-3),
                  tuple(tuple(int(i < 3 <= j) for j in range(i+1, n)) for i in range(n)))
    p = compile_support(q, ((1, (1,)*3+(0,)*(n-3)), (0, (0,)*3+(1,)*(n-3))))
    assert not isinstance(p, Direct)

    def dist(size):
        w = [1, 0, 0]
        for _ in range(size):
            w = [a+2*w[i-1] for i, a in enumerate(w)]
        return w

    a, b = dist(3), dist(n-3)
    expected = (7*a[0]+3*a[2])*(11*b[0]+13*b[1])
    assert p.partition([(1, 2)]*n+[(3, 7), (11, 13)]) == expected
    count = p.partition([(1, 1)]*(n+2))
    assert 16*count < 7*(1 << n)
    print("Large product", n, "inputs", len(p.controls), "controls",
          len(p.branches), "branches", expected.bit_length(), "bits of weighted count")


def main():
    stats = Counter()
    rng = Random(8295)
    for signed in signed_four():
        if len(signed) > 7:
            continue
        table = [signed.get(x, 0)*(-1)**x.bit_count() % 3 for x in range(16)]
        models = {tuple(x >> i & 1 for i in range(4)) for x in signed}
        verify(reconstruct(table), models, rng, stats)
    assert stats["literal runs"] and stats["two sites"]
    print("Four-bit sparse tables", dict(stats))
    stats = Counter()
    for n in range(6):
        for _ in range(35):
            q = Quadratic(rng.randrange(3), tuple(rng.randrange(3) for _ in range(n)),
                          tuple(tuple(rng.randrange(3) for _ in range(i))
                                for i in reversed(range(n))))
            models = {x for x in product(range(2), repeat=n) if q.evaluate(x)}
            verify(q, models, rng, stats)
    print("Random, unrestricted density", dict(stats))
    large(512)


if __name__ == "__main__":
    main()
