"""Oracle access, point values, independent weights and a structured large example."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_fields import order_three
from check_filtration import signed_four
from check_interpolation import coefficients
from probe_recovery import recover


def budget(d, m):
    return d*(m+1)+comb(d, 2)*comb(m+1, 2)


def compile_once(n, top, lead, oracle):
    seen = set()
    d = top.bit_count()

    def read(t):
        assert 0 <= t < 1 << n and t not in seen and t != top
        assert d-1 <= t.bit_count() <= d and (top & ~t).bit_count() <= 2
        seen.add(t)
        return oracle(t)

    out = recover(n, top, lead, read)
    assert len(seen) == budget(d, n-d)
    return out


def check(n, tables, rng):
    stats = Counter()
    for table in tables:
        vals = [table.get(x, 0)*(-1)**x.bit_count() % 3 for x in range(1 << n)]
        coeff = coefficients(vals, 3)
        d = max(i.bit_count() for i, a in enumerate(coeff) if a)
        m = n-d
        if 4*len(table) >= 7 << m:
            continue
        stats["tables"] += 1
        stats[f"d={d}"] += 1
        weights = [(rng.randrange(6), rng.randrange(6)) for _ in range(n)]
        expected = sum(prod(w[x >> i & 1] for i, w in enumerate(weights)) for x in table)
        for t, a in enumerate(coeff):
            if a and t.bit_count() == d:
                out = compile_once(n, t, a, coeff.__getitem__)
                assert [out.value(z) for z in range(1 << n)] == vals, (out, t, table)
                assert out.partition(weights) == expected
                stats["pivots"] += 1
                stats[f"extra={len(out.inputs)-m}"] += 1
                stats["three sums"] += hasattr(out.program, "controls")
    print(n, dict(stats), flush=True)


def four():
    yield from signed_four()
    for w in (1, 2, 3):
        for sites in combinations(range(16), w):
            for tail in product((1, 2), repeat=w-1):
                if w == 1 or (1+sum(tail)) % 3 == 0:
                    yield dict(zip(sites, (1,)+tail))


def large(d, m):
    # Polynomial is (sum A - 1)(sum B - 2) times d-2 negative literals.
    # A and B have 3 and m-1 bits. Each uses a different bias.
    a = 7
    b = ((1 << (m+2))-1) ^ a
    neg = ((1 << (d-2))-1) << (m+2)
    top = 9 | neg

    def coeff(mask):
        i, j = (mask & a).bit_count(), (mask & b).bit_count()
        return (i <= 1 and j <= 1) * (1 if i else -1) * (1 if j else -2) * (
            -1)**(mask & neg).bit_count()

    out = compile_once(m+d, top, coeff(top), coeff)
    assert len(out.inputs) == m+2
    expected = ((1+2)**3-3*2)*sum(comb(m-1, i)*3**i for i in range(m) if i % 3 != 2)
    assert out.partition([(1, 2)]*3+[(1, 3)]*(m-1)+[(1, 5)]*(d-2)) == expected
    count = out.partition([(1, 1)]*(m+d))
    assert 3 << m <= 2*count and 4*count < 7 << m
    print(m+d, budget(d, m), "probes", count, "witnesses", expected, "weighted")


if __name__ == "__main__":
    rng = Random(1071)
    check(4, four(), rng)
    check(5, order_three(3, 13), rng)
    large(32, 44)
