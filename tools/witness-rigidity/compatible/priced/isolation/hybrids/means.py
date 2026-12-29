"""Exact integer checks of fractional products and a two-copy conditioning test."""
from decimal import Decimal, localcontext
from itertools import product
from math import prod
from random import Random


def fractional():
    rng = Random(2474)
    total = strict = 0
    d = 6
    for _ in range(1200):
        dims = [rng.randrange(2, 5) for _ in range(rng.randrange(1, 5))]
        xs = list(product(*(range(n) for n in dims)))
        functions = []
        powers = []
        capacity = [d]*len(dims)
        for _ in range(6):
            local = [i for i in range(len(dims)) if rng.randrange(2)]
            w = rng.randrange(1 + min((capacity[i] for i in local), default=9))
            for i in local:
                capacity[i] -= w
            values = {}
            row = []
            for x in xs:
                key = tuple(x[i] for i in local)
                row.append(values.setdefault(key, rng.randrange(1, 6)))
            functions.append(row)
            powers.append(w)
        # Apply the exponential form to log(v^d), with weights w/d.
        m = len(xs)
        left = sum(prod(v**w for v, w in zip(row, powers)) for row in zip(*functions))**d
        right = prod(sum(v**d for v in row)**w for row, w in zip(functions, powers))
        assert left * m**sum(powers) <= right * m**d
        strict += left * m**sum(powers) < right * m**d
        total += 1
    # Two weight-one factors depending on the same fair bit violate the conclusion.
    assert 2*(1**2+3**2) > (1+3)**2
    return total, strict


def condition():
    # A predicate may be chosen separately for each record.
    checked = improved = 0
    with localcontext() as ctx:
        ctx.prec = 50
        for n in range(1, 4):
            m = 1 << n
            for mask in range(1, 1 << m):
                cell = [x for x in range(m) if mask >> x & 1]
                flag = [sum(x >> i & 1 for x in cell)*2 < len(cell) for i in range(n)]

                def count(x, z):
                    return sum(((x >> i) & 1) == c and ((z >> i) & 1) == c
                               for i, c in enumerate(flag))

                prior = Decimal(sum(count(x, z) for x in range(m) for z in range(m))) / m**2
                posterior = Decimal(sum(count(x, z) for x in cell for z in cell)) / len(cell)**2
                cost = 2*(Decimal(m)/len(cell)).ln()
                for r in (1, 2, 7):
                    for t in (Decimal(1)/50, Decimal(1)/3, Decimal(2)):
                        assert (1-(-t).exp())*prior <= t*posterior + r*cost
                        checked += 1
                improved += prior > posterior
        assert improved
    return checked, improved


if __name__ == "__main__":
    print(fractional(), "fractional cases, strict")
    print(condition(), "conditional bounds, classes with smaller mean")
