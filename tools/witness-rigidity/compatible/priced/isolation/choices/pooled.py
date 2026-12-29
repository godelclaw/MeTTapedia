"""Evaluate the common-capacity reversal directly and by exact convolution."""
from collections import Counter
from itertools import product
from math import prod

from pair import OPTIONS
from triple import cyclic, CAP, WORDS

SCALE = 10**7
UPPER = {216: 10120366, 270: 10102738, 1080: 9993912, 3375: 9905342}
LOWER = {216: 9881067, 540: 9952054, 1350: 10023552, 3375: 10095563}


def histogram(mask):
    return Counter(prod(OPTIONS[(mask(x) >> i) & 1][x[i]] for i in range(3)) for x in WORDS)


def convolution(hist, single):
    out = Counter()
    for x, n in hist.items():
        for y, m in single.items():
            out[x*y] += n*m
    return out


def evaluate(single, rates, upper):
    assert set(single) == set(rates)
    assert sum(x*n for x, n in single.items()) == 19683
    for x, c in rates.items():
        if upper:
            assert x*c**128 >= CAP*SCALE**128
        else:
            assert CAP*c**128 >= x*SCALE**128
    numerator = sum(x*n*rates[x] for x, n in single.items())
    den = 19683*SCALE
    assert numerator == 27*(7289113214 if upper else 7289892223)
    assert 0 < numerator < den
    hist = Counter({1: 1})
    values = []
    for k in range(1, 41):
        hist = convolution(hist, single)
        value = sum(n*min(CAP**k, x) for x, n in hist.items())
        if k <= 3:
            assert value == sum(min(CAP**k, prod(t))
                                for t in product(single.elements(), repeat=k))
        total = 19683**k
        assert (value if upper else total-value)*den**k <= total*numerator**k
        values.append(value)
    return values


if __name__ == "__main__":
    cycle = evaluate(histogram(lambda x: cyclic(x, 1)), UPPER, True)
    fixed = evaluate(histogram(lambda _: 7), LOWER, False)
    assert cycle[:3] == [16335, 289250433, 5384775366873]
    assert fixed[:3] == [15201, 284858937, 5603752442277]
    assert [k for k, (a, b) in enumerate(zip(cycle, fixed), 1) if a >= b] == [1, 2]
    print("first three pooled totals", cycle[:3], fixed[:3])
    print("first reversal 3, fixed wins at all tested powers 3 through", len(fixed))
