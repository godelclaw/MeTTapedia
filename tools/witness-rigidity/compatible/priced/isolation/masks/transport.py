"""Independent checks for signed splicing and adaptive stochastic matrices."""
from itertools import product
from math import prod

from masks import BITS, WORDS, bad_pair, degree, masks

SCALE = 24


def streams(m, word, b):
    return int(bool(m[word] & b))


def signed(m):
    for totals in ((0, -3, 5), (2, -3, 5)):
        def draw(x, i, b):
            a = (2*streams(m, x, b)-1)*(i+1)
            return a if x & b else totals[i]-a
        assert sum(prod(draw(x, i, b) for i, b in enumerate(BITS))
                   for x in WORDS) == prod(totals)


def spread(c):
    return (15, 20)[c]


def narrow(d):
    return (0, 5)[d]


def price(m, x, delta):
    return prod(40 + (1 if x & b else -1)*delta(streams(m, x, b)) for b in BITS)


def entry(m, n, x, y):
    result = 1
    for b in BITS:
        a = spread(streams(m, y, b))
        t = narrow(streams(n, x, b))
        num = SCALE*(a + (t if not (x ^ y) & b else -t))
        assert num % (2*a) == 0
        result *= num//(2*a)
    return result


def compare(m, n):
    size = SCALE**len(BITS)
    d = [[entry(m, n, x, y) for y in WORDS] for x in WORDS]
    assert all(sum(row) == size for row in d)
    assert all(sum(col) == size for col in zip(*d))
    a = [price(m, y, spread) for y in WORDS]
    b = [price(n, x, narrow) for x in WORDS]
    assert [sum(z*u for z, u in zip(row, a)) for row in d] == [size*v for v in b]
    strict = 0
    for k in set(a+b):
        u = sum(max(value-k, 0) for value in a)
        v = sum(max(value-k, 0) for value in b)
        assert v <= u
        # The matrices here have full support.
        assert (v < u) == (min(a) < k < max(a))
        strict += v < u
    return strict


def check():
    good = []
    bad = 0
    for m in masks():
        if bad_pair(m):
            # One point-mass pool failing coverage refutes both majorization laws.
            assert any(degree(m, a, b) == 0 for a, b in product(WORDS, repeat=2))
            bad += 1
        else:
            assert all(degree(m, a, b) == 1 for a, b in product(WORDS, repeat=2))
            signed(m)
            good.append(m)
    strict = sum(compare(m, good[(i*119+41) % len(good)]) for i, m in enumerate(good))
    assert len(good) == 744 and bad == 3352 and strict
    print(len(good), "transports,", bad, "failed covers,", strict, "strict capacity tests")


if __name__ == "__main__":
    check()
