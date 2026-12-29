"""Direct prefix evaluation of cell lookup and integer length controls."""
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from formulas import bit, evaluate, join, meet, neg, parity, variable


def test(seed, target):
    arg = parity([i for i in range(3) if seed >> (i+1) & 1])
    return arg if target ^ (seed & 1) else neg(arg)


def affine(w, y):
    return (w & 1) ^ ((w >> 1 & y).bit_count() & 1)


def formula(x, d, p, left, right):
    rows = [join(meet(test(p, 0), test(left, j)),
                 meet(test(p, 1), test(right, j))) for j in (0, 1)]
    eq = bit(1)
    for i in range(3):
        arg = variable(i)
        eq = meet(eq, arg if d >> i & 1 else neg(arg))
    present = bit(0)
    guard = bit(1)
    for i in range(4):
        row = rows[i//2]
        present = join(present, row)
        guard = meet(guard, join(bit(x >> i & 1), neg(row)))
    code = join(eq, meet(present, guard))
    assert len(code) <= 1024
    return bytes(code + [0]*(1024-len(code)))


def clog(n):
    return (n-1).bit_length()


def dimensions(v, d):
    t = clog(100*v)
    h = 2**clog(2*t)
    a = (d+1)*t + (7*d+1)*clog(t) + 8*d+5
    assert 4 <= a <= t*t
    for n in (a, a+1, t*t):
        k = clog(n)
        row = (1 + clog(2*t)*3*4**k) + (1 + 100*(2+t*3*4**k)) + 1
        size = 1 + h*(row+1)
        slots = (1+n*3) + ((1+v*(size+1)) + (1+v*(size+4)) + 1) + 1
        bits = slots*(k+2)
        assert bits <= 24000*v*t**7
        assert bits**d*(24*t*2**t) < 2**n


def verify():
    rng = Random(107)
    parsed = nonlinear = 0
    for _ in range(128):
        p, a, b = [rng.randrange(16) for _ in range(3)]
        labels = [affine((a, b)[affine(p, y)], y) for y in range(8)]
        nonlinear += not any(labels == [affine(w, y) for y in range(8)] for w in range(16))
        d = rng.randrange(8)
        words = [formula(x, d, p, a, b) for x in range(16)]
        diffs = [{i for i, (w, z) in enumerate(zip(words[0], row)) if w != z}
                 for row in words]
        assert len(diffs[-1]) == 4
        for x, word in enumerate(words):
            assert diffs[x] <= diffs[-1] and len(diffs[x]) == x.bit_count()
            assert all((word[i] ^ words[0][i]) == 1 for i in diffs[x])
            for y, j in enumerate(labels):
                assert bool(evaluate(word, y)) == (y == d or (x >> (2*j)) & 3 == 3)
                parsed += 1
    assert nonlinear > 0
    for d, j in product(range(13), range(1, 21)):
        dimensions(2**(16*d+7+j), d)
    return parsed, nonlinear, 13*20*3


if __name__ == "__main__":
    print(verify())
