"""Direct incidence counts independent of the hyperplane recurrence."""

from functools import cache
from itertools import product
from math import prod, comb


def tuples(q, n, k):
    v = list(product(range(q), repeat=n))

    def gen(prefix, space):
        if len(prefix) == k:
            yield prefix
            return
        for x in v:
            if x not in space:
                expanded = {
                    tuple((a + b * i) % q for a, b in zip(y, x))
                    for i in range(q)
                    for y in space
                }
                yield from gen(prefix + (x,), expanded)

    yield from gen((), {v[0]})


@cache
def peak(q, n, k):
    if not k:
        return 1
    v = (q - 1) * (
        (q**n - q ** (k - 1)) * peak(q, n, k - 1) + q ** (k - 1) * peak(q, n - 1, k - 1)
    )
    assert v % q == 0
    return v // q


def incidence(q, n, k):
    rows = list(product(range(q), repeat=n))
    frames = set(tuples(q, n, k))
    m = len(frames)
    assert m == prod(q**n - q**j for j in range(k))
    bits = [dict.fromkeys(rows, 0) for _ in range(k)]
    for b, v in enumerate(frames):
        for i, t in enumerate(v):
            bits[i][t] |= 1 << b
    masks = [
        {
            f: sum(bit for v, bit in zs.items() if sum(x * y for x, y in zip(f, v)) % q)
            for f in rows
        }
        for zs in bits
    ]
    target = peak(q, n, k)
    total = 0
    for fs in product(rows, repeat=k):
        live = (1 << m) - 1
        for mask, f in zip(masks, fs):
            live &= mask[f]
        actual = live.bit_count()
        assert actual <= target
        assert (actual == target) == (fs in frames)
        total += 1
    print(q, n, k, total, m, target)


def bounds():
    for n in range(31):
        m = prod(2**n - 2**j for j in range(n))
        p = peak(2, n, n)
        assert (2**n - n - 1) * p < m
        # The independent-tests specialization of the GL character formula.
        assert 2**n * p == sum(
            comb(n, k) * (m // prod(2 ** (n - i) - 1 for i in range(k)))
            for k in range(n + 1)
        )
        assert (m + p - 1) // p == 2**n - n
    print("Binary 0 through 30 passed, including the character formula.")


if __name__ == "__main__":
    print("q n k tests frames maximum")
    for q, n in [(2, 4), (3, 3), (5, 2)]:
        for k in range(n + 1):
            incidence(q, n, k)
    bounds()
