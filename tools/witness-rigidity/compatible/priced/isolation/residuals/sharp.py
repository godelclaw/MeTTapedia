"""Direct checks of the code, central cuts and the physical row scanner."""

from itertools import combinations
from random import Random


def parity(row, x):
    return (row & x).bit_count() & 1


def trial(b, rng):
    m = 200*b
    # The existence proof is exact. This gives a deterministic replayable
    # sample, rejecting a candidate as soon as the weight test fails.
    for _ in range(50):
        rows = [rng.randrange(1 << b) for _ in range(m)]
        if all(2*m < 5*sum(parity(w, x) for w in rows) < 3*m
               for x in range(1, 1 << b)):
            return rows
    raise AssertionError("no balanced candidate in sample")


def block(rows, x, b):
    # b fresh output sites per row, each with its own address.
    return [((1 << b) - 1) * (1 - parity(w, x)) for w in rows]


def scan(rows, physical, b):
    for w, (x, y) in zip(rows, physical, strict=True):
        s = 0
        for i in range(b):
            if w & x & (1 << i):
                s ^= 1
        for l in range(b):
            if ((y >> l) & 1) == s:
                return False
    return True


def copies():
    assert 8 * 5**200 < 6**120 * 4**80
    rng = Random(891653)
    tests = 0
    for b in range(1, 11):
        rows = trial(b, rng)
        m = len(rows)
        assert 40*(40*b*b+1) >= 2*(2+4*m*b)
        for x in range(min(32, 1 << b)):
            y = block(rows, x, b)
            physical = [(x, v) for v in y]
            assert scan(rows, physical, b)
            j = rng.randrange(m)
            physical[j] = (x, y[j] ^ (1 << rng.randrange(b)))
            assert not scan(rows, physical, b)
            tests += 2
    print("scan tests", tests)


def cut(code, n):
    masks = 0
    triples = 0
    for k in range(n+1):
        if not 2*n <= 5*k <= 3*n:
            continue
        for s in combinations(range(n), k):
            u = sum(1 << j for j in s)
            masks += 1
            for tri in combinations(sorted(code), 3):
                triples += 1
                if all((x & u) | (y & ~u) in code for x in tri for y in tri):
                    return masks, triples, (u, tri)
    return masks, triples, None


def main():
    copies()
    # The full set of linear forms on three bits gives length 8 and
    # pairwise distance 4. Every central cut must separate all triples.
    code = {sum(parity(r, x) << r for r in range(8)) for x in range(8)}
    m, t, witness = cut(code, 8)
    assert (m, t, witness) == (70, 3920, None)
    print("central cuts, triples", m, t)
    # A lower distance bound alone permits a four-word rectangle.
    square = {0, 3, 12, 15}
    assert min((x ^ y).bit_count() for x, y in combinations(square, 2)) == 2
    assert all((x & 3) | (y & 12) in square for x in square for y in square)
    assert cut(square, 4)[2] is not None
    print("control rectangle size", len(square))


if __name__ == "__main__":
    main()
