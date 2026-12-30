"""Exact binomial residue counts via cyclic polynomial multiplication."""

from math import comb


def times(x, y):
    p = len(x)
    return [sum(x[j] * y[(i - j) % p] for j in range(p)) for i in range(p)]


def counts(n, p):
    z = [1] + [0] * (p - 1)
    a = [1, 1] + [0] * (p - 2)
    while n:
        if n & 1:
            z = times(z, a)
        n //= 2
        if n:
            a = times(a, a)
    return z


def main():
    for p in range(2, 14):
        for n in range(41):
            assert counts(n, p) == [sum(comb(n, j) for j in range(i, n + 1, p))
                                    for i in range(p)]
    for p in range(2, 6):
        n = 4 * p**8
        masses = counts(n, p)
        assert sum(masses) == 1 << n
        assert min(masses) > 0
        for c in masses:
            assert abs(p * c - (1 << n)) * p**2 <= 1 << n
        for d in range(1, p + 1):
            assert (p - 1) * (p * max(masses))**d <= p << (n * d)
        print("modulus", p, "checked", n, "bits")
    assert min(counts(2, 5)) == 0


if __name__ == "__main__":
    main()
