"""Cross-check the coprime rectangle with intervals of several widths."""

from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def primes(y):
    return [p for p in range(2, y+1) if all(p % q for q in range(2, p))]


def discrepancy():
    count = 0
    for k in range(7):
        for s in combinations(primes(13), k):
            d = prod((Fraction(p-1, p) for p in s), start=Fraction(1))
            safe = [gcd(i, prod(s)) == 1 for i in range(401)]
            prefix = [0]
            for i in range(1, len(safe)):
                prefix.append(prefix[-1]+safe[i])
            for b in range(1, 401):
                for a in [0, b//5, b//2, b-1]:
                    assert abs(prefix[b]-prefix[a]-d*(b-a)) <= 2**k-1
                    count += 1
    print("discrepancy intervals", count)


def cover():
    count = mixed = excluded = 0
    for r in [2, 3, 5, 7, 11]:
        for w in [13, 30, 75]:
            for y in [4, 9, 20, 32]:
                for n in range(1, 26):
                    a, b = 11*n+w, 19*n+y
                    rows = [i for i in range(a-w+1, a+1) if gcd(i, prod(primes(r))) == 1]
                    cols = list(range(b-y+1, b+1))
                    bad = {(i, j) for i in rows for j in cols if gcd(i, j) > 1}
                    medium = set()
                    for p in primes(y):
                        if p > r:
                            medium.update((i, j) for i in rows for j in cols if not i%p and not j%p)
                    large = {(i, j) for i in rows for j in cols if
                             any(gcd(i, j) % p == 0 for p in primes(gcd(i, j)) if p > y)}
                    assert bad == medium | large
                    assert len(large) <= len(rows)*a.bit_length()
                    excluded += len(bad)
                    mixed += bool((large-medium) and (medium-large))
                    count += 1
    print("rectangles, both kinds needed, excluded pairs", count, mixed, excluded)


if __name__ == "__main__":
    discrepancy()
    cover()
