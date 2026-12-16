"""Independently enumerate the support spectra at every rank through n = 7.

Requires Python 3.10+ and check_systems.py. Includes unused bits and the
degenerate ranks. A case consists of a normalized matrix and a target.
"""
from math import comb

from check_systems import normalized


def first_three(n, r):
    m = 1 << max(n - 2*r, 0)
    if r in (0, n):
        return [m]
    s = (5*m + 3)//4
    if n == r+1:
        return [m, s]
    return [m, s, max(s + 1, (21*m + 15)//16)]


def thin(n, r):
    if not r:
        return set()
    m = n - 2*r
    if m < 2:
        return set()
    counts = set()
    for k in range(4, m+3):
        for a in range(3):
            w = sum(comb(k, j) for j in range(a, k+1, 3)) << (m+2-k)
            if (1 << m) < w and 2*w < 3 << m:
                counts.add(w)
    return counts


def check(n, r):
    cases = 0
    weights = set()
    for _, groups in normalized(r, n, include_zero=True):
        cases += 3**r
        weights.update(map(len, groups.values()))
    ordered = sorted(weights)
    m = 1 << max(n - 2*r, 0)
    if ordered[:3] != first_three(n, r) or ordered[-1] != 1 << (n-r):
        raise AssertionError((n, r, ordered))
    if {w for w in weights if m < w and 2*w < 3*m} != thin(n, r):
        raise AssertionError((n, r, "spectrum", ordered))
    return cases, ordered


def main():
    total = 0
    print("n rank cases positive_weights")
    for n in range(8):
        for r in range(n+1):
            cases, weights = check(n, r)
            total += cases
            print(n, r, cases, weights)
    print("System and target cases", total)


if __name__ == "__main__":
    main()
