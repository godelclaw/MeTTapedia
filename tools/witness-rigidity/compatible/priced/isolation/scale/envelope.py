"""Finite pattern search and exact checks of both asymptotic end regimes."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, log


def optimum(n, u):
    if u == 2 and n >= 4:
        # Only the pair itself can supply 11. All pairs also supply the rest.
        rows = list(combinations(range(n), 2))
        assert all({(i in s, j in s) for s in rows} ==
                   {(0, 0), (0, 1), (1, 0), (1, 1)} for i, j in rows)
        return len(rows)
    pairs = list(combinations(range(n), 2))
    universe = (1 << (4*len(pairs)))-1
    bits = [sum(1 << (4*t+2*(i in s)+(j in s))
                for t, (i, j) in enumerate(pairs))
            for k in range(u+1) for s in combinations(range(n), k)]
    for count in range(4, len(bits)+1):
        for rows in combinations(bits, count):
            union = 0
            for z in rows:
                union |= z
            if union == universe:
                return count
    raise AssertionError((n, u))


def main():
    exact = {}
    for n in range(3, 6):
        for u in range(2, n):
            m = optimum(n, u)
            exact[n, u] = m
            q = n/u
            assert log(n) <= (m/q)*(1+log(q))
            assert m <= comb(n, 2) + (ceil(q)+1)*ceil(log(n)/log(q)) + 1
    # q=2^j and n=q^k give intensity k/q exactly.
    trials = 0
    for j in range(1, 15):
        q = 2**j
        for k in range(2, 20):
            n, u = q**k, q**(k-1)
            size = (q+1)*k
            assert n <= comb(size, k) and n*k <= u*size
            a = Q(k, q)
            assert Q(size+1, q*q) <= (1+Q(2, q))*(a+Q(1, q))+Q(1, q*q)
            trials += 1
    # On a single oscillating sequence the naive coefficient one fails at u=2.
    for i in range(4, 33):
        q = 2**i
        n = 2*q
        assert Q(comb(n, 2), q*q) == 2-Q(1, q)
        # Compare the algebraic root to the explicit sparse and dense bounds.
        for z, a in [(Q(2), Q(i+1, i*q)), (Q(1), Q(1)), (Q(1), Q(q))]:
            assert max(z, a)**2 < z*max(z, a)+a*a < (z+a)**2
            assert (z+a)**2 > z*(z+a)+a*a
    print(exact, trials)


if __name__ == "__main__":
    main()
