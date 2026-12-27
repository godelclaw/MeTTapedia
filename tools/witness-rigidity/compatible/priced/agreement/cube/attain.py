"""Evaluate the two error norms using actual marginal readings."""

from fractions import Fraction
from random import Random


def schedule(n):
    N = 1 << n
    if n == 4:
        groups = ((1, 3, 7, 5), (2, 6, 14, 10), (4, 12, 13, 15), (8, 9, 11))
        return {x: g[j - 1] if j else 0 for g in groups for j, x in enumerate(g)}
    # In prime dimension every nontrivial cyclic orbit has full length.
    # Choose the parent direction equivariantly on each orbit.
    result = {N - 1: N - 2}
    for x in range(1, N - 1):
        if x in result:
            continue
        b = x & -x
        for _ in range(n):
            assert x not in result
            result[x] = x ^ b
            x = 2 * x % (N - 1)
            b = 2 * b % (N - 1)
    return result


def score(w, P):
    cost = 0
    for x, z in P.items():
        b = x ^ z
        assert b.bit_count() == 1
        for y in range(len(w)):
            if not y & b:
                a, h, c, d = w[x][y], w[x][y ^ b], w[z][y], w[z][y ^ b]
                cost += max(abs(a + h - c - d), abs(a + c - h - d))
    return cost


def losses(w):
    N = len(w)
    pin = mean = 0
    for d in range(N):
        orbit = [w[x][x ^ d] for x in range(N)]
        s = sum(orbit)
        pin += sum(abs(a - orbit[0]) for a in orbit)
        mean += sum(abs(N * a - s) for a in orbit)
    return pin, mean


def check(n):
    P = schedule(n)
    N = 1 << n
    K = (N - 1 + n - 1) // n
    assert set(P) == set(range(1, N))
    groups = {}
    for x in P:
        y = x
        seen = set()
        while P[y]:
            assert y not in seen
            seen.add(y)
            y = P[y]
        groups.setdefault(y, set()).add(x)
    S = max(groups.values(), key=len)
    assert len(S) == K and len(groups) == n
    # Multiply the probability table by N^3. Shift the diagonal only.
    v = [[N + (N * (x in S) - K if x == y else 0) for y in range(N)] for x in range(N)]
    assert min(map(min, v)) > 0
    assert all(sum(v[x][x ^ d] for x in range(N)) == N * N for d in range(N))
    assert score(v, P) == N
    assert losses(v) == (K * N, 2 * K * (N - K) * N)
    rng = Random(n)
    for _ in range(10):
        w = [[rng.randrange(-5, 6) for _ in range(N)] for _ in range(N)]
        cost = score(w, P)
        a, b = losses(w)
        assert a <= K * cost and b <= 2 * K * (N - K) * cost
    print(n, N * (N - 1) // 2, K, Fraction(2 * K * (N - K), N))


if __name__ == "__main__":
    for n in (1, 2, 3, 4, 5, 7):
        check(n)
