"""All-pivot compiler checks and exact ranks under independent noise."""
from collections import Counter as Histogram
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from random import Random

from check_fields import order_three, order_two
from check_interpolation import coefficients
from check_layers import assignments
from check_small import candidates
from interpolate import interpolate
from layer_count import compile_chart


def direct(n, points, weights, observations):
    pairs = [[0, 0] for _ in range(n)]
    total = 0
    for x in points:
        if any(((x >> i) & 1) != b for i, b in observations.items()):
            continue
        a = prod(w[(x >> i) & 1] for i, w in enumerate(weights))
        total += a
        for i in range(n):
            pairs[i][(x >> i) & 1] += a
    return total, tuple(map(tuple, pairs))


def verify(values, p, log, rng, seed=None):
    a = coefficients(values, p)
    d = max(i.bit_count() for i, v in enumerate(a) if v)
    n = len(values).bit_length()-1
    truth = {x for x, v in enumerate(values) if v}
    weights = [(rng.randrange(-2, 9), rng.randrange(-2, 9)) for _ in range(n)]
    obs = {i: rng.randrange(2) for i in range(n) if rng.random() < 0.3}
    reference = direct(n, truth, weights, obs)
    log["tables"] += 1
    for t, c in enumerate(a):
        if not c or t.bit_count() != d:
            continue
        chart = interpolate(n, p, t, a.__getitem__, seed)
        code = compile_chart(chart)
        words = [x for i in range(1 << code.inputs) if (x := code.word(i)) is not None]
        if len(words) != len(truth) or set(words) != truth:
            raise AssertionError(("support", chart, code))
        if code.marginals(weights, obs) != reference or code.total(weights, obs) != reference[0]:
            raise AssertionError(("weighted", chart, code))
        log[len(code.terminal)] += 1
        log["residue"] += len(code.layout.columns) > code.inputs


def signed(rng):
    log = Histogram()
    for n, m, w, primes in [(4, 2, 5, [3, 5, 7, 11]), (5, 2, 5, [3, 5, 7]),
                            (5, 3, 10, [3, 5]), (5, 3, 11, [3, 5])]:
        for p in primes:
            for table in (order_two(n, w, p) if m == 2 else order_three(p, w)):
                values = [table.get(x, 0)*(-1)**x.bit_count() % p for x in range(1 << n)]
                verify(values, p, log, rng)
    print("signed", dict(log), flush=True)


def indicators(rng):
    log = Histogram()
    for n in range(4, 7):
        for d in range(2, n-1):
            m = n-d
            for w in range((1 << m)+1, 3 << (m-1)):
                for a in candidates(n, d, w):
                    verify([int(x in a) for x in range(1 << n)], 3, log, rng, min(a))
    print("seeded", dict(log), flush=True)


def edges(rng):
    log = Histogram()
    for p in (3, 5, 7, 11, 101):
        for n in range(8):
            for m in range(n+1):
                wiring = [rng.randrange(m+1) for _ in range(n-m)]
                flip = rng.randrange(1 << n)
                points = {((x | sum(((x >> j) & 1) << i
                                    for i, j in enumerate(wiring, m))) ^ flip) for x in range(1 << m)}
                values = [(-1)**(x.bit_count()+((x ^ flip) % (1 << m)).bit_count()) % p
                          if x in points else 0 for x in range(1 << n)]
                verify(values, p, log, rng)
        for k in range(3, 10 if p == 3 else 9):
            for level in range(k+1):
                zeros = sum(comb(k, j) for j in range(k+1) if (j-level) % p == 0)
                if (1 << k) < 4*zeros and 2*zeros < (1 << k):
                    for flip in {0, (1 << k)-1, rng.randrange(1 << k)}:
                        verify([((x ^ flip).bit_count()-level) % p for x in range(1 << k)], p, log, rng)
    print("extra", dict(log), flush=True)
    for k in (127, 384):
        # A large degree-one ternary function. The truth table is never built.
        code = compile_chart(interpolate(k, 3, 1, lambda mask: int(mask != 0)))
        weight = (2**k - sum(comb(k, j) for j in range(0, k+1, 3)))
        if code.total() != weight:
            raise AssertionError("binomial count")
        p = Fraction(2, 5)
        weights = [(1-p, p)]*k
        total, pairs = code.marginals(weights)
        count = sum(comb(k, j)*p**j*(1-p)**(k-j) for j in range(k+1) if j % 3)
        mass = sum(comb(k-1, j-1)*p**j*(1-p)**(k-j) for j in range(1, k+1) if j % 3)
        if total != count or any(pair != (count-mass, mass) for pair in pairs):
            raise AssertionError("binomial mass")
        print("large", k, len(code.terminal), weight.bit_length(), flush=True)


def channel(values, matrices):
    """Apply a product of two-by-two maps by local contractions."""
    out = list(values)
    for i, (a, b, c, d) in enumerate(matrices):
        mask = 1 << i
        for z in range(len(values)):
            if not z & mask:
                x, y = out[z], out[z | mask]
                out[z], out[z | mask] = a*x + b*y, c*x + d*y
    return out


def rank(rows):
    a = [list(map(Fraction, r)) for r in rows]
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        for i in range(r+1, len(a)):
            if a[i][j]:
                q = a[i][j]/a[r][j]
                a[i] = [x-q*y for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def cuts(values, noisy, required=None):
    n = len(values).bit_length()-1
    count = 0
    for m in range(1+n):
        if required is not None and m != n//2:
            continue
        for u in combinations(range(n), m):
            left = assignments(u)
            right = assignments(i for i in range(n) if i not in u)
            original, after = [rank([[v[x | y] for x in left] for y in right])
                               for v in (values, noisy)]
            if original != after or required is not None and after != required:
                raise AssertionError((n, m, u, original, after, required))
            count += 1
    return count


def noisy_cuts(rng):
    total = 0
    for k in (2, 4):
        values = [int(x.bit_count() != k) for x in range(1 << (2*k))]
        # Each local matrix is scaled by 3. Undo up to the determinant.
        noisy = channel(values, [(2, 1, 1, 2)]*(2*k))
        if channel(noisy, [(2, -1, -1, 2)]*(2*k)) != [3**(2*k)*v for v in values]:
            raise AssertionError("inverse")
        total += cuts(values, noisy, k+1)
        if len(set(channel(values, [(2, 1, 2, 1)]*(2*k)))) != 1:
            raise AssertionError("singular control")
    print("balanced cuts", total)
    trials = 0
    for n in range(1, 8):
        for _ in range(4):
            values = [rng.randrange(2) for _ in range(1 << n)]
            matrices = []
            for _ in range(n):
                p, q = rng.sample(range(1, 10), 2)
                matrices.append((10-p, p, 10-q, q))
            trials += cuts(values, channel(values, matrices))
    print("arbitrary cuts", trials)


if __name__ == "__main__":
    rng = Random(25495)
    edges(rng)
    signed(rng)
    indicators(rng)
    noisy_cuts(rng)
