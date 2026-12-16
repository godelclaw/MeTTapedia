"""Cross-check the signed-table classification with finite linear algebra.

Python 3.10+, no external packages. Table values are signed masses, i.e.
polynomial values multiplied by parity. Enumerate the kernel of all
low-order marginal tests on a prescribed support, up to global scaling.
Independently enumerate affine histograms modulo coordinate symmetries.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb


def rref_kernel(rows, size, p):
    """Return all normalized vectors with no zero entry in the kernel."""
    pivots = []
    for col in range(size):
        h = len(pivots)
        q = next((i for i in range(h, len(rows)) if rows[i][col]), None)
        if q is None:
            continue
        rows[h], rows[q] = rows[q], rows[h]
        inv = pow(rows[h][col], -1, p)
        rows[h] = [x*inv % p for x in rows[h]]
        for i, row in enumerate(rows):
            if i != h and row[col]:
                rows[i] = [(x-row[col]*y) % p for x, y in zip(row, rows[h])]
        pivots.append(col)
    free = [j for j in range(size) if j not in pivots]
    if not free:
        return
    # Normalize the first free variable to one, then normalize at the
    # first support point to compare tables with different pivot choices.
    for values in product(range(1, p), repeat=len(free)-1):
        vector = [0]*size
        for j, v in zip(free, (1,)+values):
            vector[j] = v
        for j, row in zip(pivots, rows):
            vector[j] = -sum(row[i]*vector[i] for i in free) % p
        if all(vector):
            inv = pow(vector[0], -1, p)
            yield tuple(v*inv % p for v in vector)


def order_two(n, w, p):
    for points in combinations(range(1 << n), w):
        rows = [[1]*w] + [[(x >> j) & 1 for x in points] for j in range(n)]
        for values in rref_kernel(rows, w, p):
            yield dict(zip(points, values))


def moment(table, mask, p):
    return sum(v for x, v in table.items() if not x & mask) % p


def order_three(p, w):
    """All signed tables at order three in dimension five, modulo scale.

    A zero half leaves an affine polynomial on four bits. Otherwise both
    halves have order at least two. Their six order-two moments must
    cancel. This last condition is also sufficient.
    """
    for coeff in product(range(p), repeat=5):
        if next((v for v in coeff if v), None) != 1:
            continue
        half = {}
        for x in range(16):
            val = (coeff[4]+sum(coeff[j] for j in range(4) if x >> j & 1)) % p
            if val:
                half[x] = val * (-1)**x.bit_count() % p
        if len(half) == w:
            yield half
            yield {x+16: v for x, v in half.items()}

    def index(table):
        return tuple(moment(table, (1 << i) | (1 << j), p)
                     for i, j in combinations(range(4), 2))

    for size in range(4, w//2+1):
        left = defaultdict(list)
        for table in order_two(4, size, p):
            left[index(table)].append(table)
        for right in order_two(4, w-size, p):
            sig = index(right)
            for c in range(1, p):
                for a in left.get(tuple(-c*t % p for t in sig), ()):
                    b = {x: c*v % p for x, v in right.items()}
                    yield a | {x+16: v for x, v in b.items()}
                    if 2*size != w:
                        yield b | {x+16: v for x, v in a.items()}


def test_pivots(table, n, m, p):
    """Check all admissible observations and all nonzero residuals."""
    tests = [s for s in range(1 << n) if s.bit_count() < m]
    if any(moment(table, s, p) for s in tests):
        raise AssertionError(("order", p, table))
    count = 0
    for obs in range(1 << n):
        if obs.bit_count() != m or not moment(table, obs, p):
            continue
        count += 1
        groups = defaultdict(list)
        for x in table:
            groups[x & obs].append(x)
        if len(groups) != 1 << m or max(map(len, groups.values())) != 2:
            raise AssertionError(("cell", p, obs, table))
        direction = None
        for i in range(n):
            def average(xs):
                den = sum(table[x] for x in xs) % p
                num = sum(table[x] for x in xs if x >> i & 1) % p
                return num * pow(den, -1, p) % p

            g = {y: average(xs) for y, xs in groups.items()}
            for y in g:
                predicted = g[0]+sum(g[1 << j]-g[0] for j in range(n) if y >> j & 1)
                if g[y] != predicted % p:
                    raise AssertionError(("affine", p, obs, table))
            r = tuple((((x >> i) & 1)-g[x & obs]) % p for x in table)
            if not any(r):
                continue
            if len({x & (obs | (1 << i)) for x in table}) != len(table):
                raise AssertionError(("projection", p, obs, table))
            if direction is not None and r not in (direction, tuple(-t % p for t in direction)):
                raise AssertionError(("sign", p, obs, table))
            direction = r
        if direction is None:
            raise AssertionError(("missing residual", p, obs, table))
    if not count:
        raise AssertionError(("missing pivot", table))
    return count


def check_tables(n, m, p, w):
    if m == 2:
        tables = order_two(n, w, p)
    else:
        tables = order_three(p, w)
    count = pivots = indicators = 0
    for table in tables:
        count += 1
        pivots += test_pivots(table, n, m, p)
        values = {v * (-1)**x.bit_count() % p for x, v in table.items()}
        indicators += len(values) == 1
    if (p != 3 and indicators) or bool(count) != (w in predicted(m, p)):
        raise AssertionError((n, m, p, w, count, indicators))
    return count, pivots, indicators


def predicted(m, p):
    if p == 2:
        return set()
    if p == 3:
        return {sum(comb(k, j) for j in range(a, k+1, 3)) << (m+2-k)
                for k in range(4, m+3) for a in range(2 if k == 4 else 3)}
    return {w << (m-k) for k, w in [(2, 5), (4, 22), (6, 93)] if k <= m}

def affine_histograms(p, e, n):
    """Additive group of GF(p^e). Roots determine the support size.

    Permute the active coefficients and independently negate them by
    flipping inputs. Negation merely changes the constant, which ranges
    over the entire field. Zero coefficients are free bits.
    """
    q = p**e
    powers = [p**i for i in range(e)]
    plus = [[sum(d*((x//d+y//d) % p) for d in powers)
             for y in range(q)] for x in range(q)]
    reps = [x for x in range(1, q) if x <= plus[x].index(0)]
    total = 0
    observed = [set() for _ in range(n+1)]
    for k in range(n+1):
        for slopes in combinations_with_replacement(reps, k):
            values = [1]+[0]*(q-1)
            for x in slopes:
                # The two choices of sign have identical coverage.
                values = [v+values[y] for v, y in zip(values, plus[x])]
            total += q
            for roots in set(values):
                if (1 << k) < 4*roots and 2*roots < (1 << k):
                    for d in range(k, n+1):
                        observed[d].add(((1 << k)-roots) << (d-k))
    for d in range(1, n+1):
        if observed[d] != predicted(d-1, p):
            raise AssertionError((q, d, observed[d], predicted(d-1, p)))
    return total, sorted(observed[n])


def main():
    print("q max_dimension affine_cases thin_weights_at_max")
    for p, e, n in [(2, 1, 12), (2, 2, 12), (2, 3, 10), (3, 1, 12),
                    (3, 2, 12), (5, 1, 12), (5, 2, 8), (7, 1, 12), (11, 1, 12)]:
        print(p**e, n, *affine_histograms(p, e, n))
    print("n order prime weight tables pivots indicators")
    totals = Counter()
    for n, m, w, primes in [(4, 2, 5, [2, 3, 5, 7, 11]), (5, 2, 5, [2, 3, 5, 7]),
                            (5, 3, 10, [2, 3, 5]), (5, 3, 11, [2, 3, 5])]:
        for p in primes:
            count, pivots, indicators = check_tables(n, m, p, w)
            totals.update(tables=count, pivots=pivots, indicators=indicators)
            print(n, m, p, w, count, pivots, indicators)
    print(dict(totals))


if __name__ == "__main__":
    main()
