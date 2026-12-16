"""Check all Boolean indicators on at most six bits strictly between minimum and 3/2 of it.

Python 3.10+, standard library. Two independent generators compare sets of
truth tables. One uses only polynomial degree and the minimum support bound.
For f=(a,b), the last-bit split, f=a+x*(b-a). Degree <= d holds iff
both slices have degree <= d and the degree-d coefficients coincide.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def signature(a, n, d):
    """Use the multilinear coefficient transform over F_3, independently of rank."""
    t = [0] * (1 << n)
    for x in a:
        t[x] = 1
    for j in range(n):
        bit = 1 << j
        for x in range(1 << n):
            if x & bit:
                t[x] = (t[x] - t[x ^ bit]) % 3
    if any(v and x.bit_count() > d for x, v in enumerate(t)):
        return None
    return bytes(v for x, v in enumerate(t) if x.bit_count() == d)


def combine(a, b, m):
    return a + tuple(x + (1 << m) for x in b)


@lru_cache(None)
def quadratics(n):
    """All Boolean functions of degree <= 2, including constant and linear."""
    if n == 0:
        return ((), (0,))
    groups = defaultdict(list)
    for a in quadratics(n-1):
        groups[signature(a, n-1, 2)].append(a)
    return tuple(combine(a, b, n-1) for g in groups.values()
                 for a, b in product(g, repeat=2))


def small_slices(n, d, w):
    """Filter small supports on the half cube before computing their signatures.

    The alternating full-cube sum of f times any monomial of size < n-d
    vanishes. The first two levels suffice here as a speedup. Always test
    the exact degree as well.
    """
    signs = [(-1)**x.bit_count() for x in range(1 << n)]
    moments = [tuple(s if x & (1 << j) else 0 for x, s in enumerate(signs))
               for j in range(n)]
    for a in combinations(range(1 << n), w):
        if d < n and sum(map(signs.__getitem__, a)) % 3:
            continue
        if d+1 < n and any(sum(map(row.__getitem__, a)) % 3 for row in moments):
            continue
        sig = signature(a, n, d)
        if sig is not None:
            yield sig, a


def candidates(n, d, w):
    m = n - 1
    if d == 2:
        for a in quadratics(n):
            if len(a) == w:
                yield a
        return
    # A zero slice requires degree <= d-1 on the other slice.
    for a in candidates(m, d-1, w):
        yield combine(a, (), m)
        yield combine((), a, m)
    # Any nonzero slice has >= 2^(m-d) points by the top monomial bound.
    for left in range(1 << (m-d), w//2+1):
        index = defaultdict(list)
        for sig, a in small_slices(m, d, left):
            index[sig].append(a)
        for sig, b in small_slices(m, d, w-left):
            for a in index.get(sig, ()):
                yield combine(a, b, m)
                if 2*left != w:
                    yield combine(b, a, m)


def partitions(n, u):
    """u unlabeled nonempty odd blocks and any leftover pins."""
    def visit(i, blocks):
        if len(blocks) > u or len(blocks) + n - i < u:
            return
        if i == n:
            if all(b.bit_count() % 2 for b in blocks):
                yield blocks
            return
        yield from visit(i+1, blocks)  # pin
        bit = 1 << i
        yield from visit(i+1, blocks + (bit,))
        for j, b in enumerate(blocks):
            yield from visit(i+1, blocks[:j] + (b | bit,) + blocks[j+1:])

    return visit(0, ())


def predicted(n, u):
    """Generate the structural side directly, by all partitions and flips."""
    out = defaultdict(set)
    for blocks in partitions(n, u):
        code = [0]
        for b in blocks:
            code += [x | b for x in code]
        for k in range(4, u+1):
            for subset in combinations(range(u), k):
                mask = sum(1 << j for j in subset)
                for residue in range(2 if k == 4 else 3):
                    a = [x for i, x in enumerate(code)
                         if (i & mask).bit_count() % 3 == residue]
                    for t in range(1 << n):
                        out[len(a), k].add(tuple(sorted(x ^ t for x in a)))
    return out


def check(n, d):
    m = n - d
    minimum = 1 << m
    forms = predicted(n, m+2)
    if not all(minimum < w and 2*w < 3*minimum for w, _ in forms):
        raise AssertionError((n, d, "converse", list(forms)))
    counts = Counter()
    for w in range(minimum+1, 3*minimum//2):
        actual = set(candidates(n, d, w))
        expected = set()
        for k in range(4, m+3):
            block = forms[w, k]
            if expected & block:
                raise AssertionError((n, d, w, "ambiguous arity", k))
            expected |= block
            if block:
                print(n, d, w, k, len(block))
                counts[4*w == 5*minimum, k] += len(block)
        if actual != expected:
            raise AssertionError((n, d, w, "symmetric difference",
                                  next(iter(actual ^ expected))))
        for a in actual:
            sig = signature(a, n, d)
            if not sig or not any(sig) or len(a) != w:
                raise AssertionError((n, d, a))
    return counts


def boundary():
    a = (4, 11, 14, 23, 24, 30)
    cols = {tuple((x >> i) & 1 for x in a) for i in range(5)}
    if not (any(signature(a, 5, 3)) and signature(a, 5, 2) is None
            and len(cols) == 5 and all(len(set(col)) == 2 for col in cols)
            and all(tuple(1-v for v in col) not in cols for col in cols)
            and Counter(x & 5 for x in a)[4] == 3):
        raise AssertionError(a)


def main():
    # Degree zero is constant. Degree one indicators are literals or constants.
    # For m <= 1 no integer weight belongs to the strict interval.
    totals = Counter()
    print("n d weight arity indicators")
    for n in range(4, 7):
        for d in range(2, n-1):
            totals.update(check(n, d))
    print("In the open interval", sum(totals.values()))
    print("At second weight", totals[True, 4], "four", totals[True, 5], "five")
    boundary()
    print("Endpoint obstruction verified")


if __name__ == "__main__":
    main()
