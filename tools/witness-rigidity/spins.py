"""Classify small quadratic tables on up to eight homogeneous spins over F3.

Only the Python standard library is needed. A table c + sum a_ij s_i s_j
is represented by its constant and then the strictly upper triangular
entries in lexicographic order. Each s_i takes values +/-1. Fixing one
spin at +1 gives an arbitrary quadratic on one fewer Boolean variables.

Contract two spins. Both signs give homogeneous quadratics again. At
least one of the contractions has density at most that of the child.
Conversely all extensions of a given contraction p have the form

    p(s) + (s_new - s_i) sum_j u_j s_j.

On the opposite slice this is p(s) + s_i sum_j u_j s_j, over F3.
Check every i and u, including zero and all isolated vertices. Equivalence
allows permutation, individual sign switches and overall scaling.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product


def residue(a):
    return (0, 1, -1)[a % 3]


@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))


def matrix(n, q):
    a = [[0]*n for _ in range(n)]
    for (i, j), v in zip(pairs(n), q[1:], strict=True):
        a[i][j] = a[j][i] = v
    return a


def degree_sequence(a):
    return tuple(sum(map(abs, row)) for row in a)


def switches(a, b, scale):
    """Backtrack on a signed permutation carrying a to b.

    For fixed images of the vertices, each previously mapped neighbor
    dictates the new sign. The first assigned sign can always be set to +1.
    """
    n = len(a)
    da, db = degree_sequence(a), degree_sequence(b)
    images = [tuple(j for j in range(n) if db[j] == d) for d in da]
    order = sorted(range(n), key=lambda i: (len(images[i]), -da[i], i))
    perm = {}
    signs = {}

    def visit(k, used):
        if k == n:
            return tuple(perm[i] for i in range(n)), tuple(signs[i] for i in range(n))
        i = order[k]
        for j in images[i]:
            if used >> j & 1:
                continue
            sign = 0
            for r, t in perm.items():
                if bool(a[i][r]) != bool(b[j][t]):
                    break
                if a[i][r]:
                    v = a[i][r]*b[j][t]*scale*signs[r]
                    if sign and v != sign:
                        break
                    sign = v
            else:
                perm[i] = j
                for s in ((sign,) if sign else (1, -1) if k and da[i] else (1,)):
                    signs[i] = s
                    witness = visit(k+1, used | (1 << j))
                    if witness is not None:
                        return witness
                del perm[i]
        return None

    return visit(0, 0)


def matches(a, b, scale):
    w = switches(a, b, scale)
    if w is None:
        return False
    perm, signs = w
    if set(perm) != set(range(len(a))) or not set(signs) <= {-1, 1} or any(
        b[perm[i]][perm[j]] != a[i][j]*signs[i]*signs[j]*scale for i, j in pairs(len(a))
    ):
        raise AssertionError("incorrect orbit witness")
    return True


@lru_cache(None)
def spin(n, i):
    return sum(1 << x for x in range(1 << n) if (x >> i) & 1)


def add(p, m, a, b):
    """Add two ternary vectors represented by disjoint positive and negative masks."""
    return ((p & ~(a | b)) | (a & ~(p | m)) | (m & b),
            (m & ~(a | b)) | (b & ~(p | m)) | (p & a))


def evaluate(n, q):
    p = m = 0
    full = (1 << (1 << n))-1
    for v, (i, j) in zip(q, ((0, 0),)+pairs(n), strict=True):
        if v:
            a = spin(n, i) ^ spin(n, j) ^ (full if v == 1 else 0)
            p, m = add(p, m, a, full ^ a)
    return p, m


@lru_cache(None)
def linear(n):
    full = (1 << (1 << n))-1
    rows = []
    for u in product((0, -1, 1), repeat=n):
        p = m = 0
        for j, v in enumerate(u):
            if v:
                a = spin(n, j) ^ (full if v == 1 else 0)
                p, m = add(p, m, a, full ^ a)
        rows.append((u, p, m))
    return rows


def extend(n, q):
    """Extend every possible choice of the contracted vertex."""
    a = matrix(n, q)
    p, m = evaluate(n, q)
    limit = (3 << (n+1)) // 8 - (p | m).bit_count()
    for i in range(n):
        mask = spin(n, i)
        for u, plus, minus in linear(n):
            change = (plus | minus) & mask
            l, r = add(p, m, plus ^ change, minus ^ change)
            if (l | r).bit_count() > limit:
                continue
            child = [residue(q[0]-u[i])]
            for j, k in pairs(n+1):
                child.append(u[j] if k == n else residue(
                    a[j][k] - (u[j] if k == i else u[k] if j == i else 0)))
            yield tuple(child), (l | r).bit_count() + (p | m).bit_count()


def next_level(n, parents, check=None):
    seen = defaultdict(list)
    for q in parents:
        for t, w in extend(n, q):
            if check is not None:
                check(n+1, t, w)
            a = matrix(n+1, t)
            key = w, abs(t[0]), tuple(sorted(degree_sequence(a)))
            if any(matches(a, b, s) for b, c in seen[key] for s in (1, -1) if s*t[0] == c):
                continue
            seen[key].append((a, t[0]))
            yield t
