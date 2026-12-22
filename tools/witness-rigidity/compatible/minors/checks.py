"""Check the local minor condition for all quadratic maps on three trits.

Run with assertions enabled. All arithmetic affecting a comparison is integral
or rational. Matrices act on row vectors, so the Jacobian here is the transpose
of the matrix in the Lean theorem.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path

import numpy as np


WORST = run_path(str(Path(__file__).resolve().parents[1] / "tensor/checks.py"))["worst"]
F = range(3)
X = np.array(list(product(F, repeat=3)), dtype=np.int64)
LINEAR = np.array(list(product(F, repeat=9)), dtype=np.int64).reshape(-1, 3, 3)
AXES = [9, 3, 1]
assert np.array_equal(X[AXES], np.eye(3, dtype=np.int64))


def monomials(x):
    a, b, c = x.T
    return np.array([a*a, b*b, c*c, a*b, a*c, b*c]).T % 3


MON = monomials(X)


def reduce_rows(a):
    """Reduced row echelon form over the ternary field, omitting zero rows."""
    a = a % 3
    r = 0
    for j in range(a.shape[1]):
        choices = np.flatnonzero(a[r:, j])
        if not len(choices):
            continue
        i = r + choices[0]
        a[[r, i]] = a[[i, r]]
        row = a[r]*a[r, j] % 3
        a = (a - a[:, j, None]*row) % 3
        a[r] = row
        r += 1
    return a[:r]


def key(a):
    return tuple(map(int, a.flatten()))


def spaces(k):
    for pivots in combinations(range(6), k):
        free = [(i, j) for i in range(k) for j in range(pivots[i]+1, 6)
                if j not in pivots]
        a = np.eye(6, dtype=np.int64)[list(pivots)]
        for values in product(F, repeat=len(free)):
            for (i, j), v in zip(free, values):
                a[i, j] = v
            yield key(a)


def change_of_variables(g):
    """Recover the action on the six quadratic monomials by polarization."""
    y = monomials(X @ g)
    b = np.array([y[9], y[3], y[1], y[12]-y[9]-y[3],
                  y[10]-y[9]-y[1], y[4]-y[3]-y[1]]) % 3
    assert len(reduce_rows(g)) == 3 and np.array_equal(MON @ b % 3, y)
    return b


def representatives(k):
    # Cover by invertible moves. We do not need a group generation theorem.
    moves = [change_of_variables(np.array(g, dtype=np.int64)) for g in (
        [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
        [[1, 1, 0], [0, 1, 0], [0, 0, 1]],
        [[2, 0, 0], [0, 1, 0], [0, 0, 1]])]
    unseen = set(spaces(k))
    assert len(unseen) == (1, 364, 11011, 33880)[k]
    while unseen:
        first = min(unseen)
        unseen.remove(first)
        reached, pending = {first}, [first]
        while pending:
            a = np.array(pending.pop(), dtype=np.int64).reshape(k, 6)
            for m in moves:
                dest = key(reduce_rows(a @ m.T))
                if dest in reached:
                    continue
                unseen.remove(dest)
                reached.add(dest)
                pending.append(dest)
        yield np.array(first, dtype=np.int64).reshape(k, 6), len(reached)


def polar(q):
    """Table H(t) of the differential of the quadratic part at each t."""
    j = np.stack([(q[(X+t) % 3 @ [9, 3, 1]] - q - q[b]) % 3
                  for b, t in enumerate(X)])
    assert np.array_equal((X @ j[:, AXES, :]) % 3, j)
    return j[:, AXES, :]


def cof(a):
    return np.cross(np.roll(a, -1, axis=-2), np.roll(a, -2, axis=-2)) % 3


def det(a):
    return (cof(a)[..., 0, :]*a[..., 0, :]).sum(axis=-1) % 3


def degrees(h):
    """Total degrees of the nonzero determinants det(L+H(t))."""
    deg = np.where(det(LINEAR), 0, -1)
    linear = cof(LINEAR).reshape(-1, 9) @ h.reshape(-1, 9).T % 3
    quadratic = LINEAR.reshape(-1, 9) @ cof(h).reshape(-1, 9).T % 3
    cubic = det(h)
    deg[linear.any(axis=1)] = 1
    deg[quadratic.any(axis=1)] = 2
    if cubic.any():
        deg[:] = 3
    return deg


def lowest(linear, h, size):
    """Least formal degree of a nonzero combination of size-one or -two minors."""
    if size == 1:
        constant = linear
        first = h[AXES]
        second = np.empty((0, 9), dtype=np.int64)
    else:
        constant = cof(linear)
        second = cof(h)
        first = (cof(linear+h[AXES]) - constant - second[AXES]) % 3
    a = reduce_rows(second.reshape(-1, 9))
    b = reduce_rows(np.vstack([a, first.reshape(3, 9)]))
    c = reduce_rows(np.vstack([b, constant.reshape(1, 9)]))
    if len(c) > len(b):
        return 0
    if len(b) > len(a):
        return 1
    return 2 if len(a) else -1


@lru_cache(maxsize=None)
def capacity(profile):
    # Sufficient constant against arbitrary arrays of multiplicities.
    return WORST(profile)[0]


def check(q):
    h = polar(q)
    labels = ((X @ LINEAR + q) % 3) @ [1, 3, 9]
    offsets = np.arange(len(LINEAR))[:, None]*27
    sizes = np.bincount((labels+offsets).flatten(), minlength=len(LINEAR)*27).reshape(-1, 27)
    assert (sizes.sum(axis=1) == 27).all()
    profiles, indices = np.unique(np.sort(sizes, axis=1), axis=0, return_inverse=True)
    values = [capacity(tuple(int(n) for n in p if n)) for p in profiles]
    # Compare exact integer multiples of each lower bound after clearing denominators.
    den = prod(set(a.denominator for a in values))
    assert den*27 < 2**61
    score = np.array([int(a*den) for a in values], dtype=np.int64)[indices.reshape(-1)]
    assert all(Fraction(int(a*den), den) == a for a in values)
    # When all three coordinates are independent squares, the product theorem
    # supplies eight even if the order relaxation gives less.
    split = np.zeros(len(LINEAR), dtype=bool)
    if np.array_equal(q, X**2 % 3):
        split = ((LINEAR * (1-np.eye(3, dtype=np.int64))) == 0).all(axis=(1, 2))
        score[split] = np.maximum(8*den, score[split])
    deg = degrees(h)
    for s in range(4):
        assert np.all(score[deg == s] >= den*3**(3-s)*2**s)
    for size in (1, 2):
        for i in np.flatnonzero(score < den*3**size):
            s = lowest(LINEAR[i], h, size)
            assert s == -1 or score[i] >= den*3**(size-s)*2**s
    assert np.all(score >= den)
    return Counter(map(int, deg)), int(split.sum())


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this verifier")
    total = exceptional = 0
    for k in range(4):
        counts, groups, dims = Counter(), 0, 0
        for a, orbit in representatives(k):
            q = np.zeros_like(X)
            q[:, :k] = MON @ a.T % 3
            histogram, split = check(q)
            counts.update(histogram)
            groups += 1
            dims += orbit
            exceptional += split
        assert sum(counts.values()) == groups * 3**9
        # Count surjections from three output functionals onto the fixed row space.
        total += dims * prod(27 - 3**j for j in range(k)) * 3**9
        print(k, dims, groups, *(counts[s] for s in (-1, 0, 1, 2, 3)), flush=True)
    assert total == 3**27 and exceptional == 27
    print("covered", total, "split", exceptional, "profiles", capacity.cache_info().currsize)


if __name__ == "__main__":
    main()
