"""Finish the four-dimensional minor check using the cases.cpp stream.

Verify the integer prices a second way. For small prices test the spaces
of minors and find explicit triangular decompositions where necessary.
"""

import sys
from collections import Counter
from fractions import Fraction
from heapq import heapify, heapreplace
from itertools import combinations as choose
from itertools import product

import numpy as np

X = np.array(list(product(range(3), repeat=4)), dtype=np.int32)[:, ::-1]
M = (
    np.array(
        [X[:, i] * X[:, i] for i in range(4)]
        + [X[:, i] * X[:, j] for i in range(4) for j in range(i + 1, 4)]
    ).T
    % 3
)


def dec(A, d):
    return (A[..., None] // (3 ** np.arange(d, dtype=np.int32))) % 3


def calc(Q, L):
    y = (dec(Q, 10) @ M.T + dec(L, 4) @ X.T) % 3
    lab = np.array([1, 3, 9, 27]) @ y
    return np.bincount(
        (lab + 81 * np.arange(len(Q))[:, None]).flatten(), minlength=81 * len(Q)
    ).reshape(-1, 81)


def worst(sizes):
    """Minimum local return under the integral multiplicity sum constraint."""
    heap = [-Fraction(1, n) for n in sizes for _ in range(n)]
    heapify(heap)
    answers = []
    remaining = None
    while True:
        if remaining is None and heap[0] >= 3 * max(heap):
            remaining = 3
        answers.append(-sum(heap) * Fraction(3, 2) ** len(answers))
        if remaining is not None:
            remaining -= 1
            if remaining == 0:
                return min(answers), answers.index(min(answers))
        for _ in range(27):
            heapreplace(heap, heap[0] / 3)


def minors(A, j):
    if j == 1:
        return A.reshape(*A.shape[:-2], 16)
    if j == 2:
        a, b = np.array(list(choose(range(4), 2))).T
        return (
            A[..., a[:, None], a] * A[..., b[:, None], b]
            - A[..., a[:, None], b] * A[..., b[:, None], a]
        ).reshape(*A.shape[:-2], 36) % 3
    a, b, c = np.array(list(choose(range(4), 3))).T

    def t(i, j, k):
        return A[..., i[:, None], a] * (
            A[..., j[:, None], b] * A[..., k[:, None], c]
            - A[..., j[:, None], c] * A[..., k[:, None], b]
        )

    return ((t(a, b, c) + t(b, c, a) + t(c, a, b)) % 3).reshape(*A.shape[:-2], 16)


def rank(a):
    """Parallel elimination over F_3. Kill the pivot row after using it."""
    cols = np.arange(len(a))
    n = np.zeros(len(a), dtype=int)
    for i in range(a.shape[-1]):
        v = a[:, :, i]
        has = (v != 0).any(axis=1)
        n += has
        ind = (v != 0).argmax(axis=1)
        row = a[cols, ind]
        a = (a - v[:, :, None] * (row * row[:, i, None] % 3)[:, None, :]) % 3
    return n


def polar(q):
    m = dec(q, 10)
    Z = np.zeros((len(q), 4, 4, 4), dtype=np.int32)
    for (i, j), v in zip(
        [(i, i) for i in range(4)] + list(choose(range(4), 2)), m.transpose(2, 0, 1)
    ):
        Z[:, i, :, j] += v
        Z[:, j, :, i] += v
    return Z % 3


def lowest(Q, L, j):
    """Add rows of homogeneous coefficient data in descending degree order."""
    A = polar(Q)
    B = dec(L, 4)[:, None, :, :]
    H = (
        X[np.flatnonzero(np.arange(81) < (-X % 3) @ (3 ** np.arange(4)))]
        @ A.reshape(-1, 4, 16)
    ) % 3
    H = H.reshape(len(A), -1, 4, 4)
    d = [minors(B, j)]
    if j == 1:
        d.append(minors(A, 1))
    if j == 2:
        d += [(minors(B + A, 2) - d[0] - minors(A, 2)) % 3, minors(H, 2)]
    if j == 3:
        # Evaluate the quadratic component on axes and sums of two axes.
        t = (
            np.concatenate(
                [A, A[:, [0, 0, 0, 1, 1, 2]] + A[:, [1, 2, 3, 2, 3, 3]]], axis=1
            )
            % 3
        )
        d += [
            (minors(B - A, 3) - minors(B + A, 3) - minors(A, 3)) % 3,
            (-minors(B - t, 3) - minors(B + t, 3) - d[0]) % 3,
            minors(H, 3),
        ]
    result = np.full(len(A), -1)
    r = 0
    for s in reversed(range(j + 1)):
        z = rank(np.concatenate(d[s:], axis=1))
        result[z > r] = s
        r = z
    return result


def subspaces(k):
    for piv in choose(range(4), k):
        free = [(i, j) for i in range(k) for j in range(piv[i] + 1, 4) if j not in piv]
        for values in product(range(3), repeat=len(free)):
            a = np.eye(4, dtype=np.int32)[list(piv)]
            for (i, j), v in zip(free, values):
                a[i, j] = v
            yield a


def split(a):
    """Find K with dim(LK + H(K,V)) at most dim K."""
    s = np.zeros(len(a), dtype=int)
    A = polar(a[:, 2:6])
    col = np.concatenate([A, dec(a[:, 6:], 4)[:, None]], axis=1).transpose(0, 1, 3, 2)
    for k in (1, 2, 3):
        for basis in subspaces(k):
            i = np.flatnonzero(s == 0)
            if not len(i):
                return s
            M = (basis @ col[i]) % 3
            s[i[rank(M.reshape(-1, 5 * k, 4)) <= k]] = k
    return s


def check_prices(records):
    seen = set()
    for b, *p in records:
        a = tuple(p)
        assert p == sorted(p) and sum(p) == 81 and min(p) > 0 and a not in seen
        seen.add(a)
        assert int(worst(p)[0]) == b
    print("verified prices", len(seen), flush=True)


def check_cases(records, small, top):
    prices = {tuple(p): b for b, *p in records}
    for a in (small, top):
        assert len(a) == len(np.unique(a, axis=0))
        assert np.all(a[:, 2:6] >= 0) and np.all(a[:, 2:6] < 3**10)
        assert np.all(a[:, 6:] >= 0) and np.all(a[:, 6:] < 81)
        for group in np.array_split(a, 1 + len(a) // 1024):
            sizes = calc(group[:, 2:6], group[:, 6:])
            for r, row in zip(group, sizes):
                assert prices[tuple(sorted(row[row > 0]))] == r[0]
    assert np.all(top[:, 5] > 0)
    s = split(top)
    assert np.all(s > 0)
    print("triangular splits", Counter(zip(top[:, 1].tolist(), s.tolist())), flush=True)
    for j in (3, 2, 1):
        a = small[small[:, 0] < 3**j]
        deg = np.concatenate(
            [
                lowest(c[:, 2:6], c[:, 6:], j)
                for c in np.array_split(a, 1 + len(a) // 1024)
            ]
        )
        cost = np.array([3 ** (j - i) * 2**i for i in range(j + 1)])
        failed = a[(deg >= 0) & (a[:, 0] < cost[deg])]
        print("size", j, "tested", len(a), "exceptions", len(failed), flush=True)
        if j == 3:
            assert failed.tolist() == [[7, -1, 163, 3, 39402, 0, 0, 0, 0, 0]]
            assert dec(failed[0, 2:5], 10).tolist() == [
                [1, 0, 0, 0, 2, 0, 0, 0, 0, 0],
                [0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
                [0, 0, 1, 1, 0, 0, 0, 0, 0, 2],
            ]
            assert deg[(deg >= 0) & (a[:, 0] < cost[deg])].tolist() == [3]
        else:
            assert not len(failed)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this verifier")
    rows = {"M": [], "D": [], "P": []}
    for line in sys.stdin:
        tag, *values = line.split()
        rows[tag].append(list(map(int, values)))
    assert [len(rows[t]) for t in ("M", "D", "P")] == [60506, 596, 44478]
    print("stream sizes", *(len(rows[t]) for t in ("M", "D", "P")), flush=True)
    check_cases(
        rows["P"],
        np.array(rows["M"], dtype=np.int32),
        np.array(rows["D"], dtype=np.int32),
    )
    check_prices(rows["P"])


if __name__ == "__main__":
    main()
