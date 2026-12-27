"""Direct checks of the repeated-read theorem on three-colour chains."""

from functools import cache
from itertools import permutations
from math import factorial


def words(k, n, t=(), m=0):
    """Covering sequences up to relabelling in order of first appearance."""
    if len(t) == n:
        if m == k:
            yield t
        return
    if n - len(t) < k - m:
        return
    for j in range(min(m + 1, k)):
        yield from words(k, n, t + (j,), max(m, j + 1))


@cache
def step(x, y, states, i):
    # A pulse set can forget letters or add the current read.
    # The set on at least one of the two sides must be constant.
    out = set()
    for r in states:
        z = r | (1 << i)
        s = z
        while True:
            if s & x in (0, x) or s & y in (0, y):
                out.add(s)
            if not s:
                break
            s = (s - 1) & z
    return frozenset(out)


def accepts(x, y, w):
    reached = frozenset({0})
    for i in w:
        reached = step(x, y, reached, i)
    return (x | y) in reached


def handoff(x, y, w):
    for l, r in [(x, y), (y, x)]:
        for j in range(1, len(w)):
            if not l or not r:
                continue
            if all(
                not (l >> i & 1) or i in w[:j] for i in range(l.bit_length())
            ) and all(not (r >> i & 1) or i in w[j:] for i in range(r.bit_length())):
                return l, j
    return None


def certificate(x, y, w):
    """Give each triangle a table of colours indexed only by one input side."""
    h = handoff(x, y, w)
    if h is None:
        l = x if (x >> w[0]) & 1 else y
        assert (x ^ y ^ l).bit_count() <= 1
    else:
        l, j = h
    r = x ^ y ^ l
    first = next(p for p, i in enumerate(w) if l >> i & 1)
    second = next(p for p, i in enumerate(w) if p >= j and r >> i & 1) if h else len(w)
    T, F, B = 0, 1, 2
    table = {}
    for z in range(x + y + 1):
        p = F if not z >> w[0] & 1 else T
        owner = x if x >> w[0] & 1 else y
        ok = True
        for t, i in enumerate(w[1:], 1):
            q = F if not z >> i & 1 else T
            if t == first:
                owner = l
                a, b, out = B, 1 - q, q
            elif t == second:
                owner = r
                if z & r:
                    a, b, out = B, 1 - q, q
                else:
                    a, b, out = F, B, T
            else:
                turn_on = (owner >> i & 1 and q == T) if t >= first else False
                if h is None and (r >> i) & 1 and not (z & l):
                    turn_on = True
                if turn_on:
                    a, b, out = B, F, T
                else:
                    a, b, out = 1 - p, B, p
            key = t, owner, z & owner
            assert table.setdefault(key, (a, b, out)) == (a, b, out)
            ok &= len({a, b, out}) == 3 and a != p and b != q and out != B
            p = out
        assert (ok and p == T) == bool(z)
    return x + y + 1


def pivot(k, w):
    return any(
        len({i for i in range(k) if w.index(i) <= t < len(w) - w[::-1].index(i)})
        >= k - 1
        for t in range(len(w))
    )


def counts(k):
    # Relative order of the singletons is fixed.
    # For one orientation the first letter floats on the left,
    # for the other the last letter floats on the right.
    return k * (k - 1) * (2 * k - 3) * factorial(k - 2) ** 2


def check(k):
    board = (1 << k) - 1
    n = k if k < 4 else 2 * k - 2
    hist = []
    interactions = assignments = 0
    for length in range(k, n + 2):
        found = 0
        for w in words(k, length):
            universal = True
            for x in range(1 << (k - 1)):
                y = board ^ x
                possible = accepts(x, y, w)
                assert possible == (
                    min(x.bit_count(), y.bit_count()) < 2
                    or handoff(x, y, w) is not None
                )
                if possible and length <= n:
                    assignments += certificate(x, y, w)
                universal &= possible
                interactions += 1
            if k >= 4:
                assert universal == pivot(k, w)
            if universal:
                found += 1
                assert length >= n
                if length == n and k >= 4:
                    assert sorted(w.count(i) for i in range(k)) == [1, 1] + [2] * (
                        k - 2
                    )
        hist.append(found * factorial(k))
    assert hist[-2] == (factorial(k) if k < 4 else counts(k))
    print(k, interactions, assignments, hist)


def main():
    for k in range(1, 6):
        check(k)
    total = 0
    for k in range(1, 9):
        board = (1 << k) - 1
        w = tuple(range(k)) + (tuple(range(k - 2)) if k >= 4 else ())
        for x in range(board + 1):
            total += certificate(x, board ^ x, w)
    print("Explicit assignment and split pairs", total)
    assert not accepts(5, 10, (0, 1, 2, 3))
    assert not accepts(5, 10, (0, 1, 2, 3, 3, 2))
    assert accepts(5, 10, (0, 1, 2, 3, 0, 1))
    # Equal multiplicities need not give equal feasibility.
    assert not all(accepts(x, 15 ^ x, (0, 0, 1, 1, 2, 3)) for x in range(8))
    # A price that depends on the order even for identical multiplicities.
    assert (
        len(
            {
                sum(i < j for i, j in zip(w, w[1:]))
                for w in permutations((0, 1, 2, 3, 0, 1))
                if pivot(4, w)
            }
        )
        > 1
    )


if __name__ == "__main__":
    main()
