"""Direct enumeration of quotas and packing obstructions in small systems."""

from itertools import product
from functools import reduce
from operator import and_, or_


def bits(m):
    return [1 << i for i in range(m)]


def masks(n):
    return range(1 << n)


def supported(adj, starts, A):
    seen = starts & A
    while True:
        new = seen
        for i, row in enumerate(adj):
            if (seen >> i) & 1:
                new |= row & A
        if new == seen:
            return seen
        seen = new


def capacities(k, m):
    return [c for c in product(range(m + 1), repeat=k) if sum(c) == m]


def supplies(src, adj):
    n = len(adj)
    all_points = (1 << n) - 1
    for J in range(1, 1 << len(src)):
        starts = reduce(or_, (s for i, s in enumerate(src) if (J >> i) & 1))
        pools = [
            D | supported(adj, starts, all_points ^ D)
            for D in masks(n)
            if D.bit_count() < J.bit_count()
        ]
        yield J, min(p.bit_count() for p in pools), reduce(and_, pools).bit_count()


def check_graphs(k, m):
    targets = capacities(k, m)
    totals = [0] * 3
    E = [(i, j) for i in range(k + m) for j in range(m) if i != k + j]
    for g in masks(len(E)):
        rows = [0] * (k + m)
        for t, (i, j) in enumerate(E):
            if g & (1 << t):
                rows[i] |= 1 << j
        src, adj = rows[:k], rows[k:]
        tests = list(supplies(src, adj))
        # Count every allocation of vertices, independently of cuts.
        possible = set()
        for owners in product(range(k), repeat=m):
            P = [0] * k
            for x, i in enumerate(owners):
                P[i] |= 1 << x
            if all(supported(adj, a, S) == S for a, S in zip(src, P)):
                possible.add(tuple(S.bit_count() for S in P))
        for c in targets:
            variable = fixed = True
            for J, a, b in tests:
                need = sum(v for i, v in enumerate(c) if J >> i & 1)
                variable &= need <= a
                fixed &= need <= b
            assert fixed <= variable <= (c in possible)
            totals[0] += fixed
            totals[1] += variable
            totals[2] += c in possible
    print(k, m, (1 << len(E)) * len(targets), "fixed,variable,attainable", totals)


def families(m):
    # The root is implicit in each set, including mask zero.
    for pattern in range(1, 1 << (1 << m), 2):
        F = [S for S in masks(m) if (pattern >> S) & 1]
        if all(
            any((T & ~S) & a and (S | a) in F for a in bits(m))
            for S, T in product(F, repeat=2)
            if T & ~S
        ):
            yield F


def local(F, G, m):
    # Minimal supply over all prefixes that are strictly below target.
    # An inactive root may have no allocation. Active sets contain the
    # implicit root, so a gateway count of one already suffices for one.
    rows = []
    for S, T in product([None] + F, [None] + G):
        if (S or 0) & (T or 0) or (S is None and T is None):
            continue
        P = (S or 0) | (T or 0)
        live = sum(
            1
            for a in bits(m)
            if not P & a
            and ((S is not None and (S | a) in F) or (T is not None and (T | a) in G))
        )
        if live < (S is not None) + (T is not None):
            rows.append((S, T, P.bit_count() + live))
    return rows


def assess(F, G, m):
    rows = local(F, G, m)
    attainable = {(S.bit_count(), T.bit_count()) for S in F for T in G if not (S & T)}
    good = 0
    for a in range(m + 1):
        for b in range(m + 1 - a):
            if all(
                (S is not None and S.bit_count() >= a)
                or (T is not None and T.bit_count() >= b)
                or ((a if S is not None else 0) + (b if T is not None else 0) <= n)
                for S, T, n in rows
            ):
                assert (a, b) in attainable
                good += 1
    return good, len(attainable)


def prerequisites():
    Fs = list(families(3))
    pairs = [assess(F, G, 3) for F, G in product(Fs, repeat=2)]
    print(len(Fs), "families", len(pairs), "pairs", tuple(map(sum, zip(*pairs))))
    for m in (3, 4):
        # The last vertex needs two of the m earlier vertices in the same part.
        F = [S for S in masks(m + 1) if S < 1 << m or S.bit_count() >= 3]
        count = assess(F, F, m + 1)
        print(m, "keys", count)
        assert count == ((14, 14) if m == 3 else (21, 21))


def twins(m):
    src = [3, 3, ((1 << (2 * m)) - 1) << 2]
    adj = [((1 << m) - 1) << 2, ((1 << m) - 1) << (m + 2)] + [0] * (2 * m)
    records = {J: (a, b) for J, a, b in supplies(src, adj)}
    assert records[3] == (m + 2, 2)
    for J, (a, b) in records.items():
        assert sum(x for i, x in enumerate((1, m + 1, m)) if J >> i & 1) <= a


if __name__ == "__main__":
    prerequisites()
    for m in range(1, 7):
        twins(m)
    check_graphs(2, 3)
    check_graphs(3, 3)
