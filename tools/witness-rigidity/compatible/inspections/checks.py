"""Exact controls for agreeing projections and inspecting paired readings."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product


def drop(x, i):
    return x[:i] + x[i+1:]


def proper(law):
    return tuple(tuple(sorted(Counter(drop(x, i) for x in law).items()))
                 for i in range(len(law[0])))


def binary():
    checked = 0
    for k in range(1, 4):
        axis = list(product(range(2), repeat=k))
        for size in range(1, 7):
            groups = defaultdict(list)
            for law in combinations_with_replacement(axis, size):
                groups[proper(law)].append(law)
            for group in groups.values():
                for x, y in combinations(group, 2):
                    p, q = Counter(x), Counter(y)
                    assert min(len(p), len(q)) >= 2**(k-1)
                    d = p[axis[0]] - q[axis[0]]
                    assert d and all(p[a]-q[a] == d*(-1)**sum(a) for a in axis)
                    assert sum((p-q).values()) == abs(d)*2**(k-1)
                    checked += 1
    return checked


def compare(x, y, mix):
    # A mixture of plans. For each coordinate, first remove common
    # copies, then match the remaining copies within the same projection.
    p, q = Counter(x), Counter(y)
    assert proper(x) == proper(y) and len(x) == len(y)
    k = len(mix)
    assert sum(mix) == 1
    plan = Counter({(a, a): Q(c, len(x)) for a, c in (p & q).items()})
    for i, t in enumerate(mix):
        def order(a):
            return drop(a, i)
        for a, b in zip(sorted((p-q).elements(), key=order),
                        sorted((q-p).elements(), key=order), strict=True):
            assert drop(a, i) == drop(b, i) and a != b
            plan[a, b] += t/len(x)
    assert all(sum(v for (a, _), v in plan.items() if a == c) == Q(n, len(x))
               for c, n in p.items())
    assert all(sum(v for (_, b), v in plan.items() if b == c) == Q(n, len(y))
               for c, n in q.items())
    # Row identities check every selection Q(x) without enumerating
    # their Cartesian product. Selection depends only on the left input.
    count = 0
    for r in range(k+1):
        for s in combinations(range(k), r):
            for c in p:
                value = sum(v for (a, b), v in plan.items()
                            if a == c and any(a[i] != b[i] for i in s))
                assert value == Q((p-q)[c], len(x))*sum(mix[i] for i in s)
                count += 1
    return count


def controls():
    checked = 0
    for n in (2, 3):
        for k in range(2, 5):
            worlds = list(product(range(n), repeat=k))
            left = [x for x in worlds if sum(x) % n == 0]
            right = [x for x in worlds if sum(x) % n == 1]
            extras = [worlds[0]] * 3 + worlds[-3:]
            for both in ([], extras):
                for w in ([Q(1, k)]*k, [Q(2*i+2, k*(k+1)) for i in range(k)]):
                    checked += compare(left+both, right+both, w)
    return checked


def over_permutations():
    # The lower bound is an average over fixed inspections, so it
    # survives randomized mixtures of these uniform bijective plans.
    k = 3
    x = list(product(range(2), repeat=k))
    p = [a for a in x if sum(a) % 2 == 0]
    q = [a for a in x if sum(a) % 2 == 1]
    count = 0
    for z in permutations(q):
        for r in range(k+1):
            values = [Q(sum(any(a[i] != b[i] for i in s) for a, b in zip(p, z)),
                        len(p)) for s in combinations(range(k), r)]
            assert sum(values) / len(values) >= Q(r, k)
            count += 1
    return count


if __name__ == "__main__":
    print(binary(), "binary population pairs with all deletions equal")
    print(controls(), "conditional row identities")
    print(over_permutations(), "fixed inspection averages")
