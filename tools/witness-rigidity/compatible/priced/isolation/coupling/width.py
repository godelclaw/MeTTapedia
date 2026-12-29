"""Exhaust small orders and match actual slots by augmenting paths."""
from itertools import combinations, combinations_with_replacement, product
from math import comb


def subsets(u):
    for k in range(len(u) + 1):
        yield from combinations(u, k)


def matched(d, s, cap, le):
    taken = {}

    def add(i, seen):
        for j, y in enumerate(s):
            if (d[i], y) not in le:
                continue
            for t in range(cap[y]):
                slot = j, t
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in taken or add(taken[slot], seen):
                    taken[slot] = i
                    return True
        return False

    return all(add(i, set()) for i in range(len(d)))


def passes(d, s, le, u):
    return all(sum((t, a) in le for a in d) <= sum((t, b) in le for b in s) for t in u)


def orders(u):
    for extra in subsets(tuple(combinations(u[1:], 2))):
        le = set(extra) | {(i, i) for i in u} | {(0, i) for i in u}
        if any((a, c) not in le for a, b in le for j, c in le if b == j):
            continue
        meet = {}
        for a, b in product(u, repeat=2):
            below = [x for x in u if (x, a) in le and (x, b) in le]
            if all((x, max(below)) in le for x in below):
                meet[a, b] = max(below)
        if len(meet) == len(u)**2:
            yield le, meet


def check():
    orders_seen = instances = failures = sharp = 0
    for n in range(1, 6):
        u = tuple(range(n))
        for le, meet in orders(u):
            orders_seen += 1
            single = [1]*n
            for rest in subsets(u[1:]):
                allowed = (0,) + rest
                chains = [a for a in subsets(allowed)
                          if all((x, y) not in le for x, y in combinations(a, 2))]
                worst = [max((a for a in chains if all((x, y) in le for x in a)), key=len)
                         for y in u]
                cap = list(map(len, worst))
                for y, a in enumerate(worst):
                    # Only one unordered copy per pair is needed here.
                    s = [y] + [meet[pair] for pair in combinations(a, 2)]
                    d = a + (0,)*(len(s)-len(a))
                    assert passes(d, s, le, u)
                    assert matched(d, s, cap, le)
                    lower = cap.copy()
                    lower[y] -= 1
                    assert not matched(d, s, lower, le)
                    sharp += 1
                for d in combinations_with_replacement(allowed, 3):
                    for s in combinations_with_replacement(u, 3):
                        if not passes(d, s, le, u):
                            continue
                        assert matched(d, s, cap, le)
                        failures += not matched(d, s, single, le)
                        instances += 1
    assert failures
    print(orders_seen, "orders,", instances, "passing pairs,",
          failures, "failures of single use,", sharp, "sharp prices")


def layer():
    for m in range(1, 7):
        u = tuple(range(1 << m))
        le = {(a, b) for a in u for b in u if a & b == a}
        a = [x for x in u if x.bit_count() == m//2]
        s = [u[-1]] + [x & y for x, y in combinations(a, 2)]
        d = a + [0]*(len(s)-len(a))
        assert passes(d, s, le, u)
        cap = [comb(x.bit_count(), x.bit_count()//2) for x in u]
        assert matched(d, s, cap, le)
        cap[-1] -= 1
        assert not matched(d, s, cap, le)
    print("verified all six middle layers")


if __name__ == "__main__":
    check()
    layer()
