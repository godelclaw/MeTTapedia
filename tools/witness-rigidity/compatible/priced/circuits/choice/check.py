"""Exhaustive selector tests. An increasing edge charges one for any output drop."""

from collections import Counter
from itertools import permutations, product


def subsets(n):
    return range(1 << n)


def below(a, b):
    return a & b == a


def drops(values):
    score = [0] * len(values)
    for x, v in enumerate(values):
        for i in range(x.bit_length()):
            if x >> i & 1:
                y = x ^ (1 << i)
                score[x] = max(score[x], score[y] + (not below(values[y], v)))
    return score[-1]


def best(menus):
    return min(drops([1 << a for a in selector]) for selector in product(*menus))


def chain_best(menus):
    # Costs on a single chain where the choices can depend on the chain.
    seen = {i: 0 for i in menus[0]}
    for menu in menus[1:]:
        seen = {i: min(cost + (i != j) for j, cost in seen.items()) for i in menu}
    return min(seen.values())


def convex(sets):
    return all(
        y in sets
        for x, z in product(sets, repeat=2)
        for y in range(x, z + 1)
        if below(x, y) and below(y, z)
    )


def square():
    cases = wrong = 0
    bounds = {}
    for q in (2, 3, 4):
        hist = Counter()
        for labels in product(range(16), repeat=q):
            options = [
                tuple(w for w, h in enumerate(labels) if h >> x & 1) for x in subsets(2)
            ]
            if not all(options):
                continue
            cases += 1
            single = all(convex([x for x in subsets(2) if h >> x & 1]) for h in labels)
            table = [
                int((code.bit_count() == 1) and (code.bit_length() - 1 in menu))
                for code in subsets(q)
                for menu in options
            ]
            assert (drops(table) <= 1) == single
            if single:
                opt = best(options)
                assert opt <= min(2, 1 if q == 2 else 2 * q - 4)
                hist[opt] += 1
            else:
                wrong += 1
        bounds[q] = dict(sorted(hist.items()))
    print("square covers, rejected by one-NOT test, optima", cases, wrong, bounds)


def family(a, b):
    m = max(a, b)
    menus = []
    for x in subsets(a + b):
        u, v = x % (1 << a), x >> a
        if not x:
            menu = [m]
        elif x + 1 == 1 << (a + b):
            menu = [m + 1]
        else:
            menu = [
                j
                for j in range(m)
                if (u >> (j % a) & 1 or v) and (u + 1 != 1 << a or not v >> (j % b) & 1)
            ]
        assert menu
        menus.append(menu)
    return menus


def checks():
    chains = 0
    for a, b in product(range(1, 4), repeat=2):
        menus = family(a, b)
        assert all(
            convex([i for i, M in enumerate(menus) if j in M])
            for j in range(max(a, b) + 2)
        )
        if a + b <= 4 and max(a, b) <= 2:
            assert best(menus) == a + b
        for perm in permutations(range(a + b)):
            chain = [menus[0]]
            pos = 0
            for i in perm:
                pos |= 1 << i
                chain.append(menus[pos])
            assert chain_best(chain) <= 3
            chains += 1
    choices = Counter(drops([1 << j for j in f]) for f in product(*family(2, 2)))
    assert set(choices) == {4}
    print("maximal chains, four-bit selector costs", chains, choices)
    # A comparable answer code can lower the cost of selection.
    assert drops([1, 2, 2, 4]) == 2 and drops([0, 1, 1, 3]) == 0
    # Without a rejecting extension, an accepted set can have a hole on a chain.
    assert drops([1, 0, 0, 1]) == 1 and not convex([0, 3])


if __name__ == "__main__":
    square()
    checks()
