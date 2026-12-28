"""Direct controls using budget vectors, protocols and all four-label pools."""

from itertools import product, permutations, combinations
from fractions import Fraction
from math import factorial


def subsets(items):
    return [frozenset(s) for j in range(len(items) + 1) for s in combinations(items, j)]


def valid(b, s):
    return sum(b[i] for i in s) >= len(s) * (len(s) - 1)


def record(p):
    return frozenset(frozenset(p[:k]) for k in range(2, len(p) + 1))


def prefixes(n):
    rows = {}
    for p in permutations(range(n)):
        b = [None] * n
        for j, i in enumerate(p):
            b[i] = 1 if j <= 1 else 2 * j
        levels = {
            s
            for s in subsets(p)
            if len(s) >= 2 and sum(b[i] for i in s) == len(s) * (len(s) - 1)
        }
        assert levels == record(p)
        rows.setdefault(tuple(b), set()).add(p)
    assert len(rows) * 2 == factorial(n)
    assert all(len(group) == 2 for group in rows.values())
    return list(rows)


def pool():
    orders = set(map(record, permutations(range(4))))
    opt = min(Fraction(2 ** len(set().union(*h)), len(h)) for h in subsets(orders) if h)
    for h in subsets(orders):
        assert len(h) * 2**3 <= 2 ** len(set().union(*h))
    assert opt == 2**3
    return len(orders), 2 ** len(orders)


def relations():
    n = 4
    xs = range(n)
    sets = [s for s in subsets(xs) if len(s) >= 2]
    masks = {s: 1 << i for i, s in enumerate(sets)}
    edges = list(permutations(xs, 2))
    ideals = []
    for rel in range(1 << len(edges)):
        ideals.append(
            sum(
                masks[s]
                for s in sets
                if not any(
                    j in s and i not in s and rel & (1 << k)
                    for k, (i, j) in enumerate(edges)
                )
            )
        )
    seen = [0] * len(ideals)
    count = 0
    for b in product(range(7), repeat=n):
        allowed = sum(1 << k for k, (i, j) in enumerate(edges) if b[i] <= b[j])
        vs = sum(masks[s] for s in sets if not valid(b, s))
        cuts = {frozenset(i for i in xs if b[i] <= t) for t in b}
        visible = sum(masks[s] for s in cuts if len(s) > 1)
        rel = allowed
        while True:
            assert not (visible & ~ideals[rel])
            assert bool(vs) == bool(vs & ideals[rel])
            seen[rel] |= visible
            count += 1
            if not rel:
                break
            rel = (rel - 1) & allowed
    assert ideals == seen
    return len(ideals), count


def loss(p):
    return sum(min(a, b) for i, a in enumerate(p) for j, b in enumerate(p) if i != j)


def cost(b, p):
    return sum(a * c for a, c in zip(b, p))


def split(n):
    prices = [p for p in product(range(4), repeat=n) if any(p)]
    witnesses = []
    for s in subsets(range(n)):
        if len(s) < 2:
            continue
        base = [len(s) - 1 if i in s else n * n + 1 for i in range(n)]
        miss = [
            p
            for p in prices
            if any(p[i] != (max(p) if i in s else 0) for i in range(n))
        ]
        high = max(Fraction(loss(p), cost(base, p)) for p in miss)
        assert high < 1
        b = tuple(c * (1 + high) / 2 for c in base)
        assert all(cost(b, p) >= loss(p) for p in miss)
        assert not valid(b, s)
        witnesses.append(b)
    return witnesses


def protocols():
    # Adaptive two-query deterministic trees over price bits on three requests.
    # Every feasible input follows the path with two affirmative answers.
    n = 3
    prices = [p for p in product(range(2), repeat=n) if any(p)]
    yes = (4, 4, 4)
    bad = split(n)
    table = {b: {p: loss(p) <= cost(b, p) for p in prices} for b in [yes] + bad}
    count = 0
    for p, q, r in product(prices, repeat=3):

        def leaf(b):
            hit = table[b][p]
            return 2 * int(hit) + int(table[b][q if hit else r])

        for labels in product([0, 1], repeat=4):
            good = labels[leaf(yes)]
            assert sum(good - labels[leaf(b)] for b in bad) <= 2
            count += 1
    # A finite mixture attaining the expectation at every feasible input.
    for a, b in product(range(6), repeat=2):
        if a + b > 5:
            continue
        reject, accept = Fraction(a, 5), Fraction(b, 5)
        full = 1 - reject - accept
        assert full + accept == 1 - reject
        assert full * len(bad) == (1 - reject - accept) * (2**n - n - 1)
        for t in bad:
            assert accept + full * int(all(table[t].values())) == accept
    return count


if __name__ == "__main__":
    print("order records, pools", pool())
    print("relations, admitted budgets", relations())
    print("missing rays", len(split(4)))
    print("adaptive binary protocols", protocols())
    print("positive boundary profiles", [len(prefixes(n)) for n in range(2, 8)])
