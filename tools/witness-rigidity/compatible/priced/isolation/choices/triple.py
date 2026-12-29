"""Independently minimize over all valid masks and count the optimizers."""
from collections import Counter
from itertools import product
from math import prod

from pair import LABELS, OPTIONS, ROWS

WORDS = list(product(LABELS, repeat=3))
TESTS = [(i, j) for i, x in enumerate(WORDS) for j, y in enumerate(WORDS)
         if i < j and all(a != b for a, b in zip(x, y))]
LOOK = [[(bits >> (3*i+j)) & 1 for i, j in product(LABELS, repeat=2)]
        for bits in range(512)]
CAP = 999


def varying_rows(m):
    return sum(1 << i for i in LABELS if len(set(m[3*i:3*i+3])) > 1)


def varying_cols(m):
    return sum(1 << i for i in LABELS if len(set(m[i::3])) > 1)


def candidates():
    # m[i] chooses the list given the next two labels in cyclic order.
    # In each two-site slice at most one site's choice may vary.
    rows = list(map(varying_rows, LOOK))
    cols = list(map(varying_cols, LOOK))
    choices = range(len(LOOK))
    buckets = {(a, b): [k for k in choices if not (a & rows[k] or cols[k] & b)]
               for a, b in product(range(8), repeat=2)}
    for i, j in product(choices, repeat=2):
        if not (cols[i] & rows[j]):
            for k in buckets[cols[j], rows[i]]:
                yield i, j, k


def policies():
    return [[(m[3*x[(i+1) % 3]+x[(i+2) % 3]] << i) for x in WORDS]
            for i in range(3) for m in LOOK]


def cyclic(x, direction):
    return sum(1 << i for i in range(3)
               if x[(i+direction) % 3] != 2 or x[(i-direction) % 3] == 2)


def bellman(p, n):
    if n == 0:
        return max(0, p-CAP)
    return min(sum(bellman(p*v, n-1) for v in m) for m in OPTIONS)


def direct(policy):
    counts = Counter()
    for rows in product(ROWS, repeat=3):
        hits = [x for x, sel in zip(WORDS, policy)
                if all(row[(sel >> i) & 1] == x[i] for i, row in enumerate(rows))]
        assert len(hits) == 1
        counts[hits[0]] += 1
    assert Counter(counts.values()) == {216: 8, 270: 6, 1080: 12, 3375: 1}
    return sum(max(0, c-CAP) for c in counts.values())


def certificate():
    values = (3, 12, 6, 15)
    u, v = (0, 1, 0, 2), (0, 1, 1, 0)
    for t in (values, u, v):
        assert t[0]+2*t[1] == 2*t[2]+t[3]
    for i, j, k in product(range(4), repeat=3):
        score = 88*u[i]*u[j]*u[k]
        for x, y, z in ((i, j, k), (j, k, i), (k, i, j)):
            score += 24*v[x]*u[y]*u[z]-12*v[x]*v[y]*u[z]
        assert 27*score <= 8*max(0, values[i]*values[j]*values[k]-CAP)
    return 27*(88+3*24-3*12)


def test():
    costs = [[max(0, prod(OPTIONS[(sel >> i) & 1][x[i]] for i in range(3))-CAP)
              for sel in range(8)] for x in WORDS]
    rules = policies()
    best, winners, count, valid = 27**3, [], 0, 0
    for i, j, k in candidates():
        count += 1
        policy = tuple(a | b | c for a, b, c in zip(rules[i], rules[512+j], rules[1024+k]))
        if any(policy[u] ^ policy[v] == 7 for u, v in TESTS):
            continue
        valid += 1
        loss = sum(row[sel] for row, sel in zip(costs, policy))
        if loss < best:
            best, winners = loss, []
        if loss == best:
            winners.append(policy)
    assert (count, valid, len(winners)) == (155384, 154952, 2)
    assert set(winners) == {tuple(cyclic(x, d) for x in WORDS) for d in (-1, 1)}
    assert best == certificate() == 3348 and bellman(1, 3) == 3402
    for policy in winners:
        assert direct(policy) == best
    print(count, "pass slices,", valid, "valid,", len(winners), "optimal")
    print(best, "simultaneous,", bellman(1, 3), "sequential")


if __name__ == "__main__":
    test()
