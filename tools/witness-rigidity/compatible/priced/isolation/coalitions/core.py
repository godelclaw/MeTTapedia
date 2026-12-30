"""Direct coalitions, defect accounting and separating examples."""
from itertools import combinations


def profile(n, rows, i, limit=None):
    k = max(map(len, rows))
    local = [r for r in rows if i in r]
    d = len(local)
    assert {i} not in local
    labels = [x for x in range(n) if x != i]
    masks = [sum(1 << j for j, r in enumerate(local) if x in r) for x in labels]
    assert all(masks)
    multi = [x for x in masks if x.bit_count() > 1]
    defect = (k - 1)*d - (n - 1)
    assert len(multi) <= defect
    assert union_size(multi) <= 2*defect
    values = []
    for t in range(1 + (min(limit, n-1) if limit is not None else n-1)):
        exact = d - max(map(union_size, combinations(masks, t)))
        predicted = min(max(d - union_size(sub) - t + l, 0)
                        for l in range(min(t, len(multi)) + 1)
                        for sub in combinations(multi, l))
        assert exact == predicted
        values.append(exact)
    if limit is None:
        tau = values.index(0)
        assert d - tau <= defect
        assert all(values[t] == max(tau - t, 0) for t in range(d - tau, n))
    return values, sorted(x.bit_count() for x in masks)


def union_size(masks):
    hit = 0
    for x in masks:
        hit |= x
    return hit.bit_count()


def census():
    total = checks = 0
    for n in range(2, 5):
        allowed = [set(j for j in range(n) if row & (1 << j)) for row in range(1 << n)]
        for m in range(1, len(allowed)+1):
            for rows in combinations(allowed, m):
                if not all(any({x, y} <= r for r in rows)
                           for x, y in combinations(range(n), 2)):
                    continue
                total += 1
                for i in range(n):
                    if {i} not in rows:
                        profile(n, rows, i)
                        checks += 1
    print(total, "families,", checks, "complete profiles")


def switched(bits, edges):
    n = 2**bits - 1
    triples = {tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, n+1), 2)}
    removed = {(1, 2, 3), (1, 4, 5), (1, 6, 7)}
    assert removed <= triples
    # Number the six neighbors so the removed matching is 15, 23, 46.
    f = [1, 2, 4, 5, 6, 3, 7]
    added = {(1, f[x], f[y]) for x, y in edges}
    assert not any(tuple(sorted(t)) in triples for t in added)
    rows = (triples - removed) | {r[1:] for r in removed} | added
    assert len(rows) == n*(n-1)//6 + 4
    rows = [{x-1 for x in row} for row in rows]
    pairs = {p for row in rows for p in combinations(sorted(row), 2)}
    assert len(pairs) == n*(n-1)//2
    return profile(n, rows, 0, 2)


if __name__ == "__main__":
    census()
    for b in range(3, 9):
        x, a = switched(b, [(1, 3), (1, 4), (2, 5), (2, 6)])
        y, c = switched(b, [(1, 2), (1, 3), (2, 4), (5, 6)])
        assert a == c and x[:2] == y[:2] and x[2] + 1 == y[2]
        print(2**b - 1, "columns, first three budgets", x, y)
    # A singleton through the target cannot be masked even by all other labels.
    n = 7
    rows = [set(p) for p in combinations(range(n), 2)] + [{0}]
    local = [r for r in rows if 0 in r]
    assert len(local) == n
    assert sum(not r.intersection(range(1, n)) for r in local) == 1
    assert all(sum(x in r for r in local) == 1 for x in range(1, n))
    assert len(local) - n == 0  # extending the formula to t = n would lose the singleton
