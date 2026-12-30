"""Incidence checks, cyclic schedules and direct coverage of every pair."""
from itertools import product, combinations


def check(p, h):
    triples = list(product(range(p), range(p), range(h+1)))
    groups = list(product(range(p), repeat=2))
    universe = set(triples)
    cap = p*(h+1)
    rows = {frozenset((x, (a*x + b) % p, t)
                      for x in range(p) for t in range(h+1))
            for a, b in groups}
    rows.update(frozenset((x, y, t) for y in range(p) for t in range(j, h+1))
                for x in range(p) for j in range(h+1))
    assert len(rows) == p*p+p*(h+1)
    assert max(map(len, rows)) <= cap
    cols = {v: {j for j, s in enumerate(rows) if v in s} for v in triples}
    defects = set()
    for x, y in combinations(triples, 2):
        a, b = cols[x], cols[y]
        assert a != b and a & b and len(a | b) < len(rows)
        if a < b:
            defects.add((x, y))
        if b < a:
            defects.add((y, x))
    assert defects == {(x, y) for x, y in combinations(triples, 2) if x[:2] == y[:2]}
    obliged = {x for x, y in defects}
    r = (len(obliged)+cap-1)//cap
    assert (r-1)*(h+1) < p*h <= r*(h+1)
    allocation = [frozenset(sorted(obliged)[j::r]) for j in range(r)]
    assert max(map(len, allocation)) <= cap
    assert len(rows.union(allocation)) == len(rows) + r
    for j, s in enumerate(allocation, start=len(rows)):
        assert s <= universe
        for v in s:
            cols[v].add(j)
    for x, y in combinations(triples, 2):
        a, b = cols[x], cols[y]
        assert a & b and a-b and b-a and len(a | b) < len(rows)+r
    return len(triples)*(len(triples)-1)//2, len(defects), r


if __name__ == "__main__":
    total = deficit = cost = 0
    for order in (3, 5, 7, 11):
        for height in range(1, order):
            a, b, c = check(order, height)
            total += a
            deficit += b
            cost += c
    print(total, deficit, cost)
