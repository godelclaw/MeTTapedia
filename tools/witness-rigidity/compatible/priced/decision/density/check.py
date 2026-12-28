"""Cross-check finite decision menus by explicit orientations and integer arithmetic."""

from itertools import product, combinations
from math import lcm


def subsets(xs):
    return [frozenset(s) for k in range(len(xs) + 1) for s in combinations(xs, k)]


def connected(s, edges):
    if len(s) < 2:
        return False
    seen = {min(s)}
    for _ in s:
        for e in edges:
            if e <= s and e & seen:
                seen.update(e)
    return seen == s


def budget(s, edges, xs):
    # Scale the equal split to keep every test integral.
    d = lcm(*(len(e) for e in edges))
    return d, tuple(
        sum(d // len(e) for e in edges if e <= s and i in e)
        if i in s
        else d * (len(edges) + 1)
        for i in xs
    )


def systems():
    xs = range(4)
    family = subsets(xs)
    groups = [s for s in family if len(s) > 1]
    prices = list(product(range(3), repeat=len(xs)))
    probes = [(p, [min(p[i] for i in e) for e in groups]) for p in prices if any(p)]
    count = faces = tight = 0
    for indices in subsets(range(len(groups))):
        edges = [groups[i] for i in indices]
        inside = {t: sum(e <= t for e in edges) for t in family}
        connected_sets = [s for s in groups if connected(s, edges)]
        values = []
        for p, vals in probes:
            value = sum(vals[i] for i in indices)
            assert value == sum(
                inside[frozenset(i for i in xs if p[i] >= u)]
                for u in range(1, max(p) + 1)
            )
            values.append((p, value))
        for s in connected_sets:
            d, b = budget(s, edges, xs)
            assert min(b) > 0
            assert [
                t for t in family if t and d * inside[t] == sum(b[i] for i in t)
            ] == [s]
            for p, v in values:
                billed = sum(a * c for a, c in zip(p, b))
                assert billed >= d * v
                ray = all(p[i] == (max(p) if i in s else 0) for i in xs)
                assert (billed == d * v) == ray
                tight += ray
            faces += 1
        count += 1
    return count, faces, tight


def orientations():
    # A pure choice sends each copy of an edge to a single endpoint.
    # This compares the criterion with direct enumeration even before convexification.
    xs = range(3)
    family = subsets(xs)
    groups = [s for s in family if len(s) > 1]
    cases = passed = 0
    for multiplicities in product(range(3), repeat=len(groups)):
        edges = [e for e, k in zip(groups, multiplicities) for _ in range(k)]
        loads = {tuple(f.count(i) for i in xs) for f in product(*edges)}
        inside = {s: sum(e <= s for e in edges) for s in family}
        linked = [s for s in family if connected(s, edges)]
        for b in product(range(5), repeat=3):
            possible = any(all(u <= v for u, v in zip(load, b)) for load in loads)
            all_sets = all(inside[s] <= sum(b[i] for i in s) for s in family)
            menu = all(inside[s] <= sum(b[i] for i in s) for s in linked)
            assert possible == all_sets == menu
            cases += 1
            passed += possible
    # One edge, two endpoints, half a unit each needs randomization.
    assert not any(max(row) * 2 <= 1 for row in [(1, 0), (0, 1)])
    assert tuple(a + b for a, b in zip((1, 0), (0, 1))) == (1, 1)
    return cases, passed


def pairs():
    for n in range(2, 13):
        xs = range(n)
        family = subsets(xs)
        edges = [frozenset((i, j)) for i in xs for j in xs if i != j]
        assert sum(connected(s, edges) for s in family) == 2**n - n - 1
        for s in family:
            value = sum(e <= s for e in edges)
            assert value == len(s) * (len(s) - 1)
            assert (value > (n - 2) * len(s)) == (len(s) == n)
    return n


if __name__ == "__main__":
    print("multihypergraph budgets, feasible", orientations())
    print("hypergraphs, essential sets, tight nonzero prices", systems())
    print("ordered pair examples through", pairs())
