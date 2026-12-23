"""Direct component tests, including noncanonical states and unrestricted clock moves."""

from collections import defaultdict, deque
from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path

parent = Path(__file__).parent.parent
batch = run_path(str(parent / "batch-repair/checks.py"))
previous = run_path(str(parent / "diagonal-repair/checks.py"))


def allowance(n):
    return max(1+(n+1)//2, n-1)


def comps(vertices, neighbors):
    todo = set(vertices)
    result = {}
    count = 0
    while todo:
        q = deque([todo.pop()])
        count += 1
        while q:
            v = q.popleft()
            result[v] = count
            for w in neighbors(v):
                if w in todo:
                    todo.remove(w)
                    q.append(w)
    return count, result


def near(v):
    for i, t in enumerate(v):
        for d in (-1, 1):
            yield v[:i] + (t+d,) + v[i+1:]


def pattern(n, subset):
    x = [0]
    for i in range(n):
        x.append(2*x[-1]+(i in subset))
    return tuple(x)


def boxes(n, k, r):
    vertices = set(batch["states"](n, k, r))
    count, groups = comps(vertices, near)
    assert (count == 1) == (r >= allowance(n))
    if n >= 6 and r == (n+1)//2+1:
        assert groups[(0,)*(n+1)] == groups[tuple(2**i for i in range(n+1))]
        print(n, k, r, len(vertices), "vertices,", count, "components")
    distinct = {groups[pattern(n, s)] for s in combinations(range(1, n-1), r)}
    assert len(distinct) == comb(n-2, r)
    return len(vertices)


def isolation(n):
    total = pinned = 0
    for v in product(range(-2, 3), repeat=n):
        x = [0]
        for a in v:
            x.append(2*x[-1]+a)
        ceiling = sum(abs(a) for a in v)
        pred = (v[0] == v[-1] == 0 and max(map(abs, v)) <= 1
                and all(a*b >= 0 for a, b in zip(v, v[1:])))
        stuck = all(sum(batch["error"](y)) > ceiling for y in near(tuple(x)))
        assert stuck == pred
        total += 1
        pinned += int(stuck)
    return total, pinned


def raw(n):
    table = previous["labels"](n)
    first = {w: t[:2]+(None,) for w, t in table.items()}
    third = [[i for i, t in enumerate(table.values()) if t[2] == z]
             for z in set(t[2] for t in table.values())]
    left = defaultdict(list)
    for readings, p in previous["sublists"](first, 0, 1):
        left[readings].append(p)
    charge = {}
    for readings, q in previous["sublists"](first, 1, 1):
        for p in left.get(readings, []):
            gap = sum(abs(sum(p[i]-q[i] for i in g)) for g in third)
            assert gap % 2 == 0
            charge[p+q] = gap//2
    edges = defaultdict(list)
    for v, w in combinations(charge, 2):
        price = batch["distance"](v, w)
        if price <= 11:
            edges[v].append((w, price))
            edges[w].append((v, price))
    for b in (5, 6, 11):
        for r in range(allowance(n)+2):
            def neighbors(v):
                return (w for w, cost in edges[v] if cost <= b)
            count, _ = comps((v for v in charge if charge[v] <= r), neighbors)
            assert (count == 1) == (b >= 6 and r >= allowance(n))
    print(len(charge), "feasible raw pairs before the error cutoff")


if __name__ == "__main__":
    raw(2)
    total = sum(boxes(n, k, r) for k in (1, 2) for n in range(2, 9 if k == 1 else 7)
                for r in range(allowance(n)+1))
    print(total, "box vertices across all tested budgets")
    print("unrestricted patterns checked and isolated",
          tuple(map(sum, zip(*(isolation(n) for n in range(2, 8))))))
    print("120-state lower bound on components", comb(17, 11))
