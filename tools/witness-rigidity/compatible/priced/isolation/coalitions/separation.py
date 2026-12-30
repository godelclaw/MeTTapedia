"""Direct checks of labelled counts and all coalition budgets."""
from itertools import combinations


def panel(b):
    starts = [[(0, 1, 2, 15), (0, 3, 7, 12), (0, 6, 17, 25)],
              [(0, 1, 3, 8), (0, 4, 16, 22), (0, 1, 10, 21)]]
    return {frozenset((i + t) % 35 for t in s) for s in starts[b] for i in range(35)}


def costs(rows, n, i):
    local = [r for r in rows if i in r]
    # Minimum number of rivals realizing each attainable mask.
    cost = {0: 0}
    for j in range(n):
        if j != i:
            mask = sum(1 << t for t, r in enumerate(local) if j in r)
            for s, d in list(cost.items()):
                cost[s | mask] = min(cost.get(s | mask, n), d+1)
    curve = [len(local)]*n
    for s, d in cost.items():
        curve[d] = min(curve[d], len(local) - s.bit_count())
    for t in range(1, n):
        curve[t] = min(curve[t], curve[t-1])
    return curve


def labelled(b):
    rows = panel(b)
    assert all(len(r) == 4 for r in rows)
    d = (34+2)//3
    assert len(rows) == (35*d+3)//4 == 105
    columns = [{r for r in rows if i in r} for i in range(35)]
    counts = {}
    for i, x in enumerate(columns):
        for j, y in enumerate(columns):
            counts[i, j] = len(x & y)
            if i != j:
                assert x - y and y - x and x & y and rows - x - y
                assert counts[i, j] == 1 + ((i-j) % 35 in (1, 34))
            else:
                assert counts[i, i] == d
        others = columns[:i] + columns[i+1:]
        two = min(len(x - y - z) for y, z in combinations(others, 2))
        assert two == 9-b
        assert len(x & columns[i-1] & columns[(i+1) % 35]) == 1-b
        c = costs(rows, 35, i)
        assert c == [max(0, d-t-min(t, b+1)) for t in range(35)]
    print("choice", b, "35 profiles starting", c[:5])
    return counts


def residue():
    covers = regular = 0
    for n in range(2, 5):
        for k in range(2, n+1):
            d = (n-2)//(k-1)+1
            r = (k-1)*d - n + 1
            if r > 1:
                continue
            pool = [set(p) for t in range(k+1) for p in combinations(range(n), t)]
            for m in range(1, len(pool)+1):
                for rows in combinations(pool, m):
                    if any(not any({i, j} <= x for x in rows)
                           for i, j in combinations(range(n), 2)):
                        continue
                    covers += 1
                    bad = 0
                    for i in range(n):
                        here = [x for x in rows if i in x]
                        if len(here) > d or min(map(len, here)) < k:
                            bad += 1
                            continue
                        regular += 1
                        assert costs(rows, n, i) == [d] + [
                            max(0, d-r-t) for t in range(1, n)]
                    assert bad <= (k-1)*(k*m-n*d)
    print(covers, "covers with specified caps,", regular, "regular columns")


if __name__ == "__main__":
    assert labelled(0) == labelled(1)
    residue()
