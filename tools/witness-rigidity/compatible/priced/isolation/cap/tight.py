"""Projection, repeated contacts and a repair attaining the incidence bound."""
from itertools import combinations


def exhaustive():
    tested = endpoints = 0
    for n in range(2, 5):
        for mask in range(1 << (1 << n)):
            rows = {r for r in range(1 << n) if (mask >> r) & 1}
            columns = [{r for r in rows if (r >> i) & 1} for i in range(n)]
            if any(x == y or not (x & y) for x, y in combinations(columns, 2)):
                continue
            tested += 1
            u = max(map(int.bit_count, rows))
            tails = [x for x in columns if any(x < y for y in columns)]
            endpoints += len(tails)
            assert all(sum(r in x for x in tails) < u for r in rows)
            k = u - 1
            t = len(tails)
            h = sum(any(x < y for y in tails) for x in tails)
            assert t*(t - 1) <= len(rows)*k*(k - 1)
            assert k*t*t + h*t <= k*k*(k - 1)*len(rows) + 2*k*t
    print(f"{tested} families and {endpoints} tails")


def triples():
    # The nonzero binary vectors form a triple system under addition.
    n = 1023
    k = 3
    u = k + 1
    points = range(1, n + 1)
    rows = set()
    for x, y in combinations(points, 2):
        z = x ^ y
        if z <= y:
            continue
        if x == 1:
            # Force every occurrence of point 1 to include point 2.
            rows.add((y, z))
            for a in (y, z):
                if a != 2:
                    rows.add(tuple(sorted((1, 2, a))))
        else:
            rows.add((x, y, z))
    cols = [set() for _ in range(n + 1)]
    for j, row in enumerate(rows):
        cols[0].add(j)  # universal column
        for a in row:
            cols[a].add(j)
        assert len(row) < u
    ell = k*u
    assert 4*k*ell <= n
    assert 2*k*ell*len(rows)*k*(k - 1) <= (2*k*ell + 1)*n**2
    assert all(c < cols[0] for c in cols[1:])
    # All pairs are accounted for directly through the old rows.
    together = set()
    for row in rows:
        together.update(combinations(row, 2))
    assert len(together) == n*(n - 1)//2
    conflicts = {(i, j) for i in points for j in points if cols[i] < cols[j]}
    assert conflicts == {(1, 2)}
    assert len(set(map(frozenset, cols))) == n + 1
    r = (n + u - 1)//u
    # Consecutive groups put points 1 and 2 together and fail.
    assert (1 - 1)//u == (2 - 1)//u
    blocks = [set(range(i, n + 1, r)) for i in range(1, r + 1)]
    assert max(map(len, blocks)) <= u
    assert sum(map(len, blocks)) == len(set.union(*blocks)) == n
    assert all(any(i in b and j not in b for b in blocks) for i, j in conflicts)
    # Every pair misses one block because these blocks are disjoint.
    assert r >= 3 and (r - 1)*u < n
    print(f"{len(rows)} old rows, {n} tails, {len(conflicts)} internal conflict, "
          f"{r} new rows, cap {u}")


if __name__ == "__main__":
    exhaustive()
    triples()
