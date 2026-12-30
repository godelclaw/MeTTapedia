"""Direct transversal search on complete cores, including repeated tail sites."""
from itertools import combinations, product


def subsets(u, k):
    return [frozenset(s) for s in combinations(u, k)]


def check(u, rows, tails, t):
    edges = [(u-a) | v for a, v in zip(rows, tails)]
    vertices = set().union(*edges)
    assert vertices == u | set().union(*tails)
    assert all(not a & b and all(a & c for c in edges if c != b)
               for a, b in zip(rows, edges))
    assert len(set(map(frozenset, edges))) == len(rows)
    excess = sum(map(len, tails))-len(vertices-u)
    assert all(all(x & b for b in edges) for x in subsets(u, t+1))
    first = next((x for x in subsets(vertices, t) if all(x & b for b in edges)), None)
    if first is not None:
        assert excess >= len(u)-t
    return first is None


def main():
    count = critical = borderline = 0
    for m in range(2, 6):
        u = set(range(m))
        for t in range(1, m):
            rows = subsets(u, t)
            if len(rows) <= 6:
                for labels in product(range(3), repeat=len(rows)):
                    tails = [{m+j} if j else set() for j in labels]
                    critical += check(u, rows, tails, t)
                    count += 1
            base = set(range(t-1))
            same = [{m} if base <= a else set() for a in rows]
            assert not check(u, rows, same, t)
            for i, v in enumerate(same):
                if v:
                    split = same.copy()
                    split[i] = {m+1}
                    assert check(u, rows, split, t)
                    borderline += 1
    full = 0
    for m in range(2, 8):
        u = set(range(m))
        for t in range(1, min(4, m)):
            rows = subsets(u, t)
            for n in range(3):
                tails = [{m+n*i+j for j in range(n)} for i in range(len(rows))]
                assert check(u, rows, tails, t)
                full += 1
    print(count, "tail assignments,", critical, "critical,",
          borderline, "one-site repairs,", full, "uniform constructions")


if __name__ == "__main__":
    main()
