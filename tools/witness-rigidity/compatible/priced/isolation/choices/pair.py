"""Evaluate all two-site masks obeying the single-coordinate test."""
from itertools import product

TABLE = [[1, 1, 1], [2, 3, 7], [3, 2, 7]]
LABELS = range(3)
ROWS = [(i, j, k) for i in LABELS for j in LABELS for k in range(TABLE[i][j])]
OPTIONS = tuple(tuple(sum(row[c] == i for row in ROWS) for i in LABELS) for c in range(2))


def test():
    assert OPTIONS == ((3, 12, 12), (6, 6, 15))
    values = []
    fixed = []
    for vector in product(range(2), repeat=6):
        f, g = vector[:3], vector[3:]
        constant = len(set(f)) == 1, len(set(g)) == 1
        counts = [[(i, j) for i in LABELS for j in LABELS
                   if a[f[j]] == i and b[g[i]] == j] for a, b in product(ROWS, repeat=2)]
        assert all(counts) == any(constant)
        if all(counts):
            assert all(len(s) == 1 for s in counts)
            loads = [sum(t == [(i, j)] for t in counts) for i, j in product(LABELS, repeat=2)]
            assert loads == [OPTIONS[f[j]][i]*OPTIONS[g[i]][j]
                             for i, j in product(LABELS, repeat=2)]
            loss = tuple(sum(max(0, v-k) for v in loads) for k in (81, 144))
            values.append(loss)
            if all(constant):
                fixed.append(loss[0])
    assert len(values) == 28 and min(x for x, y in values) == 162
    assert {x for x, y in values if not y} == {252}
    assert sorted(fixed) == [180, 198, 198, 252]
    print(len(values), "valid masks,", len(ROWS)**2, "rows, fixed costs", fixed)
    print("capacity pairs", sorted(set(values)))


if __name__ == "__main__":
    test()
