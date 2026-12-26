"""Print supports for check_peel.cpp or verify every recorded finite example."""

from collections import Counter
import csv
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cut-spectra"))
from cut_spectra import GRAPHS, proper, table

rows = table(proper(*GRAPHS["Petersen"]), range(5), range(5, 10))
left = sorted(rows)
right = sorted(set.union(*rows.values()))
assert len(left) == len(right) == 30
supports = [sorted(right.index(y) for y in rows[x]) for x in left]


def certificate(mask, k):
    selected = {i for i in range(30) if mask >> i & 1}
    rest = selected.copy()
    prices, columns = {}, {}
    for c in reversed(range(k)):
        # Assign one private column independently to each exposed row.
        for i in rest:
            for j in supports[i]:
                if all(j not in supports[v] for v in rest if i != v):
                    prices[i], columns[i] = c, j
                    break
        assert rest & prices.keys()
        rest.difference_update(prices)
    assert not rest
    # Check the ordered-block requirement directly on the original relation.
    for i in selected:
        assert right[columns[i]] in rows[left[i]]
        for v in selected:
            if i != v and prices[v] <= prices[i]:
                assert right[columns[i]] not in rows[left[v]]
    return [(prices[i], left[i], right[columns[i]]) for i in sorted(selected)]


def check():
    total, data = Counter(), {}
    with open(HERE / "peel.csv") as f:
        for record in csv.DictReader(f):
            n, k, count = [int(record[key]) for key in ("size", "rounds", "count")]
            assert 0 <= n <= 30 and -1 <= k <= n and count > 0
            assert (n, k) not in data
            total[n] += count
            mask = record["example_mask"]
            if k >= 0:
                assert 0 <= int(mask) < 1 << 30
                assert len(certificate(int(mask), k)) == n
            else:
                assert not mask
            data[n, k] = count, mask
    assert total == Counter({n: comb(30, n) for n in range(31)})
    print("levels maximum multiplicity")
    for d in range(1, 31):
        best = max(n for n, k in data if 0 <= k <= d)
        assert best == [12, 18, 20, 20, 21][min(d, 5)-1]
        if d <= 14:
            print(d, best, sum(data[best, k][0] for n, k in data if n == best and 0 <= k <= d))
    for n, k in [(12, 1), (18, 2), (20, 3), (21, 5)]:
        print(f"One certificate for {n} rows at {k} levels")
        for p, w, x in sorted(certificate(int(data[n, k][1]), k)):
            print(p, "".join(map(str, w)), "".join(map(str, x)))


if __name__ == "__main__":
    if sys.argv[1:] == ["--supports"]:
        for row in supports:
            print(*row)
    else:
        check()
