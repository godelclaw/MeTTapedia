"""Minimise the largest prefix-cut rank over all fixed vertex orders."""

import csv

with open("other_cuts.csv") as f:
    rows = [r for r in csv.DictReader(f) if r["graph"] == "Heawood"]
n = 14
full = (1 << n) - 1
for key in ("rank_F2", "rank_Q"):
    w = {int(t["side_mask"]): int(t[key]) for t in rows}

    def weight(s):
        return w[min(s, full ^ s)]

    dp = {0: (weight(0), None)}
    for mask in range(1, full + 1):
        m, i = min((dp[mask ^ (1 << j)][0], j) for j in range(n) if mask >> j & 1)
        dp[mask] = (max(weight(mask), m), i)
    s = full
    order = []
    while s:
        j = dp[s][1]
        order.append(j)
        s ^= 1 << j
    order.reverse()
    ranks = [weight(sum(1 << j for j in order[:i])) for i in range(n + 1)]
    assert max(ranks) == dp[full][0]
    print(key, "optimal maximum", max(ranks), "order", order, "profile", ranks)
