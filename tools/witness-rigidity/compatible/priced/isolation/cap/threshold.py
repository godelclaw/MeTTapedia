"""Direct search over additions, including the small cases with no spare blank."""
from itertools import combinations
from math import comb


def masks(n):
    return [r for r in range(1 << n) if r.bit_count() <= 3]


def support(r, pairs):
    return sum(1 << (4*a + ((r >> i) & 1) + 2*((r >> j) & 1))
               for a, (i, j) in enumerate(pairs))


def covered(tags):
    result = 0
    for t in tags:
        result |= t
    return result


def census(n):
    pairs = list(combinations(range(n), 2))
    rows = masks(n)
    tags = {r: support(r, pairs) for r in rows}
    full = (1 << (4*len(pairs))) - 1
    common = full//15*8
    forward = full//15*2
    mix = full//15*6
    worst = {}
    counts = [0]*3
    for m in range(2, 1 + (len(rows) if n < 5 else 6)):
        for base in combinations(rows, m):
            have = covered(map(tags.get, base))
            if have & common != common:
                continue
            if (have | (have >> 1)) & forward != forward:
                continue
            missing = full ^ have
            cand = [v for v in tags.values() if v & missing]
            if not missing:
                cost = 0
            elif any(v & missing == missing for v in cand):
                cost = 1
            else:
                assert any((v | w) & missing == missing for v, w in combinations(cand, 2))
                cost = 2
            assert cost <= 2 and m < comb(7, 2)
            tails = set()
            for a, (i, j) in enumerate(pairs):
                if missing & mix & (2 << (4*a)):
                    tails.add(i)
                if missing & mix & (4 << (4*a)):
                    tails.add(j)
            assert len(tails) <= 3*cost
            worst[m] = max(worst.get(m, 0), cost)
            counts[cost] += 1
    print(n, "columns, costs 0,1,2", counts)
    return worst


def witness(n, extra):
    rows = [(1 << n) | (1 << i) | (1 << j)
            for i, j in combinations(range(n), 2)]
    rows.extend((1 << n) | (1 << i) for i in range(extra))
    cols = [frozenset(j for j, r in enumerate(rows) if (r >> i) & 1)
            for i in range(n + 1)]
    assert len(set(cols)) == n + 1
    assert all(c < cols[n] for c in cols[:-1])
    cost = max(2, (n + 2)//3)
    assert (cost - 1)*3 < n or cost == 2
    assert comb(3*(cost - 1) + 1, 2) <= len(rows) or cost == 2
    assert len(rows) < comb(3*cost + 1, 2)
    additions = [sum(1 << j for j in range(i, min(i + 3, n))) for i in range(0, n, 3)]
    additions += [0]*(cost - len(additions))
    pairs = list(combinations(range(n + 1), 2))
    assert max(map(int.bit_count, rows + additions)) <= 3
    assert covered(support(t, pairs) for t in rows + additions) == 16**len(pairs) - 1
    return cost


if __name__ == "__main__":
    worst = [census(n) for n in range(2, 6)]
    assert all(max(d.get(m, 0) for d in worst) == 2 for m in range(2, 7))
    costs = [witness(n, e) for n in range(3, 25) for e in range(n)]
    assert costs[20 - 3] == 2 and costs[21 - 3] == 3
    print(len(costs), "padded witnesses, maximum cost", max(costs))
