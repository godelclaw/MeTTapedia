"""Evaluate the nested test criterion on the complete three-bit truth-table space."""

from itertools import product, combinations

ALL = 255
inputs = tuple(sum(((x >> i) & 1) << x for x in range(8)) for i in range(3))


def monotone_costs():
    roots = frozenset(inputs + (0, ALL))
    found = {f: 0 for f in roots}
    frontier = {roots}
    while len(found) < 20:
        other = set()
        for state in frontier:
            for a, b in combinations(state, 2):
                for f in (a & b, a | b):
                    if f not in state:
                        found.setdefault(f, 1 + len(state) - len(roots))
                        other.add(state | {f})
        frontier = other
        assert frontier
    return found


def minmax(cost, k):
    # The state is the parity so far and the last part.
    best = {(0, ALL): 0}
    for _ in range((2 << k) - 1):
        next_cost = {}
        for (f, last), b in best.items():
            for g, c in cost.items():
                if g & ~last:
                    continue
                key = f ^ g, g
                next_cost[key] = min(next_cost.get(key, 100), max(b, c))
        best = next_cost
    result = {}
    for (f, _), c in best.items():
        result[f] = min(c, result.get(f, 100))
    return result


def phases(f):
    heights = []
    for i in range(8):
        height = 0
        for bit in (1, 2, 4):
            if bit & i:
                j = i ^ bit
                down = (f >> j & 1) > (f >> i & 1)
                height = max(height, heights[j] + down)
        heights.append(height)
    return 1 + heights[-1]


def prefixes():
    stack = [(frozenset(inputs + (0, ALL)), 0, 0)]
    visited = set()
    minima = {}
    while stack:
        state, k, s = stack.pop()
        if (state, k, s) in visited:
            continue
        visited.add((state, k, s))
        for f in state:
            minima[f, k] = min(minima.get((f, k), 100), s)
            if k < 2 and f ^ ALL not in state:
                stack.append((state | {f ^ ALL}, k + 1, s))
        if s < 3:
            for a, b in combinations(state, 2):
                for f in (a & b, a | b):
                    if f not in state:
                        stack.append((state | {f}, k, s + 1))
    return len(visited), minima


def fold(bits):
    gates = nots = 0
    while len(bits) > 1:
        n = len(bits) // 2
        pivot = bits[n]
        bits = [(a and not pivot) or b for a, b in zip(bits[:n], bits[n + 1 :])]
        nots += 1
        gates += 2 * n
    return int(bits[0]), gates, nots


if __name__ == "__main__":
    costs = monotone_costs()
    counts = []
    space, witness = prefixes()
    for k in range(3):
        best = minmax(costs, k)
        assert set(best) == {f for f in range(256) if phases(f) <= 1 << k}
        for (f, i), s in witness.items():
            if i <= k:
                assert best[f] <= s + k
        counts.append([sum(v == c for v in best.values()) for c in range(5)])
    print("gate pools", space, "minimum worst test costs", counts)
    for k in range(10):
        L = 2 << k
        for r in range(L):
            assert fold([i < r for i in range(L - 1)]) == (r % 2, 2 * L - 2 * k - 4, k)
    assert any(fold(bits)[0] != sum(bits) % 2 for bits in product(range(2), repeat=3))
    assert costs[0b11101000] == 4
