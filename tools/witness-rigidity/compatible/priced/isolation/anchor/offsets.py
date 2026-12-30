"""Exhaust shared translations and test cancellation without sampling."""
from itertools import product


def check(mod, types, traces):
    dims = max(types) + 1
    cells = list(product(range(mod), repeat=dims))
    d = len(cells)
    owners = [[next((a for a in s if types[a] == j), s[0])
               for j in range(dims)] for s in traces]
    loads = [[(i * i + (2 * j + 1) * i + j) % 7 for i in range(d)]
             for j in range(len(traces))]
    pos = {x: i for i, x in enumerate(cells)}
    mass = [sum(row) for row in loads]
    budget = max(sum(n for s, n in zip(traces, mass) if a in s)
                 for a in range(len(types)))
    cap = max(map(len, traces))
    squares = peak = count = 0
    best = d * sum(mass)
    pairs = {(i, j): 0 for i in range(len(traces)) for j in range(i)}
    for seed in product(cells, repeat=len(types)):
        count += 1
        worst = 0
        for c in cells:
            moved = [tuple((v + seed[a][j]) % mod
                           for j, (v, a) in enumerate(zip(c, own)))
                     for own in owners]
            for s, x in zip(traces, moved):
                for a in s:
                    r = types[a]
                    assert x[r] == (c[r] + seed[a][r]) % mod
            errs = [d * row[pos[x]] - n
                    for row, x, n in zip(loads, moved, mass)]
            for i, j in pairs:
                pairs[i, j] += errs[i] * errs[j]
            squares += sum(errs) ** 2
            worst = max(worst, sum(errs))
        peak = max(peak, worst)
        best = min(best, worst)
    assert squares <= count * d**3 * sum(mass) * cap * budget
    assert best < peak
    disjoint = [(i, j) for i, j in pairs if set(traces[i]).isdisjoint(traces[j])]
    assert disjoint and all(pairs[p] == 0 for p in disjoint)
    print(f"{count} translations on {d} cells, {len(disjoint)} disjoint pairs, "
          f"{sum(x != 0 for x in pairs.values())} nonzero cross sums, "
          f"scaled maximum excess {best} through {peak}")
    return any(pairs.values())


if __name__ == "__main__":
    assert check(2, (0, 1, 0, 1), [(0,), (1,), (2,), (3,), (0, 1), (2, 1), (2, 3)])
    check(3, (0, 1, 0), [(0,), (1,), (2,), (0, 1), (1, 2)])
    check(2, (0, 1, 2), [(0,), (1,), (2,), (0, 1), (1, 2), (0, 1, 2)])
