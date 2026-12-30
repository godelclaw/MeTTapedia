"""Exact minimum monotone DNF sizes by truth-table union closure."""
from math import comb


def tables(n, b):
    tests = [z for z in range(1 << n) if z.bit_count() <= b]
    best = {0: 0}
    out = []
    for a in range(n + 1):
        for e in range(1 << n):
            if e.bit_count() != a:
                continue
            hits = sum(1 << j for j, z in enumerate(tests) if not e & z)
            for x, cost in list(best.items()):
                y = x | hits
                best[y] = min(best.get(y, cost + 1), cost + 1)
        out.append(best.copy())
    return tests, out


def main():
    checked = 0
    sharp = []
    for n in range(6):
        for b in (1, 2):
            tests, ranges = tables(n, b)
            for a, costs in enumerate(ranges):
                bound = 1 if b == 1 else (a + 2) ** 2 // 4
                for truth, capped in costs.items():
                    unrestricted = ranges[-1][truth]
                    assert unrestricted <= capped <= comb(a + b, b)
                    assert unrestricted <= bound
                    if n <= a + 2:
                        assert capped <= bound
                    possible = sum(z for j, z in enumerate(tests)
                                   if z.bit_count() == 1 and truth >> j & 1)
                    single = sum(1 << j for j, z in enumerate(tests) if z & ~possible == 0)
                    assert (truth == single) == (unrestricted == 1)
                    checked += 1
                if b == 2 and n == a + 2:
                    left = (1 << (n // 2)) - 1
                    target = sum(1 << j for j, z in enumerate(tests)
                                 if (z & left).bit_count() <= 1 and (z & ~left).bit_count() <= 1)
                    assert ranges[-1][target] == costs[target] == bound
                    sharp.append((a, bound))
    print(checked, "tables with width and budget", sharp, "sharp cases")


if __name__ == "__main__":
    main()
