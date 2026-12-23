"""Direct truth tables, all omissions, and adaptive decision trees on three requests."""
from functools import cache
from itertools import combinations, permutations, product

N = range(3)
PAIRS = tuple(combinations(N, 2))
ALL = (1 << 9) - 1
BITS = tuple(1 << i for i in range(9))
MAPS = tuple(product(N, repeat=3))


def costs(vals):
    c = [[0] * 3 for _ in N]
    for (x, y), z in zip(PAIRS, vals):
        c[x][y] = c[y][x] = z
    return c


def cuts(d, e):
    for i, j in PAIRS:
        for x, y, z in permutations(N):
            if max(d[x][y], d[y][z]) < e[i][j] <= d[x][z]:
                return False
            if max(e[x][y], e[y][z]) <= d[i][j] < e[x][z]:
                return False
    return True


def strong(d):
    return all(d[x][z] <= max(d[x][y], d[y][z]) for x, y, z in permutations(N))


def graphs(d, e):
    pos = tuple(sum(1 << (3*x + f[x]) for x in N) for f in MAPS
                if all(f[x] == f[u] or e[f[x]][f[u]] <= d[x][u] for x, u in PAIRS))
    neg = tuple(sum(1 << (3*g[y] + y) for y in N) for g in MAPS
                if all(g[y] == g[v] or d[g[y]][g[v]] < e[y][v] for y, v in PAIRS))
    return pos, neg


@cache
def cases(pos):
    return tuple(sum(1 << k for k, f in enumerate(pos) if b & f == f) for b in range(512))


@cache
def audit(pos):
    possible = cases(pos)
    yes = tuple(b for b in range(512) if possible[b])
    top = sum(1 if b.bit_count() % 2 == 0 else -1 for b in yes)
    assert abs(top) == 1
    # Group feasible completions by visible bits, then intersect their sets of valid rules.
    for u in range(512):
        classes = {}
        for b in yes:
            z = b & ~u
            classes[z] = classes.get(z, possible[b]) & possible[b]
            if not classes[z]:
                break
        assert all(classes.values()) == any(u & f == u for f in pos)

    # Minimize guaranteed depth directly by choosing one still unknown entry at a time.
    @cache
    def can(s, mask, r):
        common = (1 << len(pos)) - 1
        for b in s:
            common &= possible[b]
            if not common:
                break
        if common:
            return True
        if not r:
            return False
        for bit in BITS:
            if mask & bit:
                lo = tuple(b for b in s if not b & bit)
                hi = tuple(b for b in s if b & bit)
                if lo and hi and can(lo, mask ^ bit, r-1) and can(hi, mask ^ bit, r-1):
                    return True
        return False

    assert not can(yes, ALL, 5) and can(yes, ALL, 6)
    can.cache_clear()


def run():
    complete = beyond = ties = 0
    systems = list(map(costs, MAPS))
    for d, e in product(systems, repeat=2):
        pos, neg = graphs(d, e)
        assert all((f & g).bit_count() == 1 for f in pos for g in neg)
        sat = cases(pos)
        failed = [b for b in range(512) if not sat[b] and not any(g & b == 0 for g in neg)]
        assert (not failed) == cuts(d, e)
        if not failed:
            complete += 1
            beyond += not (strong(d) and strong(e))
            audit(pos)
        if strong(d) and strong(e):
            # Compare the first feasible allowance to the best strict lower witness.
            upper = {f: max(0, max(e[f[x]][f[u]] - d[x][u] for x, u in PAIRS))
                     for f in MAPS}
            lower = {g: min(e[y][v] - d[g[y]][g[v]] for y, v in PAIRS if g[y] != g[v])
                     for g in MAPS if len(set(g)) > 1}
            for b in range(512):
                if not all(b & (7 << (3*x)) for x in N):
                    continue
                a = min(v for f, v in upper.items() if all(b & (1 << (3*x + f[x])) for x in N))
                c = max([0] + [v for g, v in lower.items()
                               if all(not b & (1 << (3*g[y] + y)) for y in N)])
                assert a == c
                ties += 1
    print(f"729 pairs, 373248 tasks, {complete} complete, {beyond} beyond two hierarchies")
    print(f"{audit.cache_info().currsize} distinct rule families, all 512 omissions and tree depths checked")
    print(f"{ties} matching optimal allowances")


if __name__ == "__main__":
    run()
