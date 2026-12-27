"""Cross-check transcript capacity by disjoint paths and by full tree enumeration."""

from collections import Counter
from itertools import product, permutations
from math import comb, prod


def precedes(p, q):
    # First differing vector is strictly included.
    for a, b in zip(p, q):
        if a != b:
            return a & b == a
    return False


def formula(widths, g):
    return sum(
        min(g, prod(comb(m, j) for m, j in zip(widths, weights)))
        for weights in product(*(range(m + 1) for m in widths))
    )


def path_values(widths):
    # Each chain is one unit of flow. Points need capacity one,
    # since a repeated visit may be dropped from one of the chains.
    pts = list(product(*(range(1 << m) for m in widths)))
    n = len(pts)
    src, dst = 2 * n, 2 * n + 1
    arcs = {}
    for i, p in enumerate(pts):
        arcs[src, 2 * i] = 0
        arcs[2 * i, 2 * i + 1] = -1
        arcs[2 * i + 1, dst] = 0
        for j, q in enumerate(pts):
            if precedes(p, q):
                arcs[2 * i + 1, 2 * j] = 0

    # Residual graph of a minimum-cost flow. Reverse the shortest path
    # to increase its value by one, allowing earlier chains to move.
    total = 0
    yield total
    while total < n:
        dist = {src: 0}
        via = {}
        for _ in range(2 * n + 2):
            changed = False
            for (u, v), cost in arcs.items():
                if u in dist and (v not in dist or dist[v] > dist[u] + cost):
                    dist[v] = dist[u] + cost
                    via[v] = u
                    changed = True
            if not changed:
                break
        else:
            raise AssertionError("negative residual cycle")
        v = dst
        assert dist[v] < 0
        total -= dist[v]
        while v != src:
            u = via[v]
            arcs[v, u] = -arcs.pop((u, v))
            v = u
        yield total


def schedules(n):
    if n == 0:
        yield ()
    for i in range(1, n + 1):
        for suffix in schedules(n - i):
            yield (i, *suffix)


def paths(m):
    return [
        tuple(sum(1 << x for x in perm[:j]) for j in range(m + 1))
        for perm in permutations(range(m))
    ]


def phase(m, n):
    for first in paths(m):
        for more in product(paths(n), repeat=len(first)):
            yield sum(
                1 << ((x << n) + y) for x, second in zip(first, more) for y in second
            )


def check_code():
    # The second-round order reverses with the hidden bit.
    first = list(product((0, 1, 3), repeat=2))
    second = [(0, 2), (2, 0), (2, 2), (2, 3), (3, 2)]
    code = first + second
    assert len(set(code)) == 14
    for part in [first, second]:
        assert all(precedes(x, y) for x, y in zip(part, part[1:]))
    # Unknown subset of thirteen witnesses. Priority zero means absence.
    decode = dict(zip(code, range(14)))
    for s in range(1 << 13):
        priority = s.bit_length()
        out = decode[code[priority]]
        assert (out == 0 and s == 0) or (out > 0 and s & (1 << (out - 1)))
    # An arbitrary hidden bit realizes the alternation by labelling each
    # input with its output. Two ordered phases cannot cover both drops.
    pattern = [1, 0, 1, 0]
    assert all(
        any(a > b for run in (pattern[:i], pattern[i:]) for a, b in zip(run, run[1:]))
        for i in range(5)
    )


def main():
    checks = lists = pairs = 0
    for widths in [a for n in range(7) for a in schedules(n)] + [
        (0,),
        (2, 0, 2),
        (0, 1, 0),
    ]:
        lists += 1
        vals = list(path_values(widths))
        for g in range(1 + (1 << sum(widths))):
            assert vals[min(len(vals) - 1, g)] == formula(widths, g)
            checks += 1
    print("schedules", lists, "path comparisons", checks)
    for m, n in [(1, 2), (2, 2), (3, 2), (2, 3)]:
        vals = list(phase(m, n))
        counts = Counter((a | b).bit_count() for a, b in product(vals, repeat=2))
        pairs += len(vals) ** 2
        print(
            "widths",
            m,
            n,
            "pairs",
            len(vals) ** 2,
            "maximum",
            max(counts),
            "attained",
            counts[max(counts)],
        )
        assert max(counts) == formula((m, n), 2)
    print("ordered tree pairs", pairs)
    check_code()
    print("subsets checked", 1 << 13)
    for k in (1, 2, 3, 4, 8, 16, 32):
        cap = sum(
            comb(2 * k, i) * 2 ** (2 * k - i) * min(2**k, 2**i)
            for i in range(2 * k + 1)
        )
        assert 16**k <= 2 * cap and cap > 12**k
        print("negations", k, "fresh", 12**k, "retained", cap)


if __name__ == "__main__":
    main()
