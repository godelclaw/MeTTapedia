"""Exact controls for masking, conditioning and histories with omitted variables."""

from itertools import product, permutations
from math import comb
from fractions import Fraction as Q


def masks():
    # Exchangeability reduces finite tests to three counts.
    checked = 0
    worst = Q(1)
    for total in range(1, 33):
        for clashes in range(total + 1):
            for positive in range(total - clashes + 1):
                for negative in range(min(positive, total - clashes - positive) + 1):
                    retained = sum(
                        comb(positive, p)
                        * comb(negative, b)
                        * 15 ** (positive + negative - p - b)
                        for p in range(positive + 1)
                        for b in range(negative + 1)
                        if 16 * (p - b) >= positive - negative
                    )
                    weighted = (
                        retained
                        * 15**clashes
                        * 16 ** (total - positive - negative - clashes)
                    )
                    probability = Q(weighted, 16**total)
                    assert probability >= Q(15, 16) ** clashes / 16
                    worst = min(worst, probability / Q(15, 16) ** clashes)
                    checked += 1
    assert worst == Q(1, 16)
    assert Q(301, 300) ** 960 >= Q(16, 15) ** 48
    assert Q(101, 100) ** 600 >= 300
    # Without disjointness the only positive object could itself be suppressed.
    assert not any((not selected) and 16 * selected >= 1 for selected in (0, 1))
    print(
        "mask counts through 32 coordinates",
        checked,
        "least conditional fraction",
        worst,
    )


def test():
    # The induced pairs have arbitrary external neighbors.
    fixed = ((0, 1), (2, 3))
    options = [(0, 4), (1, 5), (2, 4), (3, 5), (4, 5)]
    words = list(product((0, 1), repeat=6))
    count = changes = released = active = 0
    for use in product((0, 1), repeat=len(options)):
        edges = fixed + tuple(e for flag, e in zip(use, options) if flag)
        adj = [{v for e in edges if u in e for v in e if v != u} for u in range(6)]
        legal = [x for x in words if not any(x[u] and x[v] for u, v in edges)]
        for i, j, k in permutations(range(6), 3):

            def probe(x):
                # Query the second bit conditionally, then possibly the third.
                return {i, j, k} if x[i] and not x[j] else {i, j} if x[i] else {i}

            def profile(x):
                reads = probe(x)
                live = tuple(
                    (a, b)
                    for a, b in fixed
                    if a not in reads
                    and b not in reads
                    and all(not x[v] for v in (adj[a] | adj[b]) - {a, b})
                )
                observed = set(range(6)) - {v for e in live for v in e}
                return live, tuple((v, x[v]) for v in sorted(observed))

            cells = {}
            for x in legal:
                m = profile(x)
                cells.setdefault(m, []).append(x)
                count += 1
            changes += len({m[0] for m in cells}) > 1
            for (free, observed), xs in cells.items():
                assert len(xs) == 3 ** len(free)
                assert all(
                    profile(y) == (free, observed)
                    for y in words
                    if all(y[v] == b for v, b in observed)
                )
                if not free:
                    continue
                released += 1
                mass = sum(299 ** (6 - sum(y)) for y in xs)
                for a, b in free:
                    assert 301 * sum(299 ** (6 - sum(y)) for y in xs if y[a]) == mass
                    active += 1
    print(
        "histories, adaptive partitions, free cells, marginal checks",
        count,
        changes,
        released,
        active,
    )
    assert changes > 0


if __name__ == "__main__":
    masks()
    test()
