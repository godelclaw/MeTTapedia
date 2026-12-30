"""Test mixed one- and two-incidence panels on chains of ranks."""
from collections import Counter, defaultdict
from random import Random


def chunks(indices, limit):
    for start in range(0, len(indices), limit):
        yield indices[start:start + limit]


def panel(ranks, h, b=6, w=17, k=8, s=45, t=120):
    n = len(ranks)
    assert n + k <= w * k and 2 * (n + s * k) <= t * k and max(ranks) < s**2
    width = 2 * b * w
    levels = [max(0, b - 1 - z // width) for z in ranks]
    offset = (h - 1) * (b // 3)
    singles = set()
    codes = [set() for _ in ranks]
    points = 0
    for i in range(b):
        hist = defaultdict(list)
        for j, e in enumerate(levels):
            if e == i:
                hist[ranks[j]].append(j)
        p = max(0, i - offset - 1)
        points += p * sum(map(len, hist.values()))
        quota = w * (max(0, i - offset)**2 - p**2)
        used = 0
        for z in sorted(hist, key=lambda a: -len(hist[a]))[:2*w*p]:
            for block in chunks(hist[z], k):
                for a in block:
                    codes[a].add((i, used))
                    singles.add(a)
                used += 1
        assert used <= quota
    assert b * len(singles) >= points
    used = 0
    for digit in (0, 1):
        hist = defaultdict(list)
        for j, z in enumerate(ranks):
            if j not in singles:
                hist[divmod(z, s)[digit]].append(j)
        for group in hist.values():
            for block in chunks(group, k):
                for a in block:
                    codes[a].add((b, used))
                used += 1
    assert used <= t
    loads = Counter(x for code in codes for x in code)
    assert max(loads.values()) <= k
    assert b * sum(loads.values()) + points <= 2 * b * n
    pairs = 0
    for a, x in enumerate(ranks):
        for j, y in enumerate(ranks):
            if x < y:
                assert codes[a] - codes[j]
                pairs += 1
    return len(singles), n - len(singles), pairs, max(loads.values())


if __name__ == "__main__":
    rng = Random(107)
    samples = [[0] * 120, list(range(120)), [204 * i for i in range(6) for _ in range(20)]]
    samples += [[rng.randrange(2025) for _ in range(120)] for _ in range(30)]
    cases = [panel(ranks, h) for ranks in samples for h in range(1, 7)]
    a, b, pairs, loads = zip(*cases)
    print(f"{len(cases)} panels, {sum(a)} singles, {sum(b)} doubles, "
          f"{sum(pairs)} ordered differences, peak {max(loads)}")
