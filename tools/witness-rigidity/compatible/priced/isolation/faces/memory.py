"""Direct tests of face widths, optimal covers and exact additive memory."""
from itertools import product


def projections(q, n):
    points = list(product(range(q), repeat=n))
    costs = [sum(a != 0 for a in y) for y in points]
    faces = []
    for free in range(1 << n):
        buckets = {}
        for j, y in enumerate(points):
            key = tuple(a for i, a in enumerate(y) if not (free >> i & 1))
            buckets[key] = buckets.get(key, 0) | 1 << j
        faces.append(list(buckets.values()))
    return points, costs, faces


def widths(size, masks):
    # A row can come next exactly when a column through it misses earlier rows.
    reachable = {0}
    free = ordered = 0
    for rows in range(1 << size):
        if rows not in reachable:
            continue
        ordered = max(ordered, rows.bit_count())
        alone = 0
        for mask in masks:
            hit = mask & rows
            if hit == 0:
                remaining = mask
                while remaining:
                    bit = remaining & -remaining
                    reachable.add(rows | bit)
                    remaining -= bit
            if hit.bit_count() == 1:
                alone |= hit
        if alone == rows:
            free = max(free, rows.bit_count())
    return free, ordered


def check(q, n, modulus):
    words, costs, faces = projections(q, n)
    observations = {}
    for family in range(1 << len(faces)):
        masks = sorted({m for i, group in enumerate(faces) if family >> i & 1 for m in group})
        anchored = 0
        for j, y in enumerate(words):
            if any(family >> s & 1 and all(not (s >> i & 1) or a == 0 for i, a in enumerate(y))
                   for s in range(len(faces))):
                anchored |= 1 << j
        force = 0
        for mask in masks:
            hits = [j for j in range(len(words)) if mask >> j & 1]
            price = min(costs[j] for j in hits)
            cheapest = [j for j in hits if costs[j] == price]
            assert len(cheapest) == 1
            force |= 1 << cheapest[0]
        assert force == anchored
        b = force.bit_count()
        free, ordered = widths(len(words), masks)
        assert free <= ordered == b <= free * (n + 1)
        key = tuple(masks)
        if key not in observations:
            # Enumerate weights in a cyclic group, including one of composite order.
            indices = [[j for j in range(len(words)) if m >> j & 1] for m in masks]
            signatures = set()
            for u in product(range(modulus), repeat=len(words)):
                signatures.add(tuple(sum(u[j] for j in hits) % modulus for hits in indices))
            observations[key] = len(signatures)
        assert observations[key] == modulus**b
    return 1 << len(faces), len(observations) * modulus**len(words)


def checks():
    cases = [(2, 0, 2), (2, 1, 2), (2, 2, 4), (2, 3, 2), (3, 2, 2)]
    out = [check(*case) for case in cases]
    # Two coordinate directions in the square. Ordered width 3 and free width 2.
    _, _, faces = projections(2, 2)
    assert widths(4, faces[1] + faces[2]) == (2, 3)
    print("families and weight tables", tuple(map(sum, zip(*out))))


if __name__ == "__main__":
    checks()
