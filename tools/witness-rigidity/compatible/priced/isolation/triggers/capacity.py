"""Four-site covers, arbitrary reports, and a padded path with all terminal filters."""
from itertools import product


def covers():
    hereditary = tests = 0
    for p in range(1 << 16):
        good = [u for u in range(16) if p >> u & 1]
        if any(not p >> (u & w) & 1 for u in good for w in range(16)):
            continue
        hereditary += 1
        covered = {0}
        for q in range(5):
            for s in range(16):
                # Search for an adversary's list via the points left to escape.
                remaining = {s}
                for _ in range(q):
                    remaining = {v & ~col for v in remaining for col in range(16)
                                 if p >> (col & s) & 1} | remaining
                assert (0 not in remaining) == all(s & ~u for u in covered)
                tests += 1
            covered |= {u | w for u in covered for w in good}
    assert hereditary == 168
    print("downward tests, cover comparisons", hereditary, tests)


def images():
    fixed = reports = 0
    for s in range(16):
        points = [j for j in range(4) if s >> j & 1]
        # All maps into four labels exhaust the equality patterns.
        counts = set()
        for p in product(range(4), repeat=len(points)):
            n = len(set(p))
            d = max(map(p.count, p), default=0)
            counts.add((n, d))
            pieces = [(u, len({p[i] for i, j in enumerate(points) if u >> j & 1}))
                      for u in range(16) if not u & ~s]
            for t in range(5):
                covered = {0}
                for q in range(5):
                    assert (s in covered) == (n <= q*t)
                    covered |= {u | v for u in covered for v, r in pieces if r <= t}
                    fixed += 1
        for k, d in product(range(5), repeat=2):
            assert any(n <= k and r <= d for n, r in counts) == (len(points) <= k*d)
            reports += 1
    print("fixed observations, freely chosen reports", fixed, reports)


def padded():
    edges = [3, 6]
    blocks = [15 << (4*y) for y in range(4)]
    pairs = heavy = light = mixed = failure = 0
    # Tabulate the conflicts in physical input x.
    conflict = [sum(1 << e for e, u in enumerate(edges) if u & x == u) for x in range(8)]
    for aa in product(range(3), repeat=2):
        a, d = (sum(1 << j for j, b in enumerate(aa) if b == k) for k in (1, 2))
        one = [sum(1 << y for y in range(4) if y & a == 1 << e) for e in range(2)]
        for t in range(1, 4):
            tables = {}
            for f in range(65536):
                h = sum(1 << y for y in range(4) if (f & blocks[y]).bit_count() > t)
                missing = sum(1 << e for e, hit in enumerate(one) if not hit & h)
                # The missing set is empty by definition off the heavy column.
                tables[f] = h, (missing if h >> d & 1 else 0)
            for z in range(4):
                point = 1 << (4*d + z)
                # The equality disjunct fixes the extra bits. Other solutions
                # realize every setting of those bits.
                sat = []
                for x in range(8):
                    row = point
                    for y in range(4):
                        endpoints = 0
                        for e, edge in enumerate(edges):
                            if y & a & (1 << e):
                                endpoints |= edge
                        if endpoints and x & endpoints == endpoints:
                            row |= blocks[y]
                    assert row == point or conflict[x]
                    sat.append(row)
                for f, (h, missing) in tables.items():
                    pairs += 1
                    if not f & point:
                        assert all(not f & sat[x] for x in range(8) if not conflict[x])
                        continue
                    good = bool(h >> d & 1)
                    heavy += good
                    light += not good
                    for x in (3, 6, 7):
                        selected = sat[x] & f
                        if any((selected & u).bit_count() > t for u in blocks):
                            continue
                        mixed += selected.bit_count() > t
                        if conflict[x] & ~missing:
                            assert not good
                            failure += 1
    assert min(heavy, light, mixed, failure) > 0
    print("pairs, heavy at center, light at center", pairs, heavy, light)
    print("local but not global, false conclusions without heaviness", mixed, failure)


if __name__ == "__main__":
    covers()
    images()
    padded()
