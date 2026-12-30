"""Exhaust shortfall, protected targets and the first failure of additivity."""
from math import comb


def masks(n):
    return range(1 << n)


def words(f, n):
    return [d for d in masks(n) if f >> d & 1]


def missed(n, r, g):
    q = n // r
    return sum(1 << t for t in masks(n) if
               sum((t >> (r*i)) % (1 << r) == 0 for i in range(q)) >= g)


def check(n, families):
    all_words = (1 << (1 << n))-1
    s = (1 << n)-1
    lower = [sum(1 << d for d in masks(n) if not d & ~x) for x in masks(n)]
    labels = [[sum(1 << d for d in masks(n) if d & a == 1 << i) for i in range(n)]
              for a in masks(n)]
    by_size = [[sum(comb(n - d.bit_count(), j) for j in range(t)) for d in masks(n)]
               for t in range(n+1)]
    data = {}
    for family in families:
        targets = words(family, n)
        full = sum(1 << (n - t.bit_count()) for t in targets)
        inside = [t for t in targets if all(t | (1 << i) in targets for i in range(n))]
        required = max((i for i in range(n+1) if all(
            t in targets or t.bit_count() > i for t in masks(n))), default=0)
        data[family] = full, inside, required, targets
    first = {v: None for v in families}
    seconds = {v: [] for v in families}
    for f in masks(1 << n):
        deleted = all_words ^ f
        holes = words(deleted, n)
        row = []
        for a in masks(n):
            available = (f & lower[s ^ a]).bit_count()
            if available:
                hit = sum(1 << i for i in range(n) if f & labels[a][i])
                row.append((available, lower[a] & sum(
                    1 << t for t in masks(n) if hit & ~t == 0)))
        for v, (full, inside, required, targets) in data.items():
            deficit = full - sum(u for u, menu in row if v & menu)
            lost = lambda t: (deleted & lower[s ^ t]).bit_count()
            additive = sum(map(lost, targets))
            assert sum(map(lost, inside)) <= deficit <= additive
            assert sum(lost(t) for t in targets if n - t.bit_count() > len(holes)) <= deficit
            assert sum(by_size[required][d] for d in holes) <= deficit
            if deficit < additive:
                if first[v] is None or len(holes) < first[v]:
                    first[v] = len(holes)
            if deficit == 1 and required >= 1:
                seconds[v].append(holes)
    for v, (_, _, required, ts) in data.items():
        if s not in ts:
            assert first[v] == min((n - t.bit_count() for t in ts), default=None)
        if n >= 3 and required:
            assert seconds[v] == [[s]]
    print("sites, pairs, families with nonadditive costs, smallest loss-one examples",
          n, len(data)*(1 << (1 << n)), sum(x is not None for x in first.values()),
          min((x for x in seconds.values() if x), default=[]))
    return first


if __name__ == "__main__":
    for n in range(4):
        check(n, masks(1 << n))
    tests = {(r, g): missed(4, r, g) for r in (1, 2, 4) for g in range(1, 4//r+1)}
    first = check(4, set(tests.values()))
    for (r, g), v in tests.items():
        assert first[v] == r*g
    print("sites per label, threshold, first failure",
          [(r, g, first[v]) for (r, g), v in tests.items()])
