"""Direct exact-one tests against the minimum permitted group cover."""
from itertools import combinations, product


def tests(rows):
    # A missing entry prohibits use. Prices are compared coordinatewise.
    for x in range(len(rows[0])):
        for b in product(range(2), repeat=2):
            yield sum(1 << i for i, row in enumerate(rows)
                      if row[x] is not None and all(u <= v for u, v in zip(row[x], b)))


def number(allowed, family):
    for k in range(len(allowed) + 1):
        for c in combinations(allowed, k):
            if all(not f or any(a & f for a in c) for f in family):
                return k
    raise AssertionError("no cover")


def direct(n, allowed, family):
    certs = set()
    raw = 0
    for d in range(n):
        for others in product(allowed, repeat=n - 1):
            placement = others[:d] + (0,) + others[d:]
            models = [(1 << d) | sum(1 << i for i, a in enumerate(placement) if a & f)
                      for f in family]
            mask = 0
            for col in range(1 << n):
                ok = all(bool(col >> d & 1) == (not f)
                         for f, m in zip(family, models) if (col & m).bit_count() == 1)
                cover = not (col >> d & 1) or all(
                    not f or any(a & f for i, a in enumerate(placement) if col >> i & 1)
                    for f in family)
                assert ok == cover
                raw += 1
                mask |= ok << col
            certs.add(mask)
    return certs, raw


if __name__ == "__main__":
    a, b, z = (1, 0), (0, 1), (0, 0)
    menus = [
        [(z, z), (z, None), (None, z)],
        [(a, b), (b, a), (a, a)],
        [(z, None, None), (None, z, None), (None, None, z)],
        [(a, b), (b, a), (z, None)],
        [(z, None), (None, None), (None, z)],
        [(None,), (None,), (None,)],
    ]
    limits = [tuple(i for i in range(8) if i.bit_count() <= k) for k in (1, 2, 3)]
    choices = limits + [(0, 1, 2, 4, 3)]
    checks = lists = 0
    for menu in menus:
        obs = set(tests(menu))
        tau = number(limits[0], obs)
        costs = []
        for allowed in choices:
            m = number(allowed, obs)
            costs.append(m)
            for n in range(1, 6):
                certs, raw = direct(n, allowed, obs)
                checks += raw
                for k in (1, 2):
                    failures = 0
                    for cols in product(range(1 << n), repeat=k):
                        query = 0
                        for c in cols:
                            query |= 1 << c
                        failures += not any(query & mask == query for mask in certs)
                        lists += 1
                    assert (failures == 0) == (n > k * m)
        assert costs[:3] == [(tau + k - 1) // k for k in (1, 2, 3)]
        if menu == menus[4]:
            assert costs == [2, 1, 1, 2]
        print("single, double, triple, restricted", costs)
    print(checks, "placement and column pairs,", lists, "lists")
