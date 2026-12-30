"""Optimize possible tails for every uniform first family through five sites and selected ranks on six."""
from itertools import combinations
from math import comb


def masks(n, k):
    for subset in combinations(range(n), k):
        yield sum(1 << i for i in subset)


def price(domain, g, a):
    """Minimum core sites in any blocker of the other rows."""
    y = domain ^ a
    z = y
    cost = y.bit_count()
    while z:
        if all(z & b for b in g if b != a):
            cost = min(cost, z.bit_count())
        z = (z-1) & y
    return cost if len(g) > 1 else 0


def envelope(t, d):
    p = t*(d+1)//(t+1)
    load = [comb(m, t)*(d-m) for m in range(d+1)]
    h = max(load)
    opt = [m for m in range(d+1) if load[m] == h]
    assert opt == ([p-1, p] if t*(d+1) == p*(t+1) else [p])
    for m in range(t, d):
        assert t*(load[m+1]-load[m]) == comb(m, t-1)*(t*(d+1)-(t+1)*(m+1))
        if m < p and m not in opt:
            assert t*(h-load[m]) >= m
        if m > p:
            assert t*(h-load[m]) >= p*(m-p)
    assert max(a+m for m, a in enumerate(load)) == h+p
    return h+p


def main():
    checks = ties = complete = 0
    for t in range(2, 14):
        for d in range(2*t, 151):
            envelope(t, d)
            checks += 1
            ties += t*(d+1) % (t+1) == 0
    seen = set()
    count = tested = 0
    smallest = {}
    for n in range(2, 7):
        u = (1 << n)-1
        for t in range(2, n+1):
            rows = list(masks(n, t))
            if n == 6 and t == 3:
                continue
            for code in range(1, 1 << len(rows)):
                g = [a for j, a in enumerate(rows) if code >> j & 1]
                used = 0
                for a in g:
                    used |= a
                if used != u:
                    continue
                count += 1
                costs = [price(u, g, a) for a in g]
                if g == rows:
                    assert all(c == n-t for c in costs)
                    complete += 1
                if len(g) == len(rows)-1:
                    assert all(c == n-t for c in costs)
                for d in range(max(t+max(costs), 2*t+1), 2*t+9):
                    peak = t*(d+1)//(t+1)
                    target = peak+comb(peak, t)*(d-peak)
                    best = n+len(g)*(d-t)-sum(costs)
                    tested += 1
                    if g != rows:
                        smallest[t, d] = min(smallest.get((t, d), target), target-best)
                        if best >= target:
                            key = (n, t, d, best-target)
                            assert key in {(5, 2, 5, 0), (6, 2, 5, 0)}
                            deg = sorted(sum(bool(a & (1 << i)) for a in g) for i in range(n))
                            seen.add((n, tuple(deg)))
                    else:
                        assert best <= target
    assert (5, (2,)*5) in seen and (6, (1, 1, 1, 1, 2, 2)) in seen
    print("exceptions", sorted(seen))
    print(checks, "envelopes,", ties, "ties,", count, "families,", complete,
          "complete,", tested, "budget tests, minimum noncomplete gap", min(smallest.values()))


if __name__ == "__main__":
    main()
