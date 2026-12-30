"""Check the exact deficit identity, using explicit sites for every tail."""
from collections import Counter
from itertools import combinations
from math import comb


def system(t, d, m, mode):
    u = set(range(m))
    rows = {frozenset(a) for a in combinations(u, t)}
    tails = {a: {(a, i) for i in range(d-m)} for a in rows}
    if mode == "short":
        tails[min(rows, key=sorted)].discard((min(rows, key=sorted), 0))
    if mode == "overlap" and d > m:
        tails = {a: tail-{(a, 0)} | {("shared", 0)} for a, tail in tails.items()}
    blocks = {a: (u-a) | v for a, v in tails.items()}
    assert all(not a & b and t+len(b) <= d for a, b in blocks.items())
    if len(rows) <= 100:
        assert all(b & z for a, b in blocks.items() for z in rows if z != a)
    vertices = set().union(*blocks, *blocks.values())
    counts = Counter(x for v in tails.values() for x in v)
    collisions = sum(n-1 for n in counts.values())
    unused = sum(d-t-len(v) for v in blocks.values())
    load = comb(m, t)*(d-m)
    assert len(vertices)+unused+collisions == m+load
    assert (len(vertices) == m+load) == (
        all(len(a)+len(b) == d for a, b in blocks.items()) and
        all(n == 1 for n in counts.values()))
    return len(vertices)


def main():
    count = collisions = gaps = 0
    for t in range(1, 5):
        for d in range(t, 19):
            p = t*(d+1)//(t+1)
            target = p+comb(p, t)*(d-p)
            for m in range(t, d+1):
                count += 1
                v = system(t, d, m, "full")
                assert v <= target
                gaps += system(t, d, m, "short") < v
                collisions += system(t, d, m, "overlap") < v
                if m == p:
                    assert v == target
                if t >= 2 and d >= 2*t+1 and v == target:
                    assert m == p
                if t == 1:
                    assert (v == target) == (m in {p, d+1-p})
    print(count, "complete systems,", gaps, "losses to unused slots,",
          collisions, "losses to shared sites")


if __name__ == "__main__":
    main()
