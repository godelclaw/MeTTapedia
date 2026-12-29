"""Direct cut and witness tests, with ambiguous and invalid examples."""
from itertools import combinations, product
from random import Random


def splices():
    rng = Random(2472)
    checks = 0
    for n in range(2, 10):
        for _ in range(12):
            cut = rng.randrange(1 << n)
            edges = [(i, j) for i in range(n) for j in range(n)
                     if (cut >> i) & 1 and not (cut >> j) & 1 and rng.randrange(3)]
            edges += [(i, j) for i, j in combinations(range(n), 2)
                      if not ((cut >> i ^ cut >> j) & 1) and not rng.randrange(4)]
            masks = [(1 << i) | (1 << j) for i, j in edges]

            def good(x):
                return all(x & e != e for e in masks)

            for h in range(1, n//2 + 1):
                for batch in combinations(edges, h):
                    if any(not (cut >> i) & 1 or (cut >> j) & 1 for i, j in batch):
                        continue
                    u = sum(1 << i for i in set(sum(batch, ())))
                    if u.bit_count() != 2*h or sum(e & u == e for e in masks) != h:
                        continue
                    xs = [sum(1 << p[b] for p, b in zip(batch, choice))
                          for choice in product((0, 1), repeat=h)]
                    assert all(map(good, xs))
                    for x, z in combinations(xs, 2):
                        assert not (good(x & cut | z & ~cut) and good(z & cut | x & ~cut))
                        checks += 1
    # A crossing matching alone allows an edge on the left.
    crossing = [0b0101, 0b1010]
    full = crossing + [0b0011]
    choices = [0b0011, 0b1001, 0b0110, 0b1100]
    assert all(x & e != e for x in choices for e in crossing)
    assert sum(all(x & e != e for e in full) for x in choices) == 3
    return checks


def ambiguity():
    # Input is (left bit, right bit). A mask gives the four predicate values.
    inputs = range(4)
    filters = range(1, 8)
    legal = 0b0111
    total = forced = valid = no_anchor = 0
    for f in product(range(16), repeat=3):
        live = [sum(((m >> x) & 1) << j for j, m in enumerate(f)) for x in inputs]
        if not all(live):
            continue
        width = [1 if (m & 3) == (m >> 2) else 2 for m in f]
        succeeds = {c: sum(((v & c).bit_count() == 1) << x for x, v in enumerate(live))
                    for c in filters}
        anchors = [d for d in range(3) if f[d] == 15 and
                   all(v == 1 << d for v in live[:3])]
        for cols in combinations(filters, 3):
            total += 1
            if any(succeeds[c] & legal and succeeds[c] & 8 for c in cols):
                continue
            for d in anchors:
                for c in cols:
                    if c >> d & 1:
                        assert any(j != d and (c >> j) & 1 and width[j] > 1 for j in range(3))
                        forced += 1
            if not all(any((v & c).bit_count() == 1 for c in cols) for v in live):
                continue
            cost = 0
            for c in cols:
                if succeeds[c] & legal:
                    cost += 2 ** sum(w == 2 and (c >> j) & 1 for j, w in enumerate(width))
            assert cost >= 2
            valid += 1
            no_anchor += not anchors
    return total, forced, valid, no_anchor


def messages():
    # Tight additive cost for a matching with a common side channel.
    checks = 0
    for t in range(1, 8):
        mask = (1 << t)-1
        for a in range(t+1):
            shared = (1 << a)-1
            for w in range(1, t+1):
                local = [mask & (((1 << w)-1) << i) for i in range(a, t, w)]
                for left in range(1 << t):
                    msg = (left & shared, *(left & part for part in local))
                    for right in range(1 << t):
                        assert any(v & right for v in msg) == bool(left & right)
                        checks += 1
                assert a + w*len(local) >= t
                assert not local or a + w*(len(local)-1) < t
    return checks


if __name__ == "__main__":
    print(splices(), "fooling pairs")
    print(ambiguity(), "lists, incident constraints, valid decoders, without common anchor")
    print(messages(), "matching evaluations")
