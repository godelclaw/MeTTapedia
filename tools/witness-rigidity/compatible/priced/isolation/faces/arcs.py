"""Direct enumeration of paired events and distance-layer obstructions."""
from itertools import product
from math import comb


def test_events():
    tries = strict = 0
    possible = list(product(range(2), range(2, 4)))
    for present in product((False, True), repeat=len(possible)):
        edges = [e for yes, e in zip(present, possible) if yes]
        m = len(edges)
        directions = {sum(1 << i for i, (a, b) in enumerate(edges) if x[a] and x[b])
                      for x in product((0, 1), repeat=4)}
        for q in (1, 2, 3):
            hist = [0] * (m + 1)
            for w in product(range(q), repeat=2*m):
                open_edges = sum(1 << i for i in range(m) if w[2*i] == w[2*i+1] == 0)
                count = max(s.bit_count() for s in directions if not (s & ~open_edges))
                hist[count] += 1
            for g in range(2*m + 1):
                t = g//2 + 1
                b = sum(hist[t:])
                assert b * q**(2*t) <= comb(m, t) * q**(2*m)
                strict += b * q**(2*t) < comb(m, t) * q**(2*m)
                tries += 1
    return tries, strict


def test_matching(q, m, g):
    # The graph is an induced matching. Each pair is ordered from one side.
    pairs = list(product(range(q), repeat=2))
    hits = 0
    for word in product(pairs, repeat=m):
        b = max(pairs, key=word.count)
        active = [i for i in range(m) if word[i] == b]
        assert 2 * len(active) > g
        old = sum(x != y for p in word for x, y in zip(p, b))
        same = []
        for vals in product(pairs, repeat=len(active)):
            alt = list(word)
            for i, p in zip(active, vals):
                alt[i] = p
            if sum(x != y for p in alt for x, y in zip(p, b)) == old:
                same.append(tuple(alt))
        assert same == [word]
        hits += 1
    return hits


def dimensions():
    cases = 0
    for e in [1, 3, 10, 10000, 10008, 10032, 800010000, 10**80]:
        r = ((800*e - 1).bit_length() + 1)//2
        q = 2**r
        assert 800*e <= q*q < 3200*e
        assert 2**(200*r) <= (3200*e)**100
        for g in range(51):
            n = (g+1)*e - 1
            t = g//2 + 1
            k = 2**(g//2)
            assert k*comb(50*n, t) < q**(2*t)
            cases += 1
    return cases


if __name__ == "__main__":
    print("events and strict inequalities", test_events())
    print("designated labelings", test_matching(2, 5, 2))
    print("paired dimensions", dimensions())
