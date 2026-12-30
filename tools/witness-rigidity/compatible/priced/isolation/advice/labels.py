"""Direct truth tables for simultaneous reserves and unrestricted advice."""
from itertools import permutations, product
from math import comb


def one(weights, add):
    n = len(weights)
    span = [{0}]
    for g in weights:
        span += [s | {add(i, g) for i in s} for s in span]
    binary = all(add(g, g) == 0 for g in weights)
    r = len(span[-1])
    rank = r.bit_length()-1 if binary else r-1
    if binary:
        assert r == 1 << rank
    roots = [s for s in range(1 << n) if s.bit_count() <= rank]
    assert len(roots) == sum(comb(n, k) for k in range(min(n, rank)+1))
    costs = []
    for order in permutations(range(n)):
        cuts = [(1 << n)-1]
        for i in order:
            cuts.append(cuts[-1] ^ (1 << i))
        # Search all small subsets. Also check the total numbers of viable
        # reserve states (remaining reserve and extendible prefix sum).
        sizes = [s.bit_count() for s in roots
                 if all(span[u & s] == span[u] for u in cuts)]
        costs.append(min(sizes))
    for s in roots:
        states = sum(len(span[u]) for u in range(1 << n) if u & s == u)
        assert states <= 3**s.bit_count()
    return len(costs), int(min(costs) < max(costs)), int(max(costs) == rank)


def hidden():
    d, y, z = 1, 2, 4
    banks = [(d | z, y, z), (y, d | z, z)]
    rows = (d, d | y, d | y | z)
    for bank in banks:
        for row in range(1, 8):
            assert any((row & col).bit_count() == 1 for col in bank)
        for row in (rows[0], rows[-1]):
            for col in bank:
                if (row & col).bit_count() == 1:
                    assert bool(col & d) == (row == d)
    for row in rows:
        bit = int(bool(row & z))
        assert (row & banks[bit][0]).bit_count() == 1
        assert (row & banks[0][bit]).bit_count() == 1
    assert not any(all((row & c).bit_count() == 1 for row in rows) for c in banks[0])


if __name__ == "__main__":
    hidden()
    for m in (0, 3, 4, 5):
        cases = [one(v, (lambda x, y: (x+y) % m) if m else int.__xor__)
                 for v in product(range(m or 4), repeat=4)]
        print(m or "binary pair", "orders, varying costs, tight tables",
              *map(sum, zip(*cases)))
