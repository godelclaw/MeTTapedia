"""Direct checks of the odd-degree supports and the eight-cycle certificate."""

from itertools import product


def feasible(edges, w):
    neigh = 0
    for i, j in edges:
        neigh ^= (w >> i & 1) << j
        neigh ^= (w >> j & 1) << i
    return w & ~neigh == 0


def fixed(edges, w, s):
    if w & ~s:
        return False
    failure = w
    for i, j in edges:
        failure ^= (w >> i & 1) << j
        failure ^= (w >> j & 1) << i
    return failure & s == 0


def test_cycle():
    edges = [(i, (i+1) % 8) for i in range(8)]
    vector = [(1 << i) | (1 << j) for i, j in edges]
    odd = {w for w in range(256) if feasible(edges, w)}
    spaces = [{w for w in range(256) if fixed(edges, w, s)} for s in range(256)]
    assert set.union(*spaces) == odd
    assert max(map(len, spaces)) == 4

    # Check every clique containing zero by enumeration of its possible extensions.
    pairs = [(u, v) for u, v in product(odd - {0}, repeat=2) if u < v and u ^ v in odd]
    triples = [(u, v, w) for (u, v), w in product(pairs, odd)
               if v < w and u ^ w in odd and v ^ w in odd]
    assert triples
    for u, v, w in triples:
        assert u ^ v == w
        assert not any(w < t and u ^ t in odd and v ^ t in odd and w ^ t in odd for t in odd)
    def tag(w):
        return ((w >> 1 ^ w >> 3 ^ w >> 7) & 1, (w >> 5 ^ w >> 7) & 1)

    assert {w for w in odd if tag(w) == (0, 0)} == {0, 27}
    assert {w for w in odd if w ^ 27 in odd} == {0, 3, 24, 27}
    assert all((tag(u), u & 1) != (tag(u ^ w), (u ^ w) & 1)
               for u in range(256) for w in odd - {0})
    k = [0]*256
    k[0] = 12
    for i, e in enumerate(vector):
        k[e] += 3
        k[e ^ vector[(i+3) % 8]] += 2
        if i < 4:
            k[e ^ vector[i+4]] += 1
    assert {i for i in range(256) if k[i]} == odd
    eigen = [sum(t*(-1)**((u & w).bit_count()) for w, t in enumerate(k)) for u in range(256)]
    assert min(eigen) == 0 and sum(k) == eigen[0] == 56
    # Removing the single-edge terms leaves a weaker valid bound.
    # Removing either family of double-edge terms breaks positivity.
    for j, expected in ((1, -4), (2, -8), (3, 0)):
        less = [0 if t == j else t for t in k]
        assert min(sum(t*(-1)**((u & w).bit_count()) for w, t in enumerate(less))
                   for u in range(256)) == expected
    assert (14**8 + 3**8 - 1)//3**8 == 224934
    print(len(odd), "differences,", len(triples), "maximum cliques through zero", sorted(set(eigen)))


if __name__ == "__main__":
    test_cycle()
