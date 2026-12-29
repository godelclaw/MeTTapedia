"""Directly count all types of live edges and all retained ordered stars."""
from itertools import permutations, product

from crossings import subsets


def enumerate_counts():
    n = 4
    vertices = set(range(n))
    pairs = list(permutations(range(3), 2))
    inputs = stars = duplicates = internal = split = touched = triples = 0
    for g in subsets(list(product(range(2), range(2, n)))):
        arcs = g | {(v, u) for u, v in g}
        nb = [{j for i, j in arcs if i == v} for v in range(n)]
        for row in product(range(8), repeat=n):
            # All sites are live. Each bit in the mask is one of three blocks.
            k = {i for i in vertices if not row[i]}
            if 2*len(k) > n or any(i in k and j in k for i, j in arcs):
                continue
            inputs += 1
            r = {i for i in vertices if row[i].bit_count() >= 2}
            shared = [{i for i in vertices if row[i] == (1 << a | 1 << c)}
                      for a, c in pairs]
            assert sum(map(len, shared)) == 2*len(r) - 2*row.count(7)
            triples += row.count(7)
            p = [{i for i in vertices if row[i] == 1 << a} for a in range(3)]
            centers = [{i for i in k if nb[i] & pool} for pool in p]
            length = sum(map(len, centers))
            i_count = sum(i in pool and j in pool for pool in p for i, j in arcs)
            skipped = sum(i in k and j in pool for pool in p for i, j in arcs)
            cross = sum(i in p[a] and j in p[c] for a, c in pairs for i, j in arcs)
            charged = sum(i in r or j in r for i, j in arcs)
            assert i_count + 2*skipped + cross + charged == len(arcs)
            assert 100*(i_count + 2*skipped) <= 200*length + 202*n
            h = 0
            for a, c in pairs:
                used = set()
                for i in centers[a] & centers[c]:
                    u, v = min(nb[i] & p[a]), min(nb[i] & p[c])
                    if min(nb[u] & centers[c]) != i or min(nb[v] & centers[a]) != i:
                        duplicates += 1
                        continue
                    assert not {u, v} & used and u != v
                    used.update((u, v))
                    h += 1
            assert 68*length <= h + 599*n
            assert 3400*len(arcs) <= 680000*len(r) + 3400*cross + 100*h + 66768*n
            internal += i_count
            split += cross
            stars += h
            touched += charged
    print(inputs, stars, duplicates, internal, split, touched, triples)
    assert min(stars, duplicates, internal, split, touched, triples) > 0


if __name__ == "__main__":
    # The supporting line is tight at both integer degrees.
    for d in range(101):
        assert d*(d-1) >= 68*d-1190
        assert (d*(d-1) == 68*d-1190) == (d in (34, 35))
    enumerate_counts()
