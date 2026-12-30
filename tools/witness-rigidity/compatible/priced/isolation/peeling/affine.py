"""Direct optimization over all nonempty affine subspaces of small binary cubes."""
from itertools import product
from math import comb
from peeling import subsets


def affine_families(n):
    # Choose the pivot set and enumerate all reduced row echelon bases uniquely.
    s = 2**n-1
    for pivots in range(s+1):
        outside = s ^ pivots
        rows = [1 << i for i in range(n) if pivots & (1 << i)]
        choices = [[i | d for d in subsets(outside & -i)] for i in rows]
        for basis in product(*choices):
            span = [0]
            for b in basis:
                span += [v ^ b for v in span]
            is_face = all(v.bit_count() == 1 for v in basis)
            for representative in subsets(outside):
                yield {v ^ representative for v in span}, is_face


def check(n):
    ls = range(1, (n+1)//2)
    families = {l: {i for i in range(2**n) if i == 0 or i.bit_count() >= n-l} for l in ls}
    even = {i for i in range(2**n) if i.bit_count() % 2 == 0}
    count = faces = 0
    best = {l: 2**n for l in ls}
    face_best = dict(best)
    for g, is_face in affine_families(n):
        count += 1
        faces += is_face
        for l, f in families.items():
            d = len(g ^ f)
            best[l] = min(best[l], d)
            if is_face:
                face_best[l] = min(face_best[l], d)
            graph_optimal = d == len(f)-comb(2*l, l)-2
            assert graph_optimal == (n == 2*l+1 and l % 2 == 1 and g == even)
    assert faces == 3**n
    # The number of affine subspaces in n dimensions equals the difference
    # of the total numbers of linear subspaces in dimensions n+1 and n.
    linear = [1]
    total = 1
    for k in range(1, n+2):
        linear = [1]+[linear[j]+2**(k-j)*linear[j-1] for j in range(1, k)]+[1]
        previous, total = total, sum(linear)
    assert count == total-previous
    for l, f in families.items():
        assert face_best[l] == len(f)-comb(2*l, l)
        assert best[l] == face_best[l]-2*(n == 2*l+1 and l % 2 == 1)
    print("sites, cosets, faces, best face and affine distances by missing ones",
          n, count, faces, [(l, face_best[l], best[l]) for l in ls])


if __name__ == "__main__":
    for n in range(3, 8):
        check(n)
