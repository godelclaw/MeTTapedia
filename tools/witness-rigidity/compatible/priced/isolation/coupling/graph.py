"""Independent check of graph assembly, assignment, prices and gap arithmetic."""

from fractions import Fraction as F
from itertools import product


WORDS = list(product(range(4), repeat=3))


def permute(blocks):
    image = list(WORDS)
    for block in blocks:
        if not block:
            continue
        strings = list(product(range(4), repeat=len(block)))
        high = sorted(strings, key=lambda x: -x.count(0))
        low = sorted(strings, key=lambda x: x.count(0))
        translate = dict(zip(high, low))
        for index, x in enumerate(image):
            z = list(x)
            u = tuple(x[i] for i in block)
            for i, t in zip(block, translate[u]):
                z[i] = t
            image[index] = tuple(z)
    assert sorted(image) == WORDS
    return image


def check(edges, owner):
    neighbors = [set() for _ in range(6)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    lower = F(0)
    permutations = []
    for part in range(max(owner)+1):
        inside = {i for i in range(6) if owner[i] == part}
        right = sorted(inside.intersection(range(3, 6)))
        external = set().union(*(neighbors[i] for i in right)) - inside
        enlarged = external | inside
        degree = sum(len(neighbors[j]) for j in right)
        induced = sum(i in enlarged and j in enlarged for i, j in edges)
        assert degree <= induced
        free = set(external)
        blocks = []
        for j in right:
            block = sorted(neighbors[j] & free)
            blocks.append(block)
            free.difference_update(block)
            m = len(block)
            q = F(3, 4)
            lower += min(F(m, 4), F(m, 4)-1+2*q**m) * q**(len(neighbors[j])-m)
        assert not free
        permutations.append(permute(blocks))

    def draw(x):
        left = [a == 0 for a in x]
        return left + [not any(left[i] for i in neighbors[j]) for j in range(3, 6)]

    def score(y):
        return sum(y[i] and y[j] for i, j in edges)

    total = 0
    for t, x in enumerate(WORDS):
        y = [draw(permutations[owner[i]][t])[i] for i in range(6)]
        assert y[:3] == draw(x)[:3] and score(draw(x)) == 0
        assert 2*score(y) == sum(y[i]*y[j] for i in range(6) for j in neighbors[i])
        total += score(y)
    assert total >= lower*len(WORDS)
    return total > lower*len(WORDS)


def main():
    parts = [(0, 0, 0, 1, 1, 1), (0, 1, 2, 0, 1, 2),
             (0, 0, 1, 1, 2, 2), (0, 0, 0, 0, 0, 0)]
    pairs = list(product(range(3), range(3, 6)))
    strict = cases = 0
    for mask in range(512):
        edges = [e for k, e in enumerate(pairs) if mask >> k & 1]
        for owner in parts:
            strict += check(edges, owner)
            cases += 1
        # A change in one coin can change its own site plus its neighbors.
        for i in range(3):
            assert 1 + sum(a == i for a, _ in edges) <= 4

    loss = F(1, 20_000_000) + F(40002, 40000) + F(100, 40000)
    assert loss <= F(1003, 1000)
    mean = F(77637, 200000) - F(13055, 1000000)*loss
    assert mean > F(37508, 100000)
    assert F(10100**2, 2) / (2 * F(8, 100000)**2) < 4*10**15
    print(cases, "graph partitions,", cases*len(WORDS), "assemblies,",
          strict, "strict incidence estimates")


if __name__ == "__main__":
    main()
