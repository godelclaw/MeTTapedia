"""Check point collisions, paired costs and every triangle, also over four elements."""

from collections import Counter
from itertools import combinations, permutations, product


def check(q):
    field = range(q)

    def add(a, b):
        return a ^ b if q == 4 else (a + b) % q

    def mul(a, b):
        if q != 4:
            return (a * b) % q
        # Coefficients in ascending degree.  X^2 = X + 1.
        t = (a if b & 1 else 0) ^ (2 * a if b & 2 else 0)
        return t ^ (7 if t & 4 else 0)

    for x in range(1, q):
        assert len({mul(x, y) for y in field}) == q

    def label(i, j, p):
        a, b, c = p
        return add(a, add(mul(b, add(i, j)), mul(c, mul(i, j))))

    pts = list(product(field, repeat=3))
    pairs = list(combinations(field, 2))
    directions = list(permutations(field, 2))
    labels = {(i, j): [label(i, j, p) for p in pts] for i, j in directions}
    for tags in labels.values():
        assert sorted(Counter(tags).values()) == [q*q] * q
    triangles = 0
    for i, j, k in combinations(field, 3):
        assert len(set(zip(labels[i, j], labels[j, k], labels[k, i]))) == q**3
        triangles += 1

    # No classification by polynomial coefficients. Recover a two-coloring
    # directly from the connected components of the collision graph.
    counts = Counter()
    for a, b in combinations(range(len(pts)), 2):
        adj = [set() for _ in field]
        edges = [(i, j) for i, j in pairs if labels[i, j][a] == labels[i, j][b]]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        if max(map(len, adj)) > 1:
            assert max(map(len, adj)) == len(edges) == q - 1
            counts["stars"] += 1
        else:
            counts["matchings"] += 1
        bit = {}
        for i in field:
            if i in bit:
                continue
            bit[i] = 0
            todo = [i]
            while todo:
                u = todo.pop()
                for v in adj[u]:
                    if v not in bit:
                        bit[v] = 1 - bit[u]
                        todo.append(v)
                    assert bit[u] != bit[v]

        for i, j in edges:
            for coin, direction in product((0, 1), (-1, 1)):
                def cost(u):
                    skew = 19 * direction * (1 - 2*bit[u])
                    return skew + (2 if bit[u] == coin else -1)
                assert cost(i) + cost(j) == 1
                counts["ordered tests"] += 1
    print(q, len(directions)*q, triangles, dict(counts))


if __name__ == "__main__":
    for size in (2, 3, 4, 5, 7):
        check(size)
