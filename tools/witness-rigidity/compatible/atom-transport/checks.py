"""Integer tests for the stability and concentration estimates."""

from collections import Counter, deque
from itertools import product
from random import Random


def labels(z, n):
    l, b, x = z
    a = (l, (x + 1 - b) % 3)
    c = (l, (x + 2 - 2 * b) % 3)
    if x == 2 and l:
        return a, c, ("step", l - 1, 1 - b)
    if x != 2 and l < n:
        return a, c, ("step", l, b)
    return a, c, ("end", l, x)


def matches(p, q, obs):
    # After common states are cancelled every pair agrees at most once.
    # Maximize the mass on this bipartite graph by integral augmentations.
    graph = {}

    def add(i, j, w):
        graph.setdefault(i, {})[j] = w
        graph.setdefault(j, {})[i] = 0

    for x in p:
        add("s", x, p[x])
        for y in q:
            if any(u == v for u, v in zip(obs[x], obs[y])):
                add(x, y, min(p[x], q[y]))
    for y in q:
        add(y, "t", q[y])
    flow = 0
    while True:
        parent = {"s": None}
        queue = deque(["s"])
        while queue and "t" not in parent:
            i = queue.popleft()
            for j, w in graph.get(i, {}).items():
                if w and j not in parent:
                    queue.append(j)
                    parent[j] = i
        if "t" not in parent:
            return flow
        path, j = [], "t"
        while j != "s":
            path.append((parent[j], j))
            j = parent[j]
        delta = min(graph[i][j] for i, j in path)
        for i, j in path:
            graph[i][j] -= delta
            graph[j][i] += delta
        flow += delta


def test(n, p, q):
    obs = {z: labels(z, n) for z in product(range(n+1), range(2), range(3))}
    m = p.total()
    assert m == q.total() > 0
    a, b = p - q, q - p
    common = 3 * a.total() - matches(a, b, obs)
    private = 0
    for i in range(3):
        d = Counter()
        for x in obs:
            d[obs[x][i]] += p[x] - q[x]
        private += (+d).total()
    loss = 2 * m - common + private
    peak = max(max(p[x], q[x]) for x in ((n, 0, 2), (n, 1, 2)))
    assert m <= 6 * (peak + loss)
    cap = max(max(p.values()), max(q.values()))
    if cap < 2 ** n:
        assert m <= (6 * cap + 6) * loss
    for k in range(n + 1):
        if 72 * 2 ** k * loss <= m:
            assert 3 * (k+1) <= min(len(+p), len(+q))
    base = 3 * (2 ** (n+1) - 1)
    dist = min(sum(abs(w[x] * base - (m * 2 ** x[0] if x[1] == side else 0))
                   for side, w in enumerate(pair) for x in obs) for pair in ((p, q), (q, p)))
    assert dist <= 24 * loss * base
    return loss


def populations(n, k):
    return [Counter({(l, b, x): 2 ** (l - n + k)
                     for l in range(n-k, n+1) for x in range(3)}) for b in (0, 1)]


if __name__ == "__main__":
    rng = Random(31)
    for n in range(21):
        for k in range(n + 1):
            assert test(n, *populations(n, k)) == int(k < n)
    print("verified 231 geometric examples")
    for n in range(1, 11):
        points = list(product(range(n+1), range(2), range(3)))
        for _ in range(100):
            p, q = populations(n, n)
            for w in (p, q):
                for _ in range(rng.randrange(1, 16)):
                    w[rng.choice(list(+w))] -= 1
                    w[rng.choice(points)] += 1
            test(n, p, q)
            m = rng.randrange(1, 51)
            test(n, Counter(rng.choices(points, k=m)), Counter(rng.choices(points, k=m)))
    print("verified 1000 perturbations and 1000 random pairs")
