"""Directly enumerate retained sublists and their agreement and edit graphs."""

from collections import defaultdict, deque
from itertools import product
from pathlib import Path
from runpy import run_path

labels = run_path(str(Path(__file__).parent.parent / "layer-transport/checks.py"))["labels"]


def sublists(table, side, k):
    caps = [k * 2**l if b == side or l == 0 else 0 for l, b, _ in table]
    groups = [[x for x, row in enumerate(table.values()) if row[i] == label]
              for i in range(3) for label in set(row[i] for row in table.values())]
    for v in product(*(range(c+1) for c in caps)):
        yield tuple(sum(v[x] for x in g) for g in groups), v


def retentions(table, k):
    left = defaultdict(list)
    for readings, v in sublists(table, 0, k):
        left[readings].append(v)
    for readings, w in sublists(table, 1, k):
        for v in left.get(readings, []):
            yield v + w


def segment(table, k, j):
    return tuple(2**l*j*(b == a) + (k-j)*(l == 0)
                 for a in range(2) for l, b, _ in table)


def shortest(vertices, edges, start, end, budget):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        if v == end:
            return distance[v]
        for w in vertices:
            if w not in distance and edges[v, w] <= budget:
                distance[w] = distance[v] + 1
                queue.append(w)


def check(n, k):
    table = labels(n)
    pairs = sorted(retentions(table, k), key=sum, reverse=True)
    maximal = []
    for v in pairs:
        if not any(all(a <= b for a, b in zip(v, w)) for w in maximal):
            maximal.append(v)
    assert maximal == [segment(table, k, j) for j in reversed(range(k+1))]
    assert sum(pairs[0]) > sum(pairs[1])
    jump = 6 * (2**(n+1)-1)
    assert sum(maximal[0]) == k*jump and sum(maximal[-1]) == 12*k
    edges = {(i, j): sum(abs(a-b) for a, b in zip(v, w))
             for i, v in enumerate(pairs) for j, w in enumerate(pairs)}
    vertices = range(len(pairs))
    for budget in set(edges.values()):
        length = shortest(vertices, edges, pairs.index(maximal[-1]), 0, budget)
        speed = budget // jump
        assert length == ((k+speed-1)//speed if speed else None)
    print(n, k, len(pairs), "pairs,", len(maximal), "maximal, jump", jump)


if __name__ == "__main__":
    for n, k in [(1, 1), (1, 2), (2, 1)]:
        check(n, k)
    for n in range(1, 21):
        table = labels(n)
        k = 17
        path = [segment(table, k, j) for j in range(k+1)]
        for j, v in enumerate(path):
            for i, w in enumerate(path):
                assert sum(abs(a-b) for a, b in zip(v, w)) == 6*(2**(n+1)-1)*abs(i-j)
    print("segment distances verified on 2 through 21 layers")
