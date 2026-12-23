"""Cross-check raw histograms, static rounding, and paths in the integer box."""

from collections import defaultdict, deque
from itertools import product
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).parent.parent / "diagonal-repair/checks.py"))


def canonical(table, k, v):
    return tuple((k if a == b else k-v[0]) if i == 0 else v[i]*(a == b)
                 for a in range(2) for i, b, _ in table)


def dist(v, w):
    return sum(abs(a-b) for a, b in zip(v, w))


def gaps(v):
    return [abs(b-2*a) for a, b in zip(v, v[1:])]


def raw(n, k):
    table = previous["labels"](n)
    first = {w: r[:2]+(None,) for w, r in table.items()}
    third = [[i for i, row in enumerate(table.values()) if row[2] == label]
             for label in set(row[2] for row in table.values())]
    size = len(table)

    def errors(pair):
        return [abs(sum(pair[i]-pair[size+i] for i in g)) for g in third]

    left, solutions = defaultdict(list), {}
    for readings, p in previous["sublists"](first, 0, k):
        left[readings].append(p)
    for readings, q in previous["sublists"](first, 1, k):
        for p in left.get(readings, []):
            z = p + q
            v = tuple(p[i]-q[i] for i in range(0, size, 6))
            y = canonical(table, k, [max(a, 0) for a in v])
            assert all(a <= b for a, b in zip(z, y))
            assert all(a <= b for a, b in zip(errors(y), errors(z)))
            assert sorted(x for x in errors(z) if x) == sorted(x for x in gaps(v)*2 if x)
            solutions[z] = (v, y)
    for a, (v, y) in solutions.items():
        assert solutions[y][1] == y
        for b, (w, u) in solutions.items():
            if a > b:
                continue
            assert dist(y, u) <= 6*dist(v, w) <= dist(a, b)
    print(n, k, len(solutions), "feasible pairs and all mutual distances")


def connected(n, r):
    # Include every combination of backwards and forwards ticks in the box.
    final = tuple(2**i for i in range(n+1))
    start = (0,)*(n+1)
    queue, seen = deque([start]), {start}
    while queue:
        v = queue.popleft()
        if v == final:
            return True
        for i, a in enumerate(v):
            for d in (-1, 1):
                if not 0 <= a+d <= final[i]:
                    continue
                w = v[:i] + (a+d,) + v[i+1:]
                if w not in seen and sum(gaps(w)) <= r:
                    queue.append(w)
                    seen.add(w)
    return False


def schedule(n):
    if n == 0:
        yield 0
    elif n == 1:
        yield from [1, 0, 1]
    else:
        for j in range(4):
            if j == 2:
                yield 0
            for i in schedule(n-2):
                if i == 0 and j == 1:
                    yield 1
                yield i+2
                if i == 0 and j == 2:
                    yield 1


def check(n, k):
    end = [k*2**i for i in range(n+1)]
    v, peak, seen = [0]*(n+1), 0, set()
    for _ in range(k):
        for i in schedule(n):
            v[i] += 1
            g = gaps(v)
            assert max(g, default=0) <= 1
            peak = max(peak, sum(g))
            seen.add(v[-1])
    assert v == end and len(seen - {0}) == v[-1]
    assert peak == ((n+1)//2+1 if n >= 2 else n)


def static(n, k):
    # Minimize backwards over all prefix choices at each prescribed count.
    price = [0]*(k+1)
    for i in range(1, n+1):
        price = [min(v+abs(c-2*j) for j, v in enumerate(price))
                 for c in range(k*2**i+1)]
    target = sum(4**i for i in range((n+1)//2))
    assert max(price) == price[target] == (n+1)//2


if __name__ == "__main__":
    raw(1, 1)
    raw(2, 1)
    for n in range(10):
        r = (n+1)//2
        assert connected(n, r+1)
        assert connected(n, r) == (n < 2)
        static(n, 1)
        static(n, 3)
    print("static optima and bidirectional reachability through 10 layers")
    for n in range(15):
        for k in (1, 2, 3):
            check(n, k)
    check(19, 1)
    print("schedules through 15 layers and the 120-state instance")
