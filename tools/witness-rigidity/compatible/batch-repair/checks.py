"""Bottleneck paths by direct search and independent checks of the batch construction."""

from bisect import bisect_left, bisect_right
from itertools import product


def error(v):
    return [abs(y-2*x) for x, y in zip(v, v[1:])]


def threshold(n, r):
    if r == 0:
        return 2**(n+1)-1
    if r > (n+1)//2:
        return 1
    return 2**(1+max(0, n-2*r))


def states(n, k, r):
    def extend(v, remaining):
        if len(v) == n+1:
            yield v
            return
        lo = max(0, 2*v[-1]-remaining)
        hi = min(k*2**len(v), 2*v[-1]+remaining)
        for t in range(lo, hi+1):
            yield from extend(v+(t,), remaining-abs(t-2*v[-1]))

    for a in range(k+1):
        yield from extend((a,), r)


def distance(x, y):
    return sum(abs(a-b) for a, b in zip(x, y))


def connected(vertices, budget):
    # Sort on the fastest coordinate to skip provably distant candidates.
    v = sorted(vertices, key=lambda x: x[-1])
    last = [x[-1] for x in v]
    queue, seen = [0], {0}
    while queue:
        i = queue.pop()
        for j in range(bisect_left(last, last[i]-budget),
                       bisect_right(last, last[i]+budget)):
            if j in seen or distance(v[i], v[j]) > budget:
                continue
            if j == len(v)-1:
                return True
            seen.add(j)
            queue.append(j)
    return False


def sweep(n, r):
    if r == 1:
        left = [(0,)*(n+1)]
        for j in reversed(range(1, n+1)):
            left.append(tuple(2**(i-j) if i >= j else 0 for i in range(n+1)))
        return left + [tuple(2**i-z for i, z in enumerate(v)) for v in reversed(left)]
    path = []
    for j in range(4):
        for v in sweep(n-2, r-1):
            second = (0, v[0], 1+v[0], 2)[j]
            w = (j//2, second) + tuple(x+j*2**i for i, x in enumerate(v))
            if not path or path[-1] != w:
                path.append(w)
    return path


def check(n, r):
    path = sweep(n, r)
    assert path[0] == (0,)*(n+1) and path[-1] == tuple(2**i for i in range(n+1))
    peak = 0
    for v, w in zip(path, path[1:]):
        assert all(a <= b for a, b in zip(v, w))
        assert max(error(w)) <= 1 and sum(error(w)) <= r
        peak = max(peak, distance(v, w))
    assert peak == threshold(n, r)


if __name__ == "__main__":
    count = 0
    for k in (1, 2, 3):
        for n in range(2, 9 if k == 1 else 6):
            for r in range(min(5, (n+1)//2+2)):
                v = list(states(n, k, r))
                if n <= 3:
                    boxes = [range(k*2**i+1) for i in range(n+1)]
                    assert v == [x for x in product(*boxes) if sum(error(x)) <= r]
                b = threshold(n, r)
                assert not connected(v, b-1)
                assert connected(v, b)
                count += 1
    print(count, "exact reachability thresholds")
    count = 0
    for n in range(2, 17):
        for r in range(1, (n+1)//2+1):
            check(n, r)
            count += 1
    print(count, "monotone schedules through 17 layers")
    print("120 states, edit thresholds", [6*threshold(19, r) for r in range(12)])
