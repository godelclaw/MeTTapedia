"""Direct half counts, full ladder masks and integral flow on both halves."""
from collections import Counter, deque
from fractions import Fraction
from itertools import product


def half():
    need = Counter()
    offer = Counter()
    for word in product(range(11), repeat=4):
        active = {i for i in range(4) if word[i] < 3}
        need[sum(1 << j for j in range(4) if any(abs(i-j) <= 1 for i in active))] += 1
        offer[sum(1 << j for j in range(4) if j not in active)] += 1
    best = Fraction()
    events = []
    checked = 0
    for event in range(1, 1 << 16):
        up = {i for i in range(16) if event >> i & 1}
        if any((i | (1 << j)) not in up for i in up for j in range(4)):
            continue
        checked += 1
        price = Fraction(sum(need[i] for i in up), sum(offer[i] for i in up))
        if price > best:
            best, events = price, []
        if price == best:
            events.append(up)
    assert best == Fraction(7473, 7168)
    assert events == [{7, 14, 15}]
    print(checked, "nonempty increasing tests,", best, "unique maximum")
    return best


def whole():
    edges = [(i, j) for i in range(8) for j in range(8)
             if i//4 != j//4 and abs(i%4-j%4) <= 1]
    assert len(edges) == 20
    need = Counter()
    offer = Counter()
    for x in range(256):
        y = 0
        for i, j in edges:
            if x >> i & 1:
                y |= 1 << j
        w = 3**x.bit_count() * 8**(8-x.bit_count())
        need[y] += w
        offer[x ^ 255] += w
    for t in range(256):
        a, b = [sum(n for x, n in c.items() if t & x == t) for c in (need, offer)]
        assert a <= b and (a == b) == (t == 0)
    return need, offer


def flow(need, offer, p, q):
    # Residual capacities between types represent whole copies of words.
    capacity = {}
    start, end = -1, 512
    total = sum(need.values())*q

    def link(a, b, weight):
        capacity.setdefault(a, {})[b] = weight
        capacity.setdefault(b, {})[a] = 0

    for a, n in need.items():
        link(start, a, n*q)
        for b in offer:
            if a & b == a:
                link(a, 256+b, total)
    for b, n in offer.items():
        link(256+b, end, n*p)
    result = 0
    while True:
        queue, parent = deque([start]), {start: None}
        while queue and end not in parent:
            i = queue.popleft()
            for j, r in capacity[i].items():
                if r > 0 and j not in parent:
                    queue.append(j)
                    parent[j] = i
        if end not in parent:
            return result
        path, j = [], end
        while j != start:
            path.append((parent[j], j))
            j = parent[j]
        change = min(capacity[i][j] for i, j in path)
        for i, j in path:
            capacity[i][j] -= change
            capacity[j][i] += change
        result += change


if __name__ == "__main__":
    price = half()**2
    d, s = whole()
    assert sum(d.values()) == sum(s.values()) == 11**8
    print("256 principal tests,", len(d), "demand types,", len(s), "supply types")
    q, p = price.denominator, price.numerator
    assert flow(d, s, p, q) == 11**8*q
    assert flow(d, s, p-1, q) < 11**8*q
    assert flow(d, s, 2, 1) == 11**8
    print("full price", price, "unserved at single use", 11**8-flow(d, s, 1, 1))
