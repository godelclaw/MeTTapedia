"""Exact coloring and packing, computed independently on short words."""
from functools import cache
from itertools import product


@cache
def opt(graph):
    @cache
    def solve(s):
        if not s:
            return 0, 0
        # The class containing the first word determines a smaller problem.
        i = (s & -s).bit_length()-1
        tail = s ^ (1 << i)
        free = tail & ~graph[i]
        chi, alpha = len(graph), solve(tail)[1]
        sub = free
        while True:
            if all(not (sub & graph[j]) for j in range(len(graph)) if (sub >> j) & 1):
                chi = min(chi, 1 + solve(tail ^ sub)[0])
                alpha = max(alpha, 1 + sub.bit_count())
            if not sub:
                return chi, alpha
            sub = (sub-1) & free
    return solve((1 << len(graph))-1)


def check(q, price, n):
    words = list(product(range(q), repeat=n))
    graph = [[0]*len(words) for _ in range(2)]
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            if i == j or any((a, b) not in price for a, b in zip(x, y)):
                continue
            c = sum(price[e] for e in zip(x, y))
            d = 2*c + sum(b*b-a*a for a, b in zip(x, y))
            if sorted(x) == sorted(y):
                assert d == 2*c
            for g, danger in zip(graph, (c <= 0, d <= 0)):
                if danger:
                    g[i] |= 1 << j
                    g[j] |= 1 << i
    (p, a), (r, b) = [opt(tuple(g)) for g in graph]
    k = len(set(tuple(sorted(x)) for x in words))
    assert k <= (n+1)**q
    assert min(p*a, r*b) >= q**n
    assert max(p, r) <= min(p, r)*k and max(a, b) <= min(a, b)*k
    return p, a, r, b


def main():
    total = distinct = 0
    for q, h in [(2, 4), (3, 2)]:
        arcs = [(a, b) for a, b in product(range(q), repeat=2) if a != b]
        for values in product([None, -1, 0, 1], repeat=len(arcs)):
            c = {(a, a): 0 for a in range(q)}
            c.update((e, v) for e, v in zip(arcs, values) if v is not None)
            v = [check(q, c, n) for n in range(h+1)]
            for n, (p, a, r, b) in enumerate(v):
                total += 1
                distinct += (p, a) != (r, b)
                for i in range(n+1):
                    for j, x in enumerate(v[n]):
                        y = v[i][j]*v[n-i][j]
                        assert x >= y if j % 2 else x <= y
    print(total, "table-length pairs,", distinct, "changed finite optima,",
          opt.cache_info().currsize, "distinct labelled conflict graphs")


if __name__ == "__main__":
    main()
