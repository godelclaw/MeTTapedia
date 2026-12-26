"""Finite controls for reachable paths, threshold counts and noncommuting rewards."""

from itertools import combinations, product


def subsets(s):
    for k in range(len(s) + 1):
        for d in combinations(s, k):
            yield frozenset(d)


def closure(edges, source, balance, limit):
    # Accumulator semantics, including zero-cost cycles.
    states = {(source, balance)}
    while True:
        more = {(v, b+c) for u, b in states for i, v, c in edges if u == i and b+c <= limit}
        if more <= states:
            return states
        states.update(more)


def paths():
    # A missing edge, a free edge and edges costing one or two.
    arcs = [(0, 1), (0, 2), (1, 2), (2, 1)]
    limit = 5
    comparisons = strict = 0
    for toll in product([None, 0, 1, 2], repeat=len(arcs)):
        edges = [(u, v, c) for (u, v), c in zip(arcs, toll) if c is not None]
        # Distinct prefixes can lead to the same endpoint and spend.
        prefixes = [((0,), 0)]
        for size in (1, 2):
            prefixes += [(path+(v,), b+c) for path, b in prefixes if len(path) == size
                         for u, v, c in edges if u == path[-1]]
        separate, total = {}, {}
        for h in prefixes:
            path, b = h
            # A cheapest path to an endpoint can be made simple.
            continuations = [((path[-1],), 0)]
            for size in (1, 2):
                continuations += [(p+(v,), m+c) for p, m in continuations if len(p) == size
                                  for u, v, c in edges if u == p[-1] and v not in p]
            separate[h] = {(p[-1], j, k) for p, m in continuations
                           for j in range(b, limit+1) for k in range(m, limit+1)}
            total[h] = {(v, n) for v, c in closure(edges, path[-1], b, limit)
                        for n in range(c, limit+1)}
            assert total[h] == {(v, b0+m) for v, b0, m in separate[h] if b0+m <= limit}
        for s in subsets(prefixes):
            split = set().union(*(separate[h] for h in s))
            joined = set().union(*(total[h] for h in s))
            for d in subsets(s):
                split_d = set().union(*(separate[h] for h in d))
                joined_d = set().union(*(total[h] for h in d))
                # Test the count only under a known inclusion.
                assert (split == split_d) == (len(split) == len(split_d))
                if split == split_d:
                    assert joined == joined_d
                strict += split != split_d and joined == joined_d
                comparisons += 1
    assert strict
    print(comparisons, "path comparisons,", strict, "strict separations")


def relations():
    # Binary relations on two points form a noncommutative quantale.
    all_rel = list(subsets(list(product(range(2), repeat=2))))

    def mul(a, b):
        return frozenset((i, k) for i, j in a for u, k in b if j == u)

    assert any(mul(a, b) != mul(b, a) for a, b in product(all_rel, repeat=2))
    comparable = [(a, b) for a, b in product(all_rel, repeat=2) if a <= b]
    for a, b in comparable:
        for l, r in product(all_rel, repeat=2):
            assert mul(mul(l, a), r) <= mul(mul(l, b), r)
    pooling = 0
    for a, b, c in product(all_rel, repeat=3):
        if a <= b | c and not (a <= b or a <= c):
            assert a | b | c == b | c
            pooling += 1
    assert pooling
    print(len(comparable)*len(all_rel)**2, "ordered contexts,", pooling, "pooling triples")


if __name__ == "__main__":
    paths()
    relations()
