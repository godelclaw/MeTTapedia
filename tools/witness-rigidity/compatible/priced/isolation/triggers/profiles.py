"""Check the directed lifting property on arbitrary families of disjoint pairs."""
from itertools import product, permutations

A, D, ZERO = 1, -1, 0


def compress(words, order):
    order = tuple(order)
    out = {x: () for x in words}
    for t, i in enumerate(order):
        def bucket(x):
            return out[x], tuple(x[j] for j in order[t+1:])

        has_d = {bucket(x) for x in words if x[i] == D}
        assigned = {}
        for x in words:
            keep = bucket(x) in has_d
            new = x[i] if keep else ZERO if x[i] == A else D
            assigned[x] = out[x] + (new,)
        out = assigned
    return {x: tuple(seq[order.index(i)] for i in range(len(order))) for x, seq in out.items()}


def support(x, color):
    return sum(1 << i for i in range(len(x)) if x[i] == color)


def check(words, order):
    tab = compress(words, order)
    assert len(set(tab.values())) == len(tab)
    pairs = {x: (support(x, A), support(x, D)) for x in words}
    count = 0
    for x, z in tab.items():
        a, d = pairs[x]
        s = support(z, A)
        assert s & ~a == 0 and d & ~support(z, D) == 0
        actual = {a & v for u, v in pairs.values() if not d & u}
        t = s
        while True:
            assert t in actual
            count += 1
            if not t:
                break
            t = (t-1) & s
    return count


def families(n):
    cube = list(product((A, D, ZERO), repeat=n))
    for mask in range(1 << len(cube)):
        yield [x for i, x in enumerate(cube) if mask >> i & 1]


def all_columns(n):
    cube = list(product((A, D, ZERO), repeat=n))
    for mask in range(1 << (1 << n)):
        yield [x for x in cube if mask >> support(x, D) & 1]


if __name__ == "__main__":
    for n, items in [(2, families(2)), (3, all_columns(3))]:
        families_tested = rows = lifts = 0
        for items1 in items:
            for order in permutations(range(n)):
                lifts += check(items1, order)
                rows += len(items1)
                families_tested += 1
        print(n, families_tested, rows, lifts)

    # A two-element pattern can be witnessed by a single pair while
    # each singleton fails. The entire power set is required.
    x, y = (A, A), (D, D)
    assert support(x, A) & support(y, D) == 3
    assert all(support(z, A) == 0 for z in compress([x, y], (0, 1)).values())

    # Allowing a different intersection pattern does not repair
    # an unwanted reverse hit.
    x, y = (A, D), (D, A)
    assert support(x, A) & support(y, D) == 1
    assert support(y, A) & support(x, D) == 2
    assert all(support(z, A) == 0 for z in compress([x, y], (1, 0)).values())
