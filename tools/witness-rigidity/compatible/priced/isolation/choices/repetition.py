"""Cross-block comparisons with the exact product bounds for local capacities."""
from functools import lru_cache
from itertools import combinations, product
from math import prod

from pair import OPTIONS, LABELS
from triple import cyclic, CAP


@lru_cache(None)
def optimize(state):
    if all(n == 0 for n, _ in state):
        return prod(min(CAP, p) for _, p in state)
    return max(
        sum(optimize(state[:j]+((n-1, p*v),)+state[j+1:]) for v in column)
        for j, (n, p) in enumerate(state) if n for column in OPTIONS
    )


def feature(c, symbol, mode):
    table = ((0, 1, 1), (0, 0, 2)) if mode == 0 else ((0, 1, 1), (1, 1, 0))
    return table[c][symbol]


def contribution(x, policy):
    c = [(policy >> i) & 1 for i in range(3)]
    y = prod(OPTIONS[m][s] for m, s in zip(c, x))
    u, v = [[feature(m, s, mode) for m, s in zip(c, x)] for mode in range(2)]
    score = 88*prod(u)
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        score += 24*v[i]*u[j]*u[k]-12*v[i]*v[j]*u[k]
    service = min(y, CAP)
    upper8 = 8*y-27*score
    assert 8*service <= upper8
    return service, upper8


def two_blocks(first):
    second = [j for j in range(6) if j not in first]
    rules = {}
    actual = upper = 0
    for x in product(LABELS, repeat=6):
        # The second cyclic direction depends on the first three observed labels.
        a = tuple(x[i] for i in first)
        b = tuple(x[i] for i in second)
        bits = [0]*6
        for indices, mask in ((first, cyclic(a, 1)), (second, cyclic(b, (-1)**sum(a)))):
            for j, i in enumerate(indices):
                bits[i] = (mask >> j) & 1
        rules[x] = bits
        contributions = [contribution(x[i:i+3], sum(bits[i+j] << j for j in range(3)))
                         for i in (0, 3)]
        actual += prod(t[0] for t in contributions)
        upper += prod(t[1] for t in contributions)
    for x, y in combinations(rules, 2):
        assert any(z != w and c == d for z, w, c, d in zip(x, y, rules[x], rules[y]))
    assert upper == (8*16335)**2
    return actual


if __name__ == "__main__":
    for n in range(4):
        value = optimize(((3, 1),)*n)
        assert value == 16281**n
        print(n, value, optimize.cache_info().currsize, "cumulative states")
    same = two_blocks([0, 1, 2])
    crossed = two_blocks([0, 1, 3])
    print("aligned", same, "crossed", crossed)
    assert same == 16335**2 and crossed < same
