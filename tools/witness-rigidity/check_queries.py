"""Exact finite decision-tree minimax tests of the two query bounds.

Anchor at zero. The first m bits form the supplied pivot. Minimum
weight and a surviving pivot force one extension per observation, so we
enumerate arbitrary such graphs before testing multilinear coefficients.
No literal or parity hypothesis is used to generate the graphs.
"""
from functools import lru_cache
from itertools import product

from check_interpolation import coefficients


def graphs(m, d):
    top = ((1 << d)-1) << m
    size = 1 << (m+d)
    for tail in product(range(1 << d), repeat=(1 << m)-1):
        points = {y | (z << m) for y, z in enumerate((0,) + tail)}
        v = tuple(int(x in points) for x in range(size))
        c = coefficients(v, 3)
        if c[top] and not any(a for x, a in enumerate(c) if x.bit_count() > d):
            yield v, tuple(a for x, a in enumerate(c) if x.bit_count() == d)


def optimum(inputs, targets):
    """Minimize the worst depth over all adaptive deterministic trees."""
    all_inputs = (1 << len(inputs))-1

    def split(row):
        groups = {}
        for i, out in enumerate(row):
            groups[out] = groups.get(out, 0) | (1 << i)
        return tuple(sorted(groups.values()))

    leaves = split(targets)
    partitions = {split(row) for row in zip(*inputs)}

    @lru_cache(None)
    def depth(mask):
        if any(mask & c == mask for c in leaves):
            return 0
        best = len(inputs)+1
        for partition in partitions:
            children = [mask & c for c in partition if mask & c]
            if len(children) > 1:
                worst = max(depth(child) for child in children)
                best = min(best, 1 + worst)
        return best

    return depth(all_inputs)


def audit(m, d):
    values, tops = zip(*graphs(m, d))
    leading = optimum(tops, range(len(tops)))
    if leading != m*(d-1):
        raise AssertionError(("leading", m, d, leading))
    target = [sum(v for x, v in enumerate(row) if x & (1 << m)) for row in values]
    membership = optimum(values, target)
    n = 1 << (d-2)
    if membership != n:
        raise AssertionError(("membership", m, d, membership))
    pools = [[(b << m) | ((1 << m)-1) for b in range(1 << d)
              if b % 2 == side and b.bit_count() % 2 == 0] for side in range(2)]
    worst = 6
    for v, answer in zip(values, target):
        good = 0
        for b, pool in enumerate(pools):
            for r in range(3):
                queries = pool[r::3]
                if len(queries) > (n+2)//3:
                    raise AssertionError("budget")
                guess = b if any(v[x] for x in queries) else 1-b
                good += (guess << (m-1)) == answer
        worst = min(worst, good)
    if worst < 4:
        raise AssertionError(("success", m, d, worst))
    return len(values), leading, membership, (n+2)//3, worst


def main():
    print("m d inputs coefficient_depth membership_depth randomized_depth successes_out_of_six")
    for m, d in [(1, 2), (1, 3), (2, 2), (1, 4), (2, 3), (3, 2), (1, 5), (2, 4)]:
        print(m, d, *audit(m, d))


if __name__ == "__main__":
    main()
