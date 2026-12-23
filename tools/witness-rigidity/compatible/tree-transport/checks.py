"""Direct finite assignment checks. All costs remain exact."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product


def plus(d, e):
    return tuple(x + y for x, y in zip(d, e))


def four(d):
    return all(d[4*a+b] + d[4*c+e] <= max(d[4*a+c] + d[4*b+e],
                                            d[4*a+e] + d[4*b+c])
               for a, b, c, e in product(range(4), repeat=4))


def table(lengths):
    d = [0]*16
    for (x, y), w in zip(combinations(range(4), 2), lengths):
        d[4*x+y] = d[4*y+x] = w
    return tuple(d)


def trials(k):
    for x, y in product(combinations_with_replacement(range(4), k), repeat=2):
        yield tuple(tuple(4*i+j for i, j in zip(x, p)) for p in permutations(y))


def minima(d, samples, check_swaps=False):
    masks = []
    for trial in samples:
        scores = [sum(d[a] for a in plan) for plan in trial]
        low = min(scores)
        mask = sum(1 << i for i, v in enumerate(scores) if v == low)
        masks.append(mask)
        if check_swaps:
            for i, plan in enumerate(trial):
                stable = all(d[a]+d[b] <= d[a-a%4+b%4]+d[b-b%4+a%4]
                             for a, b in combinations(plan, 2))
                assert stable == bool(mask & (1 << i))
    return masks


def square(k):
    left = table([1 if a//2 == b//2 else 2*k-1 for a, b in combinations(range(4), 2)])
    right = table([1 if a%2 == b%2 else 2*k-1 for a, b in combinations(range(4), 2)])
    base = table([(a ^ b).bit_count() for a, b in combinations(range(4), 2)])
    avg = tuple(a/2 for a in plus(left, right))
    assert four(left) and four(right) and not four(avg)
    assert all(c <= min(l, r) and m <= k*c for c, l, r, m in zip(base, left, right, avg))

    def cost(d):
        return min(d[1]+d[14], d[2]+d[13])/2

    assert cost(base) == cost(left) == cost(right) == 1
    assert cost(avg) == k


if __name__ == "__main__":
    trees = list(filter(four, map(table, product(range(4), repeat=6))))
    pairs, triples = list(trials(2)), list(trials(3))
    tests = [minima(d, pairs) for d in trees]
    longer = [minima(d, triples, True) for d in trees]
    compatible = transferred = 0
    for i, j in product(range(len(trees)), repeat=2):
        ok = four(plus(trees[i], trees[j]))
        assert ok == all(a & b for a, b in zip(tests[i], tests[j]))
        assert ok == all(a & b for a, b in zip(longer[i], longer[j]))
        stronger = all(not (a & ~b) for a, b in zip(tests[i], tests[j]))
        assert stronger == all(not (a & ~b) for a, b in zip(longer[i], longer[j]))
        compatible += ok
        transferred += stronger
    print(len(trees), "tree costs and", len(trees)**2, "ordered pairs")
    print(compatible, "compatible,", transferred, "transfer every optimum")
    print(len(trees)*len(triples)*6, "assignments checked for swap stability")
    parts = [table([1+(p[a] != p[b]) for a, b in combinations(range(4), 2)])
             for p in ("0011", "0101", "0110")]
    assert all(four(d) for d in parts)
    assert all(not four(plus(d, e)) for d, e in combinations(parts, 2))
    assert plus(plus(*parts[:2]), parts[2]) == table([5]*6)
    for k in (Fraction(3, 2), Fraction(2), Fraction(7, 3), Fraction(10**6)):
        square(k)
    print("Three-split cancellation and sharp stretch examples passed.")
