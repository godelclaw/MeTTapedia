"""Restriction witnesses, exact tree enumeration and stability checks.

The tree search uses all ordered binary trees and both operations.
Signs only permute inputs or truth-table positions, and do not affect
the multiplicity histogram. Label each kind of leaf by position.
"""
from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb

from read_once import restrictions, show


def join(x, y, a):
    """Keep the two constants and the multiset of all live multiplicities.

    Zero entries represent missing restrictions. A live code is unique to
    its pair of child codes even when one side is neutral.
    """
    e = 1 - a
    z = [0, 0]
    z[a] = x[a]*sum(y) + y[a]*sum(x) - x[a]*y[a]
    z[e] = x[e]*y[e]
    live = [r*y[e] for r in x[2:]] + [x[e]*s for s in y[2:]]
    live.extend(r*s for r in x[2:] for s in y[2:])
    return (*z, *sorted(live))


@cache
def trees(c, n):
    if (c, n) == (0, 1):
        return Counter({(1, 1): 1})
    if (c, n) == (1, 0):
        return Counter({(0, 0, 1): 1})
    result = Counter()
    size = c + n
    for i, j in product(range(c+1), range(n+1)):
        if i+j in (0, size):
            continue
        for x, u in trees(i, j).items():
            for y, v in trees(c-i, n-j).items():
                for a in range(2):
                    result[join(x, y, a)] += u*v
    total = comb(2*size - 2, size-1) // size * comb(size, c) * 2**(size-1)
    assert total == sum(result.values())
    for z in result:
        assert len(z) == 2**c + 1 and sum(z) == 2**n
        if z[0] and z[1]:
            assert 2*z[0]*z[1] >= 2**n
    return result


def history(word):
    """Start with two size-one cells, then duplicate and merge."""
    dim = [0, 0]
    h = Counter({1: 2})
    for a in word:
        h.update(h.copy())
        h[1 << dim[a]] -= 2
        dim[a] += 1
        h[1 << dim[a]] += 1
    return h


def example(word):
    tree = 'a'
    abc = 'abcde'
    block = 'xyzw'[:len(word)]
    for i, a in enumerate(word):
        tree = (a, tree, (1-a, abc[i+1], block[i]))
    return tree, block, abc[:len(word)+1]


def witnesses():
    for c in (2, 3, 4):
        word = [i % 2 for i in range(c)]
        tree, block, outside = example(word)
        fibers = {}
        for v, table in enumerate(restrictions(tree, block, outside)):
            fibers.setdefault(table, []).append(v)
        for group in fibers.values():
            free = 0
            for v in group:
                free |= group[0] ^ v
            assert len(group) == 1 << free.bit_count()
        assert Counter(map(len, fibers.values())) == history(word)
        assert len(fibers) == 2**c + 1
        print(f"{c=} {show(tree)}, truth table hex -> multiplicity")
        print(' '.join(f"{r:0{(2**c+3)//4}x}:{len(fibers[r])}" for r in sorted(fibers)))


def exhaustive():
    for c in range(5):
        data = trees(c, c+1)
        full = {x: m for x, m in data.items() if min(x)}
        histograms = {tuple(sorted(x)) for x in full}
        words = {tuple(sorted(history(word).elements())) for word in product(range(2), repeat=c)}
        assert histograms == words
        assert all(x[0]*x[1] == 2**c and max(x) == max(x[:2]) for x in full)
        peaks = {max(x) for x in full}
        assert peaks == {1 << k for k in range((c+1)//2, c+1)}
        print(f"{c=} full={sum(full.values())}/{sum(data.values())} "
              f"histograms={len(words)} optimum={min(peaks)}")


def stats(h):
    total_loss = sum(m * x * (x.bit_length()-1) for x, m in h.items())
    pairs = sum(m * x*x for x, m in h.items())
    return total_loss, pairs


def check_scores():
    cases = 0
    for c in range(14):
        s, odd = divmod(c, 2)
        best = history([i % 2 for i in range(c)])
        worst = history([0]*c)
        low, lo = stats(best)
        high, hi = stats(worst)
        assert low == 3*2**c - (4 if odd else 3)*2**s
        assert high == c*2**c
        assert 4*lo == (4 + 3*s + 2*odd)*2**(c+1)
        assert hi == (2**c+1)*2**c
        gap = set()
        for word in product(range(2), repeat=c):
            h = history(word)
            loss, score = stats(h)
            assert low <= loss <= high and lo <= score <= hi
            assert (score == lo) == (h == best)
            if score != lo:
                gap.add(score-lo)
            if c <= 9:
                def lorenz(g):
                    return accumulate(sorted(g.elements(), reverse=True))
                assert all(i <= j <= k for i, j, k in zip(lorenz(best), lorenz(h), lorenz(worst)))
            cases += 1
        if c >= 3:
            assert 4*min(gap) == 3*2**c
    print(f"Checked integer scores for all {cases} words and all partial sums through length 9.")


if __name__ == '__main__':
    witnesses()
    exhaustive()
    check_scores()
