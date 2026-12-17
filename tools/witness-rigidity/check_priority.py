"""Direct deletion oracles, independent linear-algebra checks and sharp cases."""

from itertools import combinations, product
from random import Random
from priority import core, summary, ordered


def deletions(names, k):
    for t in range(k):
        yield from map(set, combinations(names, t))


def check_arbitrary():
    cases = 0
    states = range(3)
    for n in range(6):
        names = range(n)
        for masks in product(range(8), repeat=n):
            def fails(i, x):
                return masks[i] >> x & 1

            for k in (0, 1, 2, 3):
                exact = core(names, states, fails, k)
                possible = set()
                for drop in deletions(names, k):
                    for x in states:
                        a = next((i for i in names if i not in drop and fails(i, x)), None)
                        b = min((i for i in exact - drop if fails(i, x)), default=None)
                        assert a == b
                        if a is not None:
                            possible.add(a)
                assert possible == exact
                assert core(exact, [0, 2], fails, k // 2) == core(names, [0, 2], fails, k // 2)
                left = core(names[:3], states, fails, k)
                right = core(names[2:], states, fails, k)
                assert core(left | right, states, fails, k) == exact
                cases += 1
    print("arbitrary cases", cases)


def check_elimination():
    rng = Random(20261216)
    cases = 0
    for p, d in ((2, 4), (3, 3), (5, 2), (7, 2)):
        dual = list(product(range(p), repeat=d))
        for _ in range(240):
            names = range(rng.randrange(1, 17))
            blocks = [[rng.choice(dual) for _ in range(rng.randrange(4))] for i in names]
            domain = rng.sample(dual, rng.randrange(len(dual) + 1))

            def fails(i, x):
                return any(sum(a*b for a, b in zip(row, x)) % p for row in blocks[i])

            selected = set()
            for k in range(1, 5):
                selected |= core(set(names) - selected, dual, fails, 1)
                answer = summary(names, blocks, k, p)
                assert answer == selected and len(answer) <= k*d
                exact = core(names, domain, fails, k)
                assert exact <= answer
                assert core(answer, domain, fails, k) == exact
                chunks = [names[::2], names[1::2], names[3:9]]
                local = set().union(*(summary(ids, blocks, k, p) for ids in chunks))
                assert summary(local, blocks, k, p) == answer
                for drop in deletions(names, k):
                    # Encode the solution set by powers of two as state weights.
                    def count(ids):
                        return sum(1 << j for j, x in enumerate(domain)
                                   if not any(fails(i, x) for i in ids - drop))

                    assert count(exact) == count(answer)
                cases += 1
    print("random block cases", cases)


def check_sharp():
    # The readings are all functions vanishing off the given domain.
    # Restriction rank = number of surviving points.
    cases = 0
    for n in range(8):
        for bits in range(1 << n):
            outside = [i for i in range(n) if bits >> i & 1]
            for k in range(1, 5):
                blocks = [[tuple(int(x == y) for x in range(n))] for y in outside for _ in range(k)]
                names = set(range(len(blocks)))
                assert summary(names, blocks, k) == names
                assert len(names) == k * (n - (n - len(outside)))
                for i in names:
                    drop = {j for j in names if j != i and blocks[j] == blocks[i]}
                    assert len(drop) == k - 1
                    x = outside[i // k]
                    assert [j for j in names - drop if blocks[j][0][x]] == [i]
                cases += 1
    print("sharp cases", cases)


def controls():
    blocks = [[(1, 0)], [(0, 1)], [(1, 1)], [(1, -1)]]
    exact = core(range(4), list(product(range(3), repeat=2)),
                 lambda i, x: sum(a*b for a, b in zip(blocks[i][0], x)) % 3, 2)
    assert exact == {0, 1, 2}
    assert summary(range(4), blocks, 2) == set(range(4))
    # With a Boolean-affine feature vector (1,x), the first row always fails.
    # The attainable states give one report while all rows raise dual rank.
    n = 64
    identity = [[tuple(int(i == j) for j in range(n))] for i in range(n)]
    assert summary(range(n), identity, 1) == set(range(n))
    # A name with multiple new pivots must update the entire block.
    assert summary(range(2), [blocks[0]+blocks[1], blocks[2]], 1) == {0}
    assert summary([0, 0, 1], blocks, 1) == {0, 1}
    for bad in ([(0, []), (0, [])], [(0, [[1]]), (1, [[1, 2]])]):
        try:
            list(ordered(bad, 2, 3))
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    controls()
    check_arbitrary()
    check_elimination()
    check_sharp()
