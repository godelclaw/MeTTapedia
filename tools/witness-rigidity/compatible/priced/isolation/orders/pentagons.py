"""Two pentagons with different prices and identical simple-cycle signs."""
from itertools import permutations, product, combinations


T = 600
A = 2*T**3
M = 10*A+1
letters = range(10)
indices = range(5)


def good(a, b):
    x, i = divmod(a, 5)
    y, j = divmod(b, 5)
    return x == y and (i == j or (i-j) % 5 in ((2, 3) if x else (1, 4)))


def skew(i, j):
    if i == j:
        return 0
    return (1 if i < j else -1)*M*2**(5*min(i,j)+max(i,j))


B = 10*(2+2*sum(abs(skew(i, j)) for i, j in product(indices, repeat=2)))+A


def price(d, a, b):
    if a == b:
        return 0
    x, i = divmod(a, 5)
    y, j = divmod(b, 5)
    if x != y:
        return -B
    return (2 if good(a, b) else -d) + (1-2*x)*skew(i, j)


def cycle_check():
    pos = neg = eq = 0
    table = [[(price(1, a, b), price(A, a, b)) for b in letters] for a in letters]
    assert all((u > 0) == (v > 0) and (u < 0) == (v < 0)
               for row in table for u, v in row)
    for i in letters:
        for size in range(10-i):
            for tail in permutations(range(i+1, 10), size):
                p = q = 0
                a = i
                for b in tail+(i,):
                    u, v = table[a][b]
                    p += u
                    q += v
                    a = b
                if p > 0:
                    assert q > 0
                    pos += 1
                elif p < 0:
                    assert q < 0
                    neg += 1
                else:
                    assert not q and not tail
                    eq += 1
    print(pos, "positive,", neg, "negative,", eq, "zero simple cycles")
    # Same sign on all simple cycles need not control a repeated vertex.
    assert sum(price(1, a, b) for a, b in [(0,1),(1,0),(0,2),(2,0)]) > 0
    assert sum(price(A, a, b) for a, b in [(0,1),(1,0),(0,2),(2,0)]) < 0


def on(side, i):
    return 5*side+i%5


def pair(side, i):
    return (on(side, i), on(side, i+side+1))


def cover():
    for side in range(2):
        for i, j in product(indices, repeat=2):
            yield dict(((x,y), price(1, on(side,i), x) + price(1, on(side,j), y) -
                        2*(x != on(side,i))-2*(y != on(side,j)))
                       for x,y in product(pair(side,i),pair(side,j)))
        for _ in range(4):
            yield {(on(side,i), on(1-side,i)): 0 for i in indices}
            for i in indices:
                u, v = (0, i), (1, i+2)
                if side:
                    u, v = v, u
                yield dict(((x,y), price(1, on(*u), x) + price(1, on(*v), y) -
                            2*(x != on(*u))-2*(y != on(*v)))
                           for x,y in product(pair(*u),pair(*v)))


def verify():
    cycle_check()
    blocks = list(cover())
    assert len(blocks) == 98
    for z in product(letters, repeat=2):
        assert sum(z in b for b in blocks) == 4
    for block in blocks:
        for x,y in permutations(block, 2):
            assert sum(price(1, i, j) for i, j in zip(x,y)) > block[y]-block[x]
    assert all(not all(good(i,j) for i,j in combinations(s,2)) for s in combinations(letters,3))
    assert 40000 * 49**T < 50**T
    # A translated diagonal loses the exact cancellation.
    assert any(price(1, i, j) + price(1, on(1, i+1), on(1, j+1)) < 0
               for i, j in permutations(indices, 2))
    print(len(blocks), "sets, four memberships throughout, strict potential checks passed")


if __name__ == "__main__":
    verify()
