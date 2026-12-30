"""Direct binary arrays on 13 groups from two triangle starters."""
from itertools import combinations, permutations, product
from math import comb


def words(s, n):
    # A size-s transversal of both directions is a permutation between
    # their intercept classes. Translate both coordinates together.
    pieces = [frozenset(((y-h) % s, y) for y, h in enumerate(sigma))
              for sigma in permutations(range(s))]
    seen = set()
    for a in product(pieces, repeat=2):
        if a in seen:
            continue
        for u, v in product(range(s), repeat=2):
            z = tuple(frozenset(((x+u) % s, (y+v) % s) for x, y in b) for b in a)
            if z not in seen:
                seen.add(z)
                yield z
                if len(seen) == n:
                    return


def make(s, n, parallel=False, repeat=False):
    code = list(words(s, n))
    assert len(code) == n
    if repeat:
        code[s] = code[0]
    w = (n+s-1)//s
    cap = 2*w + (n+s*s+s-1)//s
    rows = []
    roles = [0]*13
    for a, b in ((1, 4), (2, 7)):
        for t in range(13):
            g, h, k = t, (t+a) % 13, (t+b) % 13
            assert roles[k] < 2
            for x, y in product(range(s), repeat=2):
                z = y if parallel else (y-x) % s
                row = {n*g+i for i in range(y, n, s)}
                row.update(n*h+i for i in range(z, n, s))
                row.update(n*k+i for i, word in enumerate(code)
                           if (x, y) in word[roles[k]])
                rows.append(row)
            roles[k] += 1
    assert set(roles) == {2}
    chunks = max(2, (n+cap//2-1)//(cap//2))
    for g in range(13):
        for a, b in combinations(range(chunks), 2):
            rows.append({n*g+i for i in range(n) if i//(cap//2) in (a, b)})
    rows.append(set())
    assert len(rows) == 26*s*s+13*comb(chunks, 2)+1
    assert max(map(len, rows)) <= cap
    cols = [0]*(13*n)
    for t, row in enumerate(rows):
        for i in row:
            cols[i] |= 1 << t
    return cols, len(rows), cap


def check(s, n):
    cols, m, cap = make(s, n)
    full = (1 << m) - 1
    # Check every ordered column pair via the four bit masks.
    for a, b in combinations(cols, 2):
        assert a & b and a & ~b and b & ~a and (a | b) != full
    damaged, _, _ = make(s, n, parallel=True)
    assert not (damaged[0] & damaged[n+1])
    repeated, _, _ = make(s, n, repeat=True)
    assert repeated[0] == repeated[s]
    print(s, n, len(cols), m, cap, comb(len(cols), 2))


if __name__ == "__main__":
    check(3, 12)
    check(5, 80)
    check(5, 131)
