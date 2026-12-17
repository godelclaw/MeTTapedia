"""Exact checks for the six-mark quotient and its binary correction."""
from collections import Counter
from itertools import combinations, product

F = range(3)
BITS = range(2)
WORDS = tuple(product(F, repeat=6))
A = (1, 1, -1)
AXIS = A + tuple(-v for v in A)


def add(u, v, t=1):
    return tuple((i+t*j) % 3 for i, j in zip(u, v, strict=True))


def project(v):
    return add(v, AXIS, -v[-1])[:-1]


def mark(x, y):
    return (x*x - (y-x)**2) % 3


def row(p, q, m, h):
    return tuple((v*v-b+a*(h-sum(q))*v) % 3
                 for v, b, a in zip(p, m, A, strict=True))


def uniform(v, m, h):
    p, q = v[:3], v[3:]
    left = row(p, q, m[:3], h)
    right = row(q, p, m[3:], h)
    return (len(set(left)) == len(set(right)) == 1
            and (left[0]+right[0]+sum(p)*sum(q)+h*sum(v)) % 3 == 0)


def shape(v, h):
    if max(v) == 2:
        return False
    x, y = sum(v[:3]), sum(v[3:])
    return (not x or not y or x+y == 6) if h == 0 else (x == y <= 1)


def unit(i, a=1):
    return tuple(a if i == j else 0 for j in range(6))


def verify():
    counts = Counter()
    seen = set()
    for v in WORDS:
        store = project(v)
        for h in F:
            yes = uniform(v, v, h)
            for t in F:
                rep = add(v, AXIS, t)
                assert project(rep) == store
                assert yes == uniform(rep, v, h)
            if h in BITS:
                assert yes == shape(v, h)
                if yes:
                    assert (store, h) not in seen
                    seen.add((store, h))
            if yes:
                counts[h, max(v) < 2] += 1
    assert counts == {(0, True): 16, (1, True): 10, (2, True): 10, (2, False): 4}
    print("trit and binary output", dict(sorted(counts.items())))

    # The five linear tests force the stored representative. Check every
    # stored word against every possible requested word independently.
    valid = set()
    for w in product(F, repeat=5):
        for h, v in product(BITS, WORDS):
            if w == project(v) and uniform(w+(0,), v, h):
                valid.add((w, h))
    assert seen == valid
    print(len(valid), "admissible code and tag pairs")

    letters = [(x, y) for x, y in product(F, repeat=2) if x or not y]
    assert all((mark(x, y) in BITS) == ((x, y) in letters)
               for x, y in product(F, repeat=2))
    cnt = Counter()
    for i, j in combinations(range(12), 2):
        for a, b in product(letters, repeat=2):
            x, y = mark(*a), mark(*b)
            h = int(i//6 == j//6 and i//3 != j//3)*x*y
            for block in (0, 1):
                u = unit(i-6*block, x)
                v = unit(j-6*block, y)
                w = add(project(u), project(v))
                assert w == project(add(u, v))
                assert uniform(w+(0,), add(u, v), h)
            cnt[h] += 1
    print("two blocks, correction counts", dict(cnt))
    assert cnt == {0: 3162, 1: 72}
    hole = (1, 1, 0, 1, 0, 0)
    assert all(not uniform(hole, hole, h) for h in BITS)


if __name__ == "__main__":
    verify()
