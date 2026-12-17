"""Exact mixed chain lengths by direct intersection and seven-bit witnesses."""

from functools import cache
from itertools import permutations, product


WORDS = {127, 112, 76, 62, 61, 43, 23}


def bits(x, n):
    return [(x >> j) & 1 for j in range(n)]


def encode(ls):
    return sum(b << i for i, b in enumerate(ls))


def evaluate(strict, a, b, c):
    if strict:
        y = [a, a, 1-b, 1-b, c, c, 1]
    else:
        y = [1-c, 1-c, b, 1-a, a, 1-b, c]
    return encode(y) in WORDS


def check_words():
    for x in range(128):
        a,b,c,d,e,f,g = bits(x, 7)
        assert (x in WORDS) == ((a+b+e+f+g) % 2 == 1 and
                                (c-d-e+f) % 3 == (a+b+d+e-g) % 3 == 0)
    # Twisted masses of the constant and all seven coordinates.
    for i in [0] + [1 << j for j in range(7)]:
        assert sum((-1)**x.bit_count() for x in WORDS if not x & i) % 3 == 0
    assert all((a ^ b) & (a ^ c) for a,b,c in permutations(WORDS, 3))
    for a,b,c in product(range(2), repeat=3):
        assert evaluate(False, a, b, c) == (a ^ b == c)
        assert evaluate(True, a, b, c) == (a + b == c)


def optimum(n):
    """Apply every equation passing zero. Each edge deletes at least one word."""
    equations = set()
    for p in (2, 3):
        for v in product(range(p), repeat=n):
            if next((a for a in v if a), 0) != 1:
                continue
            mask = sum(1 << x for x in range(1 << n)
                       if sum(a*b for a,b in zip(v, bits(x, n))) % p == 0)
            equations.add(mask)

    @cache
    def length(domain):
        return max((1 + length(domain & eq) for eq in equations
                    if domain & eq != domain), default=0)

    size = length((1 << (1 << n))-1)
    count = length.cache_info().currsize
    length.cache_clear()
    return count, size


def constraint(test, x):
    if len(test) == 1:
        return evaluate(False, (x >> test[0]) & 1, 0, 0)
    s,i,j,t = test
    return evaluate(s, (x >> i) & 1, (x >> j) & 1, (x >> t) & 1)


def chain(n):
    """Yield a constraint together with the assignment forcing its retention."""
    if not n:
        return
    p = n // 2
    r = n - p - 1
    links = ((1 << r) - 1) << (p+1)
    for i in range(r):
        yield (False, i, p, p+1+i), 1 << (p+1+i)
    for i in range(r):
        word = (1 << i) | (1 << p) | (links ^ (1 << (p+1+i)))
        yield (True, i, p, p+1+i), word
    yield (p,), (1 << p) | links
    for test, x in chain(p):
        yield test, x | ((x << (p+1)) & links)


def witness(n):
    tests = []
    for test, x in chain(n):
        assert 0 < x < 1 << n
        assert constraint(test, 0) and not constraint(test, x)
        assert all(constraint(t, x) for t in tests)
        tests.append(test)
    return len(tests)


if __name__ == "__main__":
    check_words()
    for n in range(7):
        domains, best = optimum(n)
        assert best == witness(n) == 2*n - n.bit_length()
        print("variables", n, "domains", domains, "maximum", best)
    for n in range(7, 129):
        assert witness(n) == 2*n - n.bit_length()
    print("verified seven-word constraints and all witnesses through 128 variables")
