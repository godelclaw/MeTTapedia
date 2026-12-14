"""Verify the split-path inequalities by integer operations on ordered words.

Each ordinary row is a squared norm of a real combination of open paths.
A B row uses the two halves of the translated paths, with a common endpoint.
The checker reconstructs each second half from the first and the full path.
Each section D declares direction and coefficient denominator. An ordinary
row lists its start and integer coefficients followed by their step strings.
Lowercase letters step forward and uppercase letters step backward. In a B
row each term consists of coefficient, full path and first half, separated
by periods. All B rows start at the origin.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

from averaged_antipode import inverse_path, reduce_path

if not __debug__:
    raise RuntimeError("The certificates require Python assertions")


ORIGIN = (0, 0, 0, 0)


def inverse(word):
    return tuple(-x for x in reversed(word))


def loop(left, right):
    """Cyclic reduction and reversal preserve the real part."""
    x = []
    for i in left + inverse(right):
        if x and x[-1] == -i:
            x.pop()
        else:
            x.append(i)
    while len(x) >= 2 and x[0] == -x[-1]:
        x = x[1:-1]
    if not x:
        return ()
    a = tuple(x)
    return min(q[i:] + q[:i] for q in (a, inverse(a)) for i in range(len(a)))


def check(lines):
    flag, direction, precision = lines[0].split()
    scale = int(precision)
    assert flag == "D" and direction in tuple("abcd") and scale > 0
    links = {}
    endpoints = {}

    @lru_cache(None)
    def path(origin, steps):
        z = list(origin)
        result = []
        assert len(z) == 4 and set(steps.lower()) <= set("abcd")
        for a in steps:
            j = "abcd".index(a.lower())
            x = tuple(z)
            if a.isupper():
                z[j] -= 1
            base = tuple(z)
            assert all(-3 <= u <= 5 for u in base)
            e = links.setdefault((base, j), len(links)+1)
            if a.islower():
                z[j] += 1
            k = e if a.islower() else -e
            endpoints[k] = (x, tuple(z))
            endpoints[-k] = (tuple(z), x)
            result.append(k)
        return tuple(result), tuple(z)

    count = Counter()
    for bits in product(range(2), repeat=4):
        t = "".join(k for k, bit in zip("abcd", bits) if bit)
        word = reduce_path(t + 2*direction + inverse_path(t))
        count[word] += 1
    assert all(16 % n == 0 for n in count.values())
    cost = Counter()
    price = 8
    den = 256*scale**2
    for p, n in count.items():
        for q, m in count.items():
            term = loop(path(ORIGIN, p)[0], path(ORIGIN, q)[0])
            cost[term] += price*n*m*scale**2

    def add_norm(z, factor):
        for i, (a, u) in enumerate(z):
            cost[()] += factor*a*a
            for b, v in z[:i]:
                cost[loop(u, v)] += 2*factor*a*b

    slope = 0
    for s in lines[1:]:
        kind, *row = s.split()
        ends = set()
        if kind == "B":
            left, right = [], []
            by_path = {}
            for entry in row:
                d, p, a = entry.split(".")
                assert p in count
                x, end = path(ORIGIN, a)
                y = inverse(path(ORIGIN, p)[0]) + x
                ends.add(end)
                left.append((int(d), x))
                right.append((int(d), y))
                by_path.setdefault(p, []).append((int(d), x))
            add_norm(left, 256)
            add_norm(right, 256)
            for p, terms in by_path.items():
                k = 16//count[p]
                add_norm(terms, -256*k)
                slope += k*sum(abs(d) for d, _ in terms)**2
        else:
            base = tuple(map(int, kind.split(",")))
            terms = []
            for entry in row:
                d, p = re.fullmatch(r"(-?\d+)([a-dA-D]*)", entry).groups()
                x, end = path(base, p)
                ends.add(end)
                terms.append((int(d), x))
            add_norm(terms, -256)
        assert len(ends) == 1

    # Every closed reduced four-step loop in the infinite grid is a square.
    # Check its four geometric vertices and use each square only once.
    seen = set()
    value = cost[()]
    for p, c in cost.items():
        if not p:
            continue
        if len(p) == 4:
            vertices = frozenset(endpoints[t][0] for t in p)
            assert len(vertices) == 4 and vertices not in seen
            assert all(endpoints[i][1] == endpoints[j][0]
                       for i, j in zip(p, p[1:]+p[:1]))
            seen.add(vertices)
            value += den - abs(c-den)
        else:
            value -= abs(c)
    assert 1000*value >= 5363*den
    assert 10*slope <= 67*scale**2
    print(direction, len(lines)-1, "rows,", len(seen), "squares,",
          "lower bound", value/den, "slope", slope/(scale**2))
    return direction


def check_all():
    lines = Path(__file__).with_name("averaged_split_paths.txt").read_text().splitlines()
    start = [i for i, t in enumerate(lines) if t.startswith("D ")] + [len(lines)]
    assert start[0] == 0
    assert [check(lines[i:j]) for i, j in zip(start, start[1:])] == list("abcd")


if __name__ == "__main__":
    check_all()
