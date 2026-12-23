"""Check the possible partners at a three-site sign centre, in any output dimension."""

import sys
from functools import cache
from itertools import combinations_with_replacement, product
from subprocess import check_output


@cache
def rows(gradient):
    data = check_output([sys.argv[1], gradient], text=True)
    return {bytes(map(int, gradient + word)) for word in data.splitlines()}


def add(a, b, t):
    return bytes((x+t*y) % 3 for x, y in zip(a, b))


@cache
def candidates(anchor, tail):
    # A row invisible on the matched pair has one of three normalized
    # gradients. The sum and difference with the anchor must pass parity.
    head = "".join(map(str, anchor[:4]))
    plus = rows(head + tail)
    minus = rows(head + tail.replace("1", "2"))
    return {r for r in rows("0000" + tail)
            if add(anchor, r, 1) in plus and add(anchor, r, -1) in minus}


def probes():
    # Keep the third letter fixed. Expand about the all-(1,0) sign centre.
    # The quadratic part is half the Hessian form, with 1/2 = 2.
    for s, y, t, z in product(range(3), repeat=4):
        x = (s-1, y, t-1, z, 0, 0)
        h = tuple((2 if i == j else 1)*x[i]*x[j]
                  for i, j in combinations_with_replacement(range(6), 2))
        good = (s != 0 or y == 0) and (t != 0 or z == 0)
        yield good, x + h


POINTS = list(probes())


@cache
def signature(row):
    return bytes(sum(x*y for x, y in zip(row, point)) % 3 for _, point in POINTS)


def mixed(readings):
    good = set()
    bad = set()
    for (ok, _), v in zip(POINTS, zip(*map(signature, readings))):
        (good if ok else bad).add(v)
    return bool(good & bad)


def check():
    p, q = rows("111100"), rows("121200")
    assert len(p) == len(q) == 272
    total = failures = 0
    for a, b in product(p, q):
        if add(a, b, 1) not in rows("202000") or add(a, b, -1) not in rows("020200"):
            continue
        base = {a, b} | (candidates(a, "00") & candidates(b, "00"))
        for tail in ("10", "01"):
            readings = base | (candidates(a, tail) & candidates(b, tail))
            total += 1
            if not mixed(readings):
                failures += 1
    assert total == 7434 and failures == 0
    print(total, "cases,", failures, "unresolved")


def controls():
    for varying in (True, False):
        good, bad, lines = set(), set(), set()
        for t, y in product(range(3), repeat=2):
            f = (t*t+t, y+t*y) if varying else (t*t-y*y, 0)
            target = bad if not t and y else good
            target.add(tuple(a % 3 for a in f))
            if t:
                u, v = ((2*t+1, y), (0, 1+t)) if varying else ((2*t, 0), (-2*y, 0))
                span = frozenset(add(add((0, 0), u, a), v, b)
                                 for a, b in product(range(3), repeat=2))
                assert len(span) == 3
                lines.add(span)
        assert not good & bad
        assert (len(good), len(lines)) == ((4, 4) if varying else (2, 1))


if __name__ == "__main__":
    controls()
    check()
