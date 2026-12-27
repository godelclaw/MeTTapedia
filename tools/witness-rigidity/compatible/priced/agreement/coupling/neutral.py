"""Finite controls for the distinction between the two neutral requirements."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product


def compare(x, y):
    # Uniform phase atoms. Include multiplicities and allow an empty phase.
    if not x or not y:
        return "undefined"
    assert len(x) == len(y)
    n = len(x)
    a, b = Counter(x), Counter(y)
    p, q = Counter(c for c, _ in x), Counter(c for c, _ in y)
    delta = Counter()
    for c, i in a.keys() | b.keys():
        delta[c] += abs(a[c, i] - b[c, i])
    rigid = p.keys().isdisjoint(q.keys())
    guarded = all(p[c] + q[c] + d <= 2 * n for c, d in delta.items())
    cost = max(sum((a - b).values()), max(delta.values()))
    balance = Counter(i for _, i in x) == Counter(i for _, i in y)
    # Complete neutral readings determine public inputs on the two supports.
    visible = all(c == d or i != j for (c, i), (d, j) in product(x + y, repeat=2))
    changes = []
    legal = []
    full = False
    for z in permutations(y):
        r = sum(c != d for (c, i), (d, j) in zip(x, z))
        s = sum(c == d and i != j for (c, i), (d, j) in zip(x, z))
        total = sum(i != j for (c, i), (d, j) in zip(x, z))
        if not s:
            legal.append(r)
        if not total:
            full = True
        changes.append(r)
        if rigid:
            assert r == n and s == 0
            if visible:
                assert total == n
    assert rigid == (min(changes) == n)
    assert min(changes) == sum((p - q).values())
    assert guarded == bool(legal) and full == balance
    if guarded:
        assert min(legal) == cost
    return rigid, visible, guarded, full


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    alphabet = list(product(range(2), range(4)))
    assert compare((), alphabet) == "undefined"
    for n in range(1, 5):
        laws = list(combinations_with_replacement(alphabet, n))
        tally = Counter(
            compare(x, y) for x, y in combinations_with_replacement(laws, 2)
        )
        rigid = sum(v for (r, _, _, _), v in tally.items() if r)
        escape = sum(v for (r, c, _, _), v in tally.items() if r and c)
        print(
            n, "pairs", sum(tally.values()), "rigid", rigid, "visible and rigid", escape
        )
    # Each primitive separately balanced, the vector laws disjoint.
    x = ((0, 0b00), (0, 0b11))
    y = ((1, 0b01), (1, 0b10))
    assert all(
        Counter((a >> j) & 1 for _, a in x) == Counter((a >> j) & 1 for _, a in y)
        for j in range(2)
    )
    assert compare(x, y) == (True, True, True, False)
    print("Both one-bit tests pass, every coupled pair disagrees on the signature.")


if __name__ == "__main__":
    main()
