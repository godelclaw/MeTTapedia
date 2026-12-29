"""Cross-check reachability with exact deficiencies through ties and zero loads."""
from fractions import Fraction as F
from itertools import product
from math import lcm

from curve import laws, profile, relax
from visible import defect, powers


def support(rows, w, reverse=False):
    """Match integer clones to slots. Only the support of the flow is needed."""
    scale = lcm(*(p.denominator for p in w))
    slots = [j for j, p in enumerate(w) for _ in range(int(p*scale))]
    if reverse:
        slots.reverse()
    match = {}

    def add(i, seen):
        for slot, z in enumerate(slots):
            if slot in seen or z not in rows[i]:
                continue
            seen.add(slot)
            if slot not in match or add(match[slot], seen):
                match[slot] = i
                return True
        return False

    for i in range(len(rows)):
        for _ in range(scale):
            assert add(i, set())
    assert len(match) == len(slots)
    return {(i, slots[slot]) for slot, i in match.items()}


def paths(edges, m):
    links = set(edges) | {(i, i) for i in range(m)}
    for j in range(m):
        links.update({(a, b) for a, b in product(range(m), repeat=2)
                      if (a, j) in links and (j, b) in links})
    return links


def test(rows, m, changes):
    r, w = profile(rows, m)
    p = support(rows, w)
    q = support(rows, w, True)
    assert all(r[i] == w[j] for i, j in p | q)
    count = different = chained = zero = 0
    for new in changes:
        _, v = profile(new, m)
        approaches = []
        for active in (p, q):
            arcs = {(z, t) for i, z in active for t in new[i]}
            approaches.append({(w[z], w[t]) for z, t in paths(arcs, m)})
        assert approaches[0] == approaches[1]
        different += p != q
        for n in (1, 2):
            c, d = powers(tuple(w), n), powers(tuple(v), n)
            tests = sorted(c.keys() | d.keys() | {0, 1})
            probes = tests + [(a+b)*F(1, 2) for a, b in zip(tests, tests[1:])]
            reach = approaches[0]
            if n == 2:
                reach = {(a*c1, b*d1) for (a, b), (c1, d1) in product(reach, repeat=2)}
            for k in probes:
                lower = defect(c, k) > defect(d, k)
                assert lower == any(a > k > b for a, b in reach)
                if n == 1 and lower:
                    chained += not any(r[i] > k > w[j] for i, row in enumerate(new) for j in row)
                    zero += not any(a > k > b > 0 for a, b in reach)
                count += 1
    return count, different, chained, zero


def check():
    all_tests = []
    cols = list(laws(1, 3))
    for rows in laws(3, 3):
        choices = [[c for c, in cols if row <= c] for row in rows]
        all_tests.append(test(rows, 3, product(*choices)))
    rows = tuple(map(frozenset, ({0}, {0}, {1}, {2, 3})))
    both = relax(rows, (0, 1), (2, 2))
    changes = [relax(rows, e) for e in ((0, 1), (2, 2))] + [both]
    assert [defect(powers(tuple(profile(s, 4)[1]), 1), 1)
            for s in (rows, *changes)] == [1, 1, 1, 0]
    all_tests.append(test(rows, 4, changes))
    count, different, chained, zero = map(sum, zip(*all_tests))
    assert different and chained and zero
    print(count, "capacity tests,", different, "extensions with distinct supports,",
          chained, "requiring a chain,", zero, "requiring an unused offer")


if __name__ == "__main__":
    check()
