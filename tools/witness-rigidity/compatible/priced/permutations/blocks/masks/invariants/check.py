"""Independently verify the signed profile by enumerating the sparse row products."""

from collections import Counter, defaultdict
from itertools import product
from math import prod
from pathlib import Path
import runpy

table = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check.py"))["table"]


def components(f, m):
    groups = [{i} for i in m]
    for i in m:
        u = next(c for c in groups if i in c)
        v = next(c for c in groups if f[i] in c)
        if u != v:
            u.update(v)
            groups.remove(v)
    return len(groups)


def verify(n):
    profile = defaultdict(Counter)
    for rows, w, _, s in table(n):
        for f in product(*rows):
            profile[f][frozenset(s)] += w
    totals = 0
    feasible = 0
    leaves = Counter()
    for f in product(range(n), repeat=n):
        d = profile[f]
        m = {i for i in range(n) if f[i] != i}
        b = {f[i] for i in m}
        if not b <= m:
            assert not d
            continue
        feasible += 1
        k = components(f, m)
        free = m - b
        assert free == set(range(n)) - set(f)
        assert len(d) == 2 ** len(free)
        for s, w in d.items():
            assert b <= s <= m
            assert w == (-1) ** (k + len(s))
        totals += len(d)
        # With markers 1+(i+1)t, the order of vanishing
        # at t=0 is exactly the number of missed images.
        for t in (0, -1, 1, 2):

            def z(i):
                return 1 + t * (i + 1)

            observed = sum(w * prod(z(i) for i in s) for s, w in d.items())
            expected = (
                (-1) ** (k + len(b))
                * prod(z(i) for i in b)
                * prod(1 - z(i) for i in free)
            )
            assert observed == expected
        leaves[len(free)] += 1
    print(n, n**n, feasible, totals, sorted(leaves.items()))


if __name__ == "__main__":
    print("n maps feasible nonzero-coefficients histogram-by-number-of-missing-letters")
    for n in range(7):
        verify(n)
