"""Interpolate on one permutation per partial partition."""

from itertools import permutations
from math import factorial
from pathlib import Path
import runpy

table = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check.py"))["table"]


def test(n):
    rows = sorted(table(n), key=lambda r: sum(len(b) ** 2 for b in r[2]), reverse=True)
    found = []
    entries = 0
    for i, (_, w, p, _) in enumerate(rows):
        v = list(range(n))
        for b in p:
            for j, k in zip(b, b[1:] + b[:1]):
                v[j] = k
        target = (-1) ** sum(a > b for h, a in enumerate(v) for b in v[h + 1 :])
        x = target
        for j, (mask, _, _, _) in enumerate(rows):
            ok = all(b in m for m, b in zip(mask, v))
            if i == j:
                assert ok
            if ok:
                assert j <= i
                entries += 1
                if j < i:
                    x -= found[j]
        assert x == w and abs(x) == factorial(len(p))
        found.append(x)
    counts = [sum(x % k != 0 for x in found) for k in (2, 3, 4, 5, 6)]
    assert counts[0] == 2**n - n
    print(n, len(found), entries, sum(map(abs, found)), *counts)


if __name__ == "__main__":
    print("n terms nonzero signed-copies mod2 mod3 mod4 mod5 mod6")
    for n in range(8):
        test(n)
    for p in permutations(range(3)):
        x = (-1) ** sum(j == k for j, k in enumerate(p)) + 2 * (p == (0, 1, 2))
        assert x == (-1) ** sum(a > b for h, a in enumerate(p) for b in p[h + 1 :])
