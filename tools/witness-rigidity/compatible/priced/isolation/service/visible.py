"""Evaluate integral capacity probes by multiplying exact price histograms."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

from curve import laws, profile, relax


@lru_cache(maxsize=None)
def powers(w, n):
    if n == 0:
        return Counter({F(1): 1})
    c = Counter()
    for price, count in powers(w, n-1).items():
        for z in w:
            c[price*z] += count
    return c


def defect(c, k):
    return sum((x-k)*count for x, count in c.items() if x > k)


def detect(w, v, n, p, q):
    c = powers(w, n)
    d = powers(v, n)
    # Between consecutive prices both sums are affine in the capacity.
    base = (p**n + q**n - 1)//q**n
    choices = {base}
    for x in c.keys() | d.keys():
        choices.update((int(x), int(x)+1))
    candidates = [k for k in choices if k >= base]
    assert all(defect(c, k) >= defect(d, k) for k in candidates)
    return any(defect(c, k) > defect(d, k) for k in candidates)


def check():
    tests = Counter()
    examples = {}
    groups = Counter()
    for p, q in ((2, 3), (3, 3), (4, 3)):
        for rows in laws(p, q):
            r, w = profile(rows, q)
            for i, row in enumerate(rows):
                for j in set(range(q))-row:
                    _, v = profile(relax(rows, (i, j)), q)
                    key = (tuple(sorted(w)), tuple(sorted(v)), p, q)
                    groups[key] += 1
                    expected = max(w) > 1 and r[i] > w[j]
                    assert expected == (max(w) > 1 and sorted(w) != sorted(v))
    for (w, v, p, q), count in groups.items():
        seen = [n for n in range(1, 13) if detect(w, v, n, p, q)]
        assert bool(seen) == (max(w) > 1 and w != v)
        if seen:
            first = min(seen)
            tests[first] += count
            examples[first] = (w, v)
        else:
            tests[0] += count
    assert max(tests) > 1
    print("first visible power (0 if absent)", sorted(tests.items()))
    print("last example", examples[max(tests)])


if __name__ == "__main__":
    check()
