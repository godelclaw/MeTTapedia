"""Permutations on overlapping neighborhoods, checked exhaustively on small alphabets."""

from fractions import Fraction as F
from itertools import product


def score(x, mask):
    return sum(a == 0 for i, a in enumerate(x) if (mask >> i) & 1)


def local(group):
    sites = [i for i in range(4) if (group >> i) & 1]
    strings = list(product(range(4), repeat=len(sites)))
    # Map the high-count words onto the empty words first.
    high = sorted(strings, key=lambda x: -x.count(0))
    low = sorted(strings, key=lambda x: x.count(0))
    return sites, dict(zip(high, low))


def main():
    words = list(product(range(4), repeat=4))
    positive = strict = 0
    cases = 0
    for a, b in product(range(16), repeat=2):
        if a == 15 or b == 15:
            continue
        # Site three must stay fixed. A common external neighbor goes to a.
        first, second = a & 7, b & ~a & 7
        assert first & second == 0 and first | second == (a | b) & 7
        groups = [local(first), local(second)]
        image = set()
        sums = [0, 0]
        for x in words:
            y = list(x)
            for sites, change in groups:
                block = tuple(x[i] for i in sites)
                for i, z in zip(sites, change[block]):
                    y[i] = z
            assert y[3] == x[3]
            image.add(tuple(y))
            for i, n in enumerate((a, b)):
                if not score(y, n):
                    sums[i] += score(x, n)
        assert image == set(words)
        for value, n, u in zip(sums, (a, b), (first, second)):
            k = u.bit_count()
            empty = F(3, 4)**k
            best = min(F(k, 4), F(k, 4)-1+2*empty)
            lower = best * F(3, 4)**(n.bit_count()-k)
            actual = F(value, len(words))
            assert actual >= lower
            positive += actual > 0
            strict += actual > lower
        cases += 1
    # Three overlapping pairs each admit full gain, but cannot all attain it.
    triples = list(product(range(4), repeat=3))
    pairs = (3, 5, 6)
    for mask in pairs:
        assert sum(score(x, mask) == 0 for x in triples) == 36
    allowed = {y for x in triples if score(x, 7) for y in triples
               if all(not score(x, m) or not score(y, m) for m in pairs)}
    assert len(allowed) == 27 < sum(score(x, 7) > 0 for x in triples) == 37
    print(cases, "permutations,", cases*len(words), "words,",
          positive, "positive neighborhood gains,", strict, "strict bounds")


if __name__ == "__main__":
    main()
