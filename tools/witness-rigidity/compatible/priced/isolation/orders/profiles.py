"""Check the rank-sum coloring and the common order witnessing its sharpness."""

from itertools import product


def comparable(u, v):
    return all(a != b or i <= j for (a, i), (b, j) in zip(u, v))


def check(h):
    rows = list(product(*(range(len(r)) for r in h)))
    words = [(k, r) for k in rows
             for r in product(*(range(d[c]+1) for c, d in zip(k, h)))]
    bound = sum(1+sum(d[c] for c, d in zip(k, h)) for k in rows)
    colors = {(k, sum(r)) for k, r in words}
    assert len(colors) == bound
    distinct = 0
    for (k, r), (l, s) in product(words, repeat=2):
        if k != l or r == s:
            continue
        if comparable(zip(k, r), zip(l, s)):
            assert sum(r) < sum(s)
            distinct += 1
    # Deliberately interleave the coordinates and use the same order everywhere.
    ticks = sorted((j, i, c) for i, d in enumerate(h)
                   for c, z in enumerate(d) for j in range(z))
    witness = []
    for k in rows:
        r = [0]*len(h)
        witness.append((-1, tuple(zip(k, r))))
        for t, (_, i, c) in enumerate(ticks):
            if k[i] == c:
                r[i] += 1
                witness.append((t, tuple(zip(k, r))))
    assert len({w for _, w in witness}) == len(witness) == bound
    assert all(comparable(u, v) for (a, u), (b, v) in product(witness, repeat=2) if a <= b)
    return len(words), distinct, bound


def main():
    profiles = [()]+[(a,) for a in range(3)]+list(product(range(3), repeat=2))
    totals = [0, 0, 0]
    cases = 0
    for n in range(4):
        for h in product(profiles, repeat=n):
            totals = [a+b for a, b in zip(totals, check(h))]
            cases += 1
    print(cases, "profiles,", totals[0], "words,", totals[1], "strict comparisons,",
          totals[2], "lower-bound words")


if __name__ == "__main__":
    main()
