"""Direct seven-coordinate proof and an independent two-copy tensor test."""
from fractions import Fraction
from itertools import combinations, product

from covers import POOL, TILES, WORDS, contains, gain, key, units

# Integer weights in sixths for each ordered permutation.
TOKENS = {
    "022": 12, "035": 11, "058": 28, "068": 40, "077": 36, "088": 60,
    "125": 15, "128": 33, "134": 36, "136": 12, "145": 28, "148": 30,
    "156": 1, "158": 64, "168": 20, "227": 18, "247": 9, "257": 2,
    "258": 34, "336": 16, "356": 33, "357": 51, "358": 104, "367": 24,
    "378": 20, "445": 68, "456": 56, "468": 104, "477": 80, "478": 88,
    "555": 300, "578": 129, "688": 168,
}
HANDLE = (3, 3, 3, 3, 3, 3, 2)


def ray(t):
    if key(t) == "22c":
        part = tuple(-1 if x == "c" else 1 for x in t)
        return part+part+(2,)
    if key(t) == "22b":
        return tuple(0 if x == "b" else 2 for x in t)+tuple(4*int(x == "b") for x in t)+(0,)
    if key(t) == "2bd":
        return tuple(3*int(x == "d") for x in t)+tuple(3*int(x == "b") for x in t)+(0,)
    return (0,)*7


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))+2*x[-1]*y[-1]


def token(word):
    return TOKENS.get(key(str(POOL.index(pair)) for pair in word), 0)


def verify():
    weights = list(map(token, WORDS))
    assert min(weights) == 0 and sum(weights) == 7506 and dot(HANDLE, HANDLE) == 66
    # Multiply all target scores by 18 to avoid division.
    h2 = 3*sum(weights)+14*dot(HANDLE, HANDLE)
    assert Fraction(h2, 18) == Fraction(3907, 3)
    support = {t: {i for i, word in enumerate(WORDS) if contains(t, word)} for t in TILES}

    def pair(s, t):
        return 3*sum(weights[i] for i in support[s] & support[t])+14*dot(ray(s), ray(t))

    scores = {}
    for t in TILES:
        scores[t] = 3*sum(weights[i] for i in support[t])+14*dot(HANDLE, ray(t))
        assert pair(t, t) == scores[t] >= 18*gain(t)
    disjoint = [(s, t) for s, t in combinations(TILES, 2) if support[s].isdisjoint(support[t])]
    assert all(pair(s, t) == 0 for s, t in disjoint)
    print(len(disjoint), "disjoint pairs,", sum(scores[t] == 18*gain(t) for t in TILES),
          "tight scores,", sum(any(ray(t)) for t in TILES), "nonzero rays")
    assert sum(units(t)*gain(t) for t in TILES)*3 > h2
    # Cross the two triples. First choose a column on positions 0,1,3,
    # then use its first symbol to order the other three sites.
    local = [(x, y, z) for x in "bcd" for y in ("bcd" if x == "d" else "123")
             for z in ("bcd" if x == y == "d" else "123")]
    chosen = []
    for (a, b, d), (e, f, g) in product(local, repeat=2):
        if a == "d":
            e, g = g, e
        chosen.append(((a, b, e), (d, f, g)))
    for (x, y), (v, w) in combinations(chosen, 2):
        assert support[x].isdisjoint(support[v]) or support[y].isdisjoint(support[w])
    total = sum(gain(x)*gain(y) for x, y in chosen)
    assert 18**2*total <= sum(scores[x]*scores[y] for x, y in chosen) <= h2**2
    assert 4*3907**388 < 3921**388 and 4*3907**387 >= 3921**387
    print(len(chosen), "two-block tiles, value", total, "fourfold at 388 blocks")


if __name__ == "__main__":
    verify()
