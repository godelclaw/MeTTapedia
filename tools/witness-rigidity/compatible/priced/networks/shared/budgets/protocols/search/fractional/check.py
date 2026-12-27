"""An integer obstruction to a depth-twelve signed rectangle proof for the K3,3 clause lift."""

from collections import Counter
from itertools import permutations, product
from math import gcd
from pathlib import Path
import re

EDGES = tuple(product(range(3), range(3, 6)))
STARS = tuple(sum(1 << j for j, e in enumerate(EDGES) if v in e) for v in range(6))
SCALE = 151200
# Each row family is the binary span of the masks on its left.
PRICES = [
    ((1, 16), 32760),
    ((1, 2, 8), 23520),
    ((1, 2, 24), 23100),
    ((1, 2, 32), 42000),
    ((1, 6, 48), 13020),
    ((1, 8, 18), 9450),
    ((1, 8, 18, 36), 6825),
]


def boundary(z):
    return sum(((z & star).bit_count() % 2) << j for j, star in enumerate(STARS))


def transport(z, p):
    return sum(1 << v for i, v in enumerate(p) if z >> i & 1)


def orbits():
    actions = []
    for a, b in product(permutations(range(3)), permutations(range(3, 6))):
        for p in (a + b, b + a):
            e = tuple(EDGES.index(tuple(sorted((p[u], p[v])))) for u, v in EDGES)
            actions.append((p, e))
    assert len(set(actions)) == 72
    labels = {}
    counts = []
    for T in range(64):
        if T.bit_count() % 2 == 0:
            continue
        for t in range(512):
            if (t, T) in labels:
                continue
            orbit = Counter((transport(t, e), transport(T, p)) for p, e in actions)
            assert len(set(orbit.values())) == 1
            for point in orbit:
                assert point not in labels
                labels[point] = len(counts)
            counts.append(len(orbit))
    assert len(counts) == 352 and sum(counts) == 16384
    # Under a fixed selector and slope the initial syndrome has 16 preimages.
    assert Counter(1 ^ boundary(z) for z in range(512)) == Counter(
        {T: 16 for T in range(64) if T.bit_count() % 2}
    )
    return labels, counts


def span(generators):
    rows = [0]
    for g in generators:
        rows += [x ^ g for x in rows]
    assert len(set(rows)) == len(rows)
    return rows


def primitive(profile):
    divisor = gcd(*profile.values())
    word = tuple(i for i in sorted(profile) for _ in range(profile[i] // divisor))
    return word, divisor


def capacity(labels):
    # At charge {0} fix the output at 0, with selectors and selected values all zero.
    # Its columns have zero first bits on the star. Compress the four repetitions.
    initial = Counter(1 ^ boundary(b << 3) for b in range(64))
    assert len(initial) == 16 and set(initial.values()) == {4}
    cap = Counter()
    caps = []
    for basis, price in PRICES:
        rows = [x << 3 for x in span(basis)]
        caps.append(Counter())
        for t in range(512):
            changes = [boundary(x & t) for x in rows]
            for a in initial:
                f, d = primitive(Counter(labels[t, a ^ z] for z in changes))
                cap[f] += price * d
                caps[-1][f] += d
    assert len(cap) == 1961
    return cap, caps


def check(counts, cap, weights):
    assert len(cap) == len(weights)
    actual = [0] * len(counts)
    for f, amount in zip(sorted(cap), weights):
        assert 0 <= amount <= cap[f]
        for j in f:
            actual[j] += amount
    assert actual == [SCALE * m for m in counts]
    numerator = sum(p for _, p in PRICES)
    assert numerator * 288 == SCALE * 287
    assert 8192 * numerator < 4 * SCALE * 2048
    return 8192 * numerator, 4 * SCALE


def encode(counts, caps, cap, weights):
    used = [(f, w) for f, w in zip(sorted(cap), weights) if w]
    mult = [[c[f] for f, w in used] for c in caps]
    assert len(used) == 845
    table = []
    for j, (f, w) in enumerate(used):
        word = list(f) + [511] * (16 - len(f))
        tags = sum(t << (9 * i) for i, t in enumerate(word))
        p = sum((4 * r[j]) << (16 * i) for i, r in enumerate(mult))
        assert tags < (1 << 144) and p < (1 << 112) and 4 * w < (1 << 32)
        data = tags + (p << 144) + (4 * w << 256)
        table.append(data)
    blocks0 = [
        sum(x << (288 * k) for k, x in enumerate(table[i : i + 65]))
        for i in range(0, len(table), 65)
    ]
    cnt = sum(v << (8 * k) for k, v in enumerate(counts))
    return [f"{z:04680x}" for z in blocks0] + [f"{cnt:0704x}"]


def main():
    labels, counts = orbits()
    cap, caps = capacity(labels)
    weights = list(
        map(int, Path(__file__).with_name("column-weights.txt").read_text().split())
    )
    n, d = check(counts, cap, weights)
    # Regenerate all 845 positive records from graph incidences.
    root = Path(__file__).resolve().parents[10]
    file = (
        root
        / "lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileTilingData.lean"
    )
    blobs = re.findall(r'profileBytes% "([0-9a-f]+)"', file.read_text())
    assert blobs == encode(counts, caps, cap, weights)
    for bad in (
        weights[:-1],
        [weights[0] - 1] + weights[1:],
        [cap[min(cap)] + 1] + weights[1:],
    ):
        try:
            check(counts, cap, bad)
        except AssertionError:
            continue
        raise AssertionError("mutated certificate passed")
    print(
        len(counts),
        "orbits,",
        len(cap),
        "profiles,",
        sum(bool(a) for a in weights),
        "positive coefficients",
    )
    print(
        "Every normalized signed mass is at most",
        n // gcd(n, d),
        "/",
        d // gcd(n, d),
        "< 2048",
    )


if __name__ == "__main__":
    main()
