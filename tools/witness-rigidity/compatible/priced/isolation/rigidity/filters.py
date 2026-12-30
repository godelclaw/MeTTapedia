"""Direct singleton intersections for every small filter and hereditary event."""
from itertools import product


def check(n):
    ground = range(1 << n)
    filters = range(1 << (1 << n))
    tests = [p for p in filters if p & 1 and
             all(not p >> u & 1 or p >> (u & v) & 1 for u, v in product(ground, repeat=2))]
    # Count the tests simultaneously with a byte per test. At most 81 trit
    # settings contribute, so adjacent counts never carry.
    assert 3**n < 256
    indicators = [int.from_bytes(bytes((p >> a & 1) for p in tests), "little")
                  for a in ground]
    peak = sum((1 << (n - a.bit_count())) * indicators[a] for a in ground)
    best = peak.to_bytes(len(tests), "little")
    choices = [sum(1 << d for d in ground if not a & d) for a in ground]
    hits = [[sum(1 << y for y in ground if a & y == 1 << i) for i in range(n)]
            for a in ground]
    equal = [set() for _ in tests]
    one_less = [0]*len(tests)
    full = len(filters)-1
    for f in filters:
        counts = 0
        for a in ground:
            trace = sum(1 << i for i in range(n) if f & hits[a][i])
            counts += (f & choices[a]).bit_count()*indicators[trace]
        for j, v in enumerate(counts.to_bytes(len(tests), "little")):
            assert v <= best[j]
            if v == best[j]:
                equal[j].add(f)
            elif v+1 == best[j]:
                one_less[j] += 1
        if n >= 2 and f == full ^ (1 << (len(ground)-1)):
            assert counts + indicators[0] == peak
    for j, p in enumerate(tests):
        required = sum(1 << i for i in range(n) if p >> (1 << i) & 1)
        cubes = {choices[r] for r in ground if not required & r}
        assert equal[j] == cubes
    tails = []
    for g in range(1, n+1):
        p = sum(1 << u for u in ground if n-u.bit_count() >= g)
        j = tests.index(p)
        tails.append((len(equal[j]), one_less[j]))
    print("sites, tests, columns, pairs, ties, threshold (ties, one below)",
          n, len(tests), len(filters), len(tests)*len(filters), sum(map(len, equal)), tails)


if __name__ == "__main__":
    for n in range(5):
        check(n)
