"""Direct tests of basis recovery, erasure counts and event bounds."""

from itertools import combinations, product


def vector(points, coefficients, modulus):
    return tuple(sum(c * (x**j) for c, x in zip(coefficients, points)) % modulus
                 for j in range(len(points)))


def distribution(p, types, d):
    # One step per bit. Only two coordinates are needed for this control.
    counts = {(0, 0): 1}
    for t, n in enumerate(types):
        for _ in range(n):
            new = counts.copy()
            for (x, y), c in counts.items():
                target = (x + 1) % p, (y + t) % p
                new[target] = new.get(target, 0) + c
            counts = new
    assert len(counts) == p**d
    assert sum(counts.values()) == 1 << sum(types)
    return max(counts.values())


def main():
    bases = 0
    for p in (2, 3, 5, 7):
        for d in range(1, min(p, 3) + 1):
            for points in combinations(range(p), d):
                assert len({vector(points, x, p)
                            for x in product(range(p), repeat=d)}) == p**d
                bases += 1
    assert len({vector((0, 2), x, 4) for x in product(range(4), repeat=2)}) == 8
    # Shortened blocks for exhaustive mask checks. Each of five column types
    # has ten slots. Six counts represent two surviving bits per step.
    checks = 0
    for sizes in product(range(0, 11, 2), repeat=5):
        if sum(sizes) >= 30:
            assert sum(n >= 2 for n in sizes) >= 2
            checks += 1
    cases = 0
    for a, b in combinations(range(5), 2):
        for other in (0, 1, 3, 11):
            types = [other] * 5
            types[a], types[b] = 24, 25
            assert 4 * 25 * distribution(5, types, 2) <= 5 << sum(types)
            cases += 1
    print(bases, "bases,", checks, "mask profiles,", cases, "exact distributions")


if __name__ == "__main__":
    main()
