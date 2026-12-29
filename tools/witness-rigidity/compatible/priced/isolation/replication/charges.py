"""Evaluate the overlap charge from ordered pairs and from single-site counts."""
from itertools import permutations, product


def controls():
    checked = triples = concentrated = 0
    n, b = 3, 4
    pairs = list(permutations(range(b), 2))
    for membership in product(range(1 << b), repeat=n):
        reads = [{i for i in range(n) if membership[i] >> j & 1} for j in range(b)]
        repeated = {i for i in range(n) if sum(i in a for a in reads) >= 2}
        shared = [(reads[a] & reads[c]).difference(
            *(reads[t] for t in range(b) if t not in (a, c))) for a, c in pairs]
        for mask in range(1 << n):
            live = {i for i in range(n) if mask >> i & 1}
            charge = 680000 * len(repeated & live) + sum(
                3400000 * len(r & live) + 3750200 * len(r - live) for r in shared)
            table = 0
            for i, row in enumerate(membership):
                occurrences = row.bit_count()
                if occurrences == 2:
                    table += 7480000 if i in live else 7500400
                elif occurrences > 2:
                    table += 680000 if i in live else 0
                    triples += 1
            assert table == charge <= 7500400 * len(repeated)
            checked += 1
            concentrated += bool(repeated and not charge)
    assert concentrated and triples
    assert 95*79200 >= 7500400
    assert 3400*43 > 79200+66768+200
    print("Configurations, incidences in at least three blocks,",
          "zero charge with repeats", checked, triples, concentrated)


if __name__ == "__main__":
    controls()
