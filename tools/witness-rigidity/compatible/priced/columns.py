"""Direct checks of the column factorization and the two small examples."""

from itertools import product


def factorizations(p, t):
    vectors = list(product(range(p), repeat=2))
    assignments = list(product([None, *range(t)], repeat=2))
    checked = 0
    for u in product(vectors, repeat=t):
        for v in vectors:
            for g in assignments:
                columns = [tuple(0 if i is None else u[i][r]*v[j] % p for r in range(2))
                           for j, i in enumerate(g)]
                right = [[v[j] if g[j] == i else 0 for j in range(2)] for i in range(t)]
                for j, col in enumerate(columns):
                    for r, entry in enumerate(col):
                        assert entry == sum(u[i][r]*right[i][j] for i in range(t)) % p
                if t == 1:
                    (a, c), (b, d) = columns
                    assert (a*d - b*c) % p == 0
                checked += 1
    return checked


def image(rows):
    return {tuple(sum(a*b for a, b in zip(row, x)) % 3 for row in rows)
            for x in product(range(3), repeat=len(rows[0]))}


if __name__ == "__main__":
    for p in (1, 2, 3, 4, 6):
        print(p, "modulus,", sum(factorizations(p, t) for t in (0, 1, 2) if t < 2 or p <= 4),
              "factorizations")
    assert len(image([(1, 2, 0), (2, 1, 0)])) == 3
    assert len(image([(1, 2, 0), (2, 2, 0)])) == 9
    print("Both ternary images checked on all 27 inputs")
