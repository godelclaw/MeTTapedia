"""Check the pure-clique grids and rounding inequalities with integer arithmetic."""
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, factorial


def grid(b, x):
    return ceil(x/factorial(b))*factorial(b)+1


def direct(n, u, b, p, x):
    starters = {2: ((0, 1),), 3: ((0, 1, 3),), 4: ((0, 1, 3, 9),)}
    q = Fraction(n, u)
    s = grid(b, x*q/p)
    size = ceil(Fraction(n, p))
    w = u//b
    assert size <= s*w
    rows = []
    for base in starters[b]:
        for t in range(p):
            for i, j in product(range(s), repeat=2):
                row = set()
                for a, g in enumerate(base):
                    k = (g+t) % p
                    row.update(k*size+z for z in range((j-a*i) % s, size, s))
                rows.append(row)
    width = u//2
    chunks = grid(1, 3*q/p)
    assert size <= width*chunks
    for g in range(p):
        for i, j in combinations(range(chunks), 2):
            rows.append({g*size+z for z in range(size) if z//width in (i, j)})
    assert len(rows) == p*s*s + p*comb(chunks, 2)
    assert max(map(len, rows)) <= u
    hits = {pair for row in rows for pair in combinations(sorted(row & set(range(n))), 2)}
    assert len(hits) == comb(n, 2)
    return len(hits)


def main():
    total = checks = 0
    for b, p in ((2, 3), (3, 7), (4, 13)):
        for u in (b, b*b, b*b+b-1):
            for n in (p*3+1, 10*p-1, 13*p):
                total += direct(n, u, b, p, b+(b != u))
    for p, u, n in product(range(1, 32), range(2, 48), range(2, 130)):
        q = Fraction(n, u)
        assert ceil(Fraction(n, p)) <= grid(1, 3*q/p)*(u//2)
        assert Fraction(u, u-1) - 1/q <= Fraction(comb(n, 2), comb(u, 2))/q**2
        checks += 1
    # Reducing the chunk coefficient from 3 to 2 can fail at odd caps.
    assert ceil(Fraction(99, 3)) > grid(1, 2*Fraction(99, 3)/3)*(3//2)
    print(total, checks)


if __name__ == "__main__":
    main()
