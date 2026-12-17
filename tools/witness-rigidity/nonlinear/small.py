"""Enumerate shortest quadratic codes of the two punctured cubes at small sizes.

The search tests whether all code bits can have degree < r. All computations
use integer residues modulo three. Run normally with Python 3.10 or later.
"""
from itertools import product
from endpoint import eliminate


def restrictions(k, live):
    """Row reduce the evaluations, then try every binary pivot assignment."""
    a = [[int(x & u == u) for x in live]
         for u in range(1 << k) if u.bit_count() <= 2]
    piv = eliminate(a, len(live))
    free = sorted(set(range(len(live))) - set(piv))
    columns = [[(i, a[i][j]) for i in range(len(piv)) if a[i][j]] for j in free]
    answer = []
    for bits in product(range(2), repeat=len(piv)):
        vals = [sum(bits[i]*t for i, t in col) % 3 for col in columns]
        if 2 in vals or sum(bits)+sum(vals) != (1 << (k-2)):
            continue
        row = sum(t << i for i, t in zip(piv, bits)) + sum(t << i for i, t in zip(free, vals))
        answer.append(row)
    return answer


def search(r, distance):
    k = r + 1
    # Translate one hole to zero and permute the other to an initial segment.
    live = [x for x in range(1 << k) if x not in (0, (1 << distance)-1)]
    rows = restrictions(k, live)
    full = (1 << len(live)) - 1
    bank = {}
    count = 0

    def visit(cells, start):
        nonlocal count
        if len(cells) == 1 << r:
            count += 1
            arm = full ^ cells[0]
            words = [live[z.bit_length()-1] for z in cells[1:]]
            # The unique value at the origin annihilating the top coefficient.
            original = tuple(sum((-1)**(s.bit_count()+1) * (x >> i & 1)
                                 for s, x in enumerate(words, 1)) % 3 for i in range(k))
            if (cells[0], original) in bank:
                return words, bank[cells[0], original]
            bank[arm, original] = words
            return
        expect = (1 << (r-1)) // len(cells)
        for j in range(start, len(rows)):
            v = rows[j]
            if any((v & x).bit_count() != expect for x in cells):
                continue
            result = visit([x & ~v for x in cells]+[x & v for x in cells], j+1)
            if result:
                return result

    hit = visit([full], 0)
    return len(rows), count, hit


def verifies(rows, values, n, degree):
    system = [[int(x & u == u) for u in range(1 << n) if u.bit_count() <= degree]
              + [v] for x, v in zip(rows, values, strict=True)]
    eliminate(system, len(system[0]) - 1)
    return all(any(line[:-1]) or not line[-1] for line in system)


def verify_hit(r, distance, hit):
    physical = [x << a for a in (0, r) for x in range(1, 1 << r)]
    words = hit[0] + hit[1]
    assert len(set(words)) == len(words)
    assert set(range(1 << (r+1))) - set(words) == {0, (1 << distance)-1}
    for i in range(2*r):
        assert verifies(words, [x >> i & 1 for x in physical], r+1, 2)
    for i in range(r+1):
        assert verifies(physical, [x >> i & 1 for x in words], 2*r, r-1)


if __name__ == '__main__':
    for size in (2, 3, 4):
        for d in range(1, size+2):
            rows, tried, hit = search(size, d)
            assert bool(hit) == ((size, d) in {(2, 1), (3, 1), (3, 2)})
            if hit:
                verify_hit(size, d, hit)
            print(size, d, rows, tried, hit, flush=True)
