"""Direct small-set validity, partitions and the numerical threshold interval."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "post"))
from equality import columns


def isolating(n, a, cols):
    return all(any((s & c).bit_count() == 1 for c in cols)
               for s in range(1, 1 << n) if s.bit_count() <= a)


def pairs():
    valid = solved = 0
    for n, q, k in [(6, 2, 3), (6, 3, 2), (4, 2, 2), (5, 2, 2)]:
        table = columns(n, q)
        for f in product(range(1 << n), repeat=k):
            if not isolating(n, 2, f):
                continue
            valid += 1
            for row in table:
                mask = -1
                for c in f:
                    mask &= row[c]
                if mask:
                    solved += 1
                    break
    assert solved == valid > 0
    return valid


def obstruction():
    # Appending any valid list preserves the failure of forced decoding.
    n, q = 6, 2
    table = columns(n, q)
    base = (3, 12, 48)
    count = 0
    for extra in product(range(1 << n), repeat=3):
        if not isolating(n, 2, extra):
            continue
        f = base + extra
        assert isolating(n, 2, f)
        for row in table:
            ok = -1
            for c in f:
                ok &= row[c]
            assert not ok
        count += 1
    assert count > 0
    return count


def numeric():
    total = 0
    for n, u, d in product(range(1, 70), (32, 33, 65, 1024), range(2, 7)):
        b = u * (n + 2)
        k = b ** d
        cost = (n+2)*8*(b+1)
        assert 2*cost <= k
        q = (1 << n) // (k-cost)
        for size in (q, q+1, 2, k):
            if (k-cost)*size < (1 << n):
                assert k*size < (2 << n)
            if k*size <= (1 << n) and size:
                assert (k-cost)*size < (1 << n)
            total += 1
    return total


if __name__ == "__main__":
    print(pairs(), "pair-valid lists,", obstruction(), "extensions,", numeric(), "bounds")
