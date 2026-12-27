"""Audit eight cancellations independently in the integral basis of Z[z], z^4=-1."""

from itertools import combinations, product
from math import prod

# Each phase is an exponent mod 8. None means that a term is absent.
A, B, C = (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, -1, 1)
coefficients = (A, A, B, C, C)
patterns = (
    (0, 4, None, None, None),
    (None, None, None, 0, 4),
    (0, 3, 4, None, None),
    (3, 0, 4, None, None),
    (None, None, 2, 0, 1),
    (None, None, 2, 1, 0),
    (2, None, 4, 0, None),
    (1, None, 4, 5, None),
)


def check(pattern):
    total = [0] * 4
    indices = []
    for i, exponent in enumerate(pattern):
        if exponent is None:
            continue
        indices.append(i)
        for k, a in enumerate(coefficients[i]):
            q, r = divmod(k + exponent, 4)
            total[r] += (-1) ** q * a
    assert len(indices) in (2, 3) and not any(total)
    # A two- or three-term zero sum with no zero term has no vanishing proper subsum.
    return {(i, j): (pattern[i] - pattern[j]) % 8 for i, j in combinations(indices, 2)}


def main():
    assert all(map(any, coefficients))
    clauses = [check(pattern) for pattern in patterns]
    pairs = sorted(set().union(*clauses))
    # A value absent on its pair never hits a clause. Changing it to any
    # appearing value preserves every hit, even if a clause was deleted.
    choices = [sorted({c[p] for c in clauses if p in c}) for p in pairs]
    counts = [0] * len(clauses)
    hit_all = 0
    for assignment in product(*choices):
        q = dict(zip(pairs, assignment))
        missed = [
            i for i, c in enumerate(clauses) if not any(q[k] == v for k, v in c.items())
        ]
        if not missed:
            hit_all += 1
        if len(missed) == 1:
            counts[missed[0]] += 1
    print(prod(map(len, choices)), "assignments,", hit_all, "hit all eight")
    print("Deleting one condition at a time gives", counts)
    assert hit_all == 0 and min(counts) > 0


if __name__ == "__main__":
    main()
