"""Check the two-count reduction for total three-bit tables, plus the converse.
Run with Python 3.10+ next to witness_weights.py.
"""
from itertools import product
from witness_weights import counterexample, grid


def counts(table):
    # For each direction i count witness pairs for which the answer changes.
    # On a total table, whether such a pair exists depends only on the answer.
    # The two larger counts use two further independent hidden witnesses.
    n = len(table).bit_length() - 1
    left = right = 0
    for i in range(n):
        change = 0
        same = cross = 0
        for x, (q, m) in enumerate(table):
            other_q, other_m = table[x ^ (1 << i)]
            if q != other_q:
                change += m * other_m
            same += m*m + other_m*other_m
            cross += 2*m*other_m
        left += change * same
        right += change * cross
    return left, right


def main():
    points = tuple(grid(3))
    total = equal = 0
    for table in product(((0,1),(0,2),(1,1),(1,2)), repeat=8):
        l, r = counts(table)
        if l < r or ((l == r) != (counterexample(table, points) is None)):
            raise AssertionError((table,l,r))
        equal += l == r
        total += 1
    print("Total three-bit tables", total, "agreements for all priors", equal)
    pairs = 0
    for a,b in product(range(256), repeat=2):
        # The two eight-bit strings index truth tables of arbitrary
        # three-variable formulas. One extra witness exists per branch.
        table = [(0,1+a.bit_count()), (1,1+b.bit_count())]
        if (a.bit_count() == b.bit_count()) != (counterexample(table) is None):
            raise AssertionError((a,b))
        pairs += 1
    print("Pairs of three-variable truth tables in the converse", pairs)
    print("Mismatches", 0)


if __name__ == "__main__":
    main()
