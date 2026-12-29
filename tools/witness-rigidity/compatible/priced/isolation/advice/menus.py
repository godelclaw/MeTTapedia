"""Exhaustive binary templates and finite controls for reliable partial output."""
from fractions import Fraction
from itertools import product


def verify():
    universe = 255
    columns = range(256)
    seeds = tuple(product(range(8), range(2), range(8)))
    failures = [0 for _ in columns]
    tests = abstain = 0
    for i, (mask, offset, d) in enumerate(seeds):
        # The positive input enables no label. Each negative input enables
        # exactly one of the two labels, testing necessity as well as sufficiency.
        anchor = 1 << d
        zero = sum(1 << x for x in range(8) if (mask & x).bit_count() % 2 == offset)
        models = (anchor, anchor | zero, anchor | (universe ^ zero))
        for col in columns:
            rest = col & ~anchor
            good = not col & anchor or (rest & zero and rest & ~zero)
            correct = tuple((col & m).bit_count() == 1 for m in models)
            decodes = all(not ok or (bool(col & anchor) == (j == 0))
                          for j, ok in enumerate(correct))
            assert decodes == bool(good)
            if not good:
                failures[col] |= 1 << i
            # A selector issuing the column on a single row is reliable
            # exactly when the selected row has a unique hit.
            for row in range(3):
                if correct[row] and good:
                    assert (bool(col & anchor) and row == 0) or (not col & anchor and row)
                abstain += not correct[row]
            tests += 1
    assert max(x.bit_count() for x in failures) == 2*len(seeds)//8
    saturated = 0
    alpha = Fraction(1, 7)
    for a, b in product(columns, repeat=2):
        bad = (failures[a] | failures[b]).bit_count()
        beta = Fraction(bad, len(seeds))
        assert beta <= Fraction(4, 8)
        saturated += beta == Fraction(4, 8)
        extremal = (bad + (len(seeds)-bad)*alpha)/len(seeds)
        assert extremal <= alpha+(1-alpha)*Fraction(4, 8)
    # Once the template is revealed, choosing its anchor singleton always
    # defeats decoding. With a fixed column the failure probability is 1/8.
    assert all(failures[1 << d] >> i & 1 for i, (_, _, d) in enumerate(seeds))
    assert all(failures[1 << d].bit_count() == len(seeds)//8 for d in range(8))
    # A universal column succeeds at the positive row for a surjective
    # affine map and fails at both negative rows. A choice that is checked
    # only where used could issue there and abstain everywhere else.
    assert not failures[universe] >> seeds.index((1, 0, 0)) & 1
    assert saturated > 0
    return tests, abstain, len(columns)**2, saturated


if __name__ == "__main__":
    print(verify())
