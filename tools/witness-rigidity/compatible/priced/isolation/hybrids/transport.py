"""Exhaustive correlated repair on a Boolean cube and a bad marginal."""

from decimal import Decimal as D, getcontext
from itertools import product


def main():
    getcontext().prec = 55
    words = range(8)
    cases = empty = strict = 0
    for weights in ((1, 1, 1), (2, 0, 3), (0, 1, 0)):
        cost = [sum(w for j, w in enumerate(weights) if mask >> j & 1)
                for mask in words]
        energy = sum(w*w for w in weights)
        for mask in range(1, 256):
            cell = [x for x in words if mask >> x & 1]
            repair = [min(cell, key=lambda z: cost[x ^ z]) for x in words]
            edit = sum(cost[x ^ repair[x]] for x in words)
            # Use actual log inverse mass, which sharpens integer rounding.
            bound = (D(8)/len(cell)).ln() * energy
            assert 2 * (D(edit)/8)**2 <= bound
            for split in (1, 3, 5):
                def join(x, y):
                    return (x & split) | (y & ~split)
                allowed = {join(x, y) for x, y in product(cell, repeat=2)}
                score = [min(cost[z ^ u] for u in allowed) for z in words]
                for shift in words:
                    draws = [(x, x ^ shift) for x in words]
                    total = sum(score[join(x, y)] for x, y in draws)
                    assert all(score[join(repair[x], repair[y])] == 0 for x, y in draws)
                    assert total <= edit
                    assert 2 * (D(total)/8)**2 <= bound
                    cases += 1
                    empty += not any(x in cell and y in cell for x, y in draws)
                    strict += total < edit

    # E asks that the first coordinate be zero. A constant first donor
    # supplies one instead, so the gap is one at squared cost one.
    assert 2 * D(1)**2 > D(2).ln()
    print(cases, "couplings,", empty, "without joint membership,",
          strict, "strict cost comparisons")


if __name__ == "__main__":
    main()
