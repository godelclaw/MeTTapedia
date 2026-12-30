"""Exhaust deletion-minimal representatives and compare the two size parameters."""
from math import comb


def main():
    n = 4
    u = range(1 << n)
    terms = [sum(1 << z for z in u if not a & z) for a in u]
    # Truth tables on zero sets, including the empty conjunction and empty DNF.
    truth = [0]
    for v in terms:
        truth += [f | v for f in truth]
    total = minimal = critical = no_negative = costs = 0
    for b in range(n+1):
        promised = sum(1 << z for z in u if z.bit_count() <= b)
        for mask, value in enumerate(truth):
            total += 1
            g = [a for a in u if mask >> a & 1]
            if any((value ^ truth[mask ^ (1 << a)]) & promised == 0 for a in g):
                continue
            minimal += 1
            width = max((a.bit_count() for a in g), default=0)
            assert len(g) <= comb(width+b, b)
            support = 0
            for a in g:
                support |= a
                assert any(z.bit_count() <= b and not a & z and
                           all(z & c for c in g if c != a) for z in u)
            for k in range(5):
                if b >= 2 and width >= b:
                    d = b+width
                    m = min(d, b*(d+k+1)//(b+1))
                    assert support.bit_count()+k*len(g) <= m+comb(m, b)*(d-m+k)
                    costs += 1
            if value & promised == promised:
                no_negative += 1
                if 0 not in g:
                    critical += 1
                    tau = min(z.bit_count() for z in u if not value >> z & 1)
                    assert tau == b+1
                    assert len(g) <= comb(width+tau-1, width)
    sharp = 0
    for a in range(1, 5):
        for b in range(1, 5):
            n = a+b
            full = [x for x in range(1 << n) if x.bit_count() == a]
            assert len(full) == comb(a+b, a)
            assert all(sum(not z & c for c in full) == 1
                       for z in range(1 << n) if z.bit_count() == b)
            sharp += 1
    print(total, "menus and budgets,", minimal, "irredundant,", no_negative,
          "of these always positive,", critical, "critical,", sharp, "sharp cases,", costs, "price tests")


if __name__ == "__main__":
    main()
