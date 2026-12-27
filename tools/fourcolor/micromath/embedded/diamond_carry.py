"""Binary addition at a capped diamond, one column at a time.

The first three inputs are the current bits of A, B and C. Six inputs
supply the carries for the additions A+B, T+A, B+C, L+M, B+B, E+B.
The two final sums must agree. Their difference cancels all internal
wires and leaves the column law for B = 2A + C.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Column(Law):
    def __init__(self, terms, incoming):
        super().__init__(terms, "carry" + str(incoming))
        self.incoming = incoming
        a, b, c = 2, 3, 4
        carries = list(range(5, 11))
        new = []

        def add(x, y):
            k = carries[len(new)]
            p = self.xor(x, y)
            new.append(self.any([self.both(x, y), self.both(p, k)]))
            return self.xor(p, k)

        t = add(a, b)
        left = add(t, a)
        other = add(b, c)
        first = add(left, other)
        e = add(b, b)
        second = add(e, b)

        def at_least(row, n):
            # The signed carry is the number of set bits in
            # this list minus the two complemented inputs.
            q = [1] + [-1]*n
            for x in row[:4] + [-v for v in row[4:]]:
                for j in range(n, 0, -1):
                    q[j] = self.any([q[j], self.both(x, q[j-1])])
            return q[n]

        def delta(row, n):
            return self.both(at_least(row, n+2), -at_least(row, n+3))

        low = self.xor(c, 1 if incoming == 1 else -1)
        high = (-1, c, 1)[incoming]
        next_digit = self.xor(a, high)
        top = self.both(a, high)
        outgoing = [self.both(-next_digit, -top), next_digit, top]
        good = self.any([self.both(x, delta(new, j)) for j, x in enumerate(outgoing)])
        ok = delta(carries, incoming)
        agree = -self.xor(first, second)
        mismatch = self.any([self.xor(low, b), -good])
        self.finish([ok, agree, mismatch])
        self.control = terms.neg(terms.conjoin([self.sym(ok), self.sym(mismatch)]))


def expected(incoming, bits):
    a, b, c, i, j, k, l, m, n = ((bits >> t) & 1 for t in range(9))
    ii, t = divmod(a+b+i, 2)
    jj, left = divmod(t+a+j, 2)
    kk, other = divmod(b+c+k, 2)
    ll, first = divmod(left+other+l, 2)
    mm, e = divmod(2*b+m, 2)
    nn, second = divmod(e+b+n, 2)
    delta = ii + jj + kk + ll - mm - nn
    wrong = not (0 <= delta <= 2 and 2*a + c + incoming == b + 2*delta)
    return [i+j+k+l-m-n == incoming, first == second, wrong]


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for law in cases:
        ab, c = parts(neg(law.goal))
        a, b = parts(ab)
        fields = [read(t) for t in (a, b, c)]
        count = 0
        for bits in range(1024):
            row = expected(law.incoming, bits)
            require([(v >> bits) & 1 for v in fields] == row, law.n)
            count += int(all(row[:2]))
        require(count and read(law.goal) == full, "missing column")
        require(read(law.control) != full, "separated totals")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Column(terms, i) for i in range(3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
