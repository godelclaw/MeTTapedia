"""Five neighbour labels and a telescoping bound on a branching rim."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Labels(Law):
    """Test two distinct neighbours of the block that contains position zero."""
    def __init__(self, terms):
        super().__init__(terms, "labels")
        # A bit means that this edge of the five-cycle has equal endpoints.
        same = list(range(2, 7))
        invalid = self.any([self.both(t, same[i-1]) for i, t in enumerate(same)])
        # Left and right labels next to the block are two or three
        # places apart, hence unequal by the geometric exclusion.
        good_left = self.any([self.both(-same[-1], -same[0]),
                              self.both(same[-1], self.both(-same[-2], -same[0]))])
        good_right = self.both(same[0], self.both(-same[-1], -same[1]))
        self.finish([-invalid, -self.any([good_left, good_right])])
        self.control = terms.neg(self.sym(self.both(-invalid, -good_left)))


class Price(Law):
    def __init__(self, terms):
        super().__init__(terms, "price")
        # Two bits per site. The first is a mark, the second makes it
        # shared. The two initial bits are the preceding marks.
        a, b = 2, 3
        start = (b, self.both(a, b))
        bad, coins = [], []
        for p in (4, 6, 8, 10):
            bad.append(self.both(self.both(a, b), p))
            coins.extend([p, self.both(p, -(p+1))])
            a, b = b, p
        end = (b, self.both(a, b))

        def exact(row, k):
            # The second bit implies the first.
            return [-row[0], self.both(row[0], -row[1]), row[1]][k]

        counts = [1] + [-1]*8
        for coin in coins:
            for k in range(8, 0, -1):
                counts[k] = self.any([counts[k], self.both(coin, counts[k-1])])

        # 3 * paid + 2 * run_before <= 4 * length + 2 * run_after.
        # Enumerate just the two run lengths and the smallest overpayment.
        over = []
        for i in range(3):
            for j in range(3):
                threshold = (16 + 2*j - 2*i)//3 + 1
                over.append(self.both(self.both(exact(start, i), exact(end, j)),
                                      counts[threshold]))
        self.finish([-self.any(bad), self.any(over)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    label, price = cases
    admissible, missed = map(read, parts(neg(label.goal)))
    legal, over = map(read, parts(neg(price.goal)))
    for bits in range(1024):
        b = [(bits >> i) & 1 for i in range(10)]
        same = b[:5]
        ok = not any(v and same[i-1] for i, v in enumerate(same))
        has_block = ((not same[0] and not same[4]) or
                     (not same[0] and same[4] and not same[3]) or
                     (not same[4] and same[0] and not same[1]))
        require((admissible >> bits) & 1 == ok, "five-cycle hypothesis")
        require((missed >> bits) & 1 != has_block, "block at zero")
        row = b[:2] + b[2::2]
        allowed = all(sum(row[i:i+3]) < 3 for i in range(4))
        paid = sum(p*(2-s) for p, s in zip(b[2::2], b[3::2]))
        before, after = row[1]*(1+row[0]), row[-1]*(1+row[-2])
        require((legal >> bits) & 1 == allowed, "no three consecutive marks")
        require((over >> bits) & 1 == (3*paid+2*before > 16+2*after), "rim payment")
    require(read(label.goal) == read(price.goal) == full, "both laws")
    require(read(label.control) != full, "omitted right block")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Labels(terms), Price(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
