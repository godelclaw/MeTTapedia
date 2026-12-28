"""How pentagons send votes and share the missing directions."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Load(Rim):
    """Five neighbour flags followed by their five activity flags."""

    def __init__(self, terms):
        super().__init__(terms, "endcharge")
        marked = list(range(2, 7))
        branch = self.at_least(marked, 3)
        ends = [self.both(bit, -(i+7)) for i, bit in enumerate(marked)]
        adjacent = self.any(self.both(x, marked[i-1]) for i, x in enumerate(marked))
        sparse = -self.at_least(marked, 2)
        leaf = self.any(ends)
        legal = self.any([sparse, self.both(-branch, adjacent), leaf])
        votes = [self.both(-p, -self.both(marked[i-1], marked[(i+1) % 5]))
                 for i, p in enumerate(marked)]
        # A heavy pentagon bills three per leaf, one per active neighbour
        # on a branch. Include a unit for each marked position of a branch.
        bills = [self.both(bit, branch) for bit in marked] + ends * 2
        bills += [self.both(bit, -branch) for bit in ends]
        ok = self.any([self.at_least(votes, 3), self.at_least(votes*2 + bills, 5)])
        self.control = terms.neg(self.sym(self.both(-branch, -ok)))
        self.finish([legal, -ok])


class Receive(Rim):
    """Votes arriving at a heptagon."""

    def __init__(self, terms):
        super().__init__(terms, "endcapacity")
        votes = list(range(2, 9))
        triple = self.any(self.all_of((votes*2)[i:i+3]) for i in range(7))
        self.finish([-triple, self.at_least(votes, 5)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    tables = [0] * 4
    for code in range(1024):
        five = {i for i in range(5) if code >> i & 1}
        active = {i for i in five if code >> (i+5) & 1}
        leaves = five - active
        together = len(five) == 2 and max(five)-min(five) in (1, 4)
        law = len(five) < 2 or together or bool(leaves)
        sent = sum(i not in five and not {(i-1) % 5, (i+1) % 5} <= five
                   for i in range(5))
        loss = max(0, 4-sent)
        bill = 0 if loss < 2 else 3*len(leaves) + (len(active) if len(five) >= 3 else 0)
        incoming = {i for i in range(7) if code >> i & 1}
        fits = all(any((i+j) % 7 not in incoming for j in range(3)) for i in range(7))
        for i, test in enumerate((law, 2*loss > 3+bill, fits, len(incoming) >= 5)):
            tables[i] |= test << code
    for i, law in enumerate(cases):
        a, b = parts(neg(law.goal))
        require([read(a), read(b)] == tables[2*i:2*i+2], law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[0].control) >> (5+5*32) & 1), "separated active neighbours")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Load(terms), Receive(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
