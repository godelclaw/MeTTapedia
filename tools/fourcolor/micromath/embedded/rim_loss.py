"""Two local estimates for counting with one large vertex exposed."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class SharedHexagon(Law):
    """High at zero and a second high in positions one through five."""

    def __init__(self, terms):
        super().__init__(terms, "shared")
        bare = list(range(2, 8))
        high = list(range(8, 11))

        def select(n):
            t = 1
            for i, b in enumerate(high):
                t = self.both(t, b if n >> i & 1 else -b)
            return t

        def near(i):
            return self.any([bare[i-1], bare[i], bare[(i+1) % 6]])

        far = self.any([self.both(select(i), -near(i)) for i in range(1, 6)])
        apart = -self.any([self.both(bare[i-1], t) for i, t in enumerate(bare)])
        two = self.any([self.both(t, bare[j]) for i, t in enumerate(bare) for j in range(i)])
        legal = self.both(-near(0), apart)
        self.finish([self.both(legal, far), two])
        self.control = terms.neg(self.sym(self.both(legal, two)))


class Window(Law):
    """Pentagon flags, a hexagon flag and shared incidence determine the cost."""

    def __init__(self, terms):
        super().__init__(terms, "window")
        a, b, c, six, shared = range(2, 7)
        low = self.any([b, six])
        gap = self.both(self.both(a, c), low)
        legal = self.both(-self.both(b, six), self.any([-gap, shared]))

        # Encode loss plus six times the middle flag as a count of true bits.
        lone_five = self.both(b, -shared)
        lone_six = self.both(six, -shared)
        unused = [-lone_five]*5 + [-b]
        # The last four units are paid by a six alone, one unit if shared.
        unused += [self.both(-b, -six)] + [self.both(-b, -lone_six)]*3
        rhs = unused + [b]*6
        ge = [1] + [-1]*9
        for bit in rhs:
            for j in range(9, 0, -1):
                ge[j] = self.any([ge[j], self.both(bit, ge[j-1])])
        bad = self.any([-ge[3], self.both(self.any([a, c]), -ge[6]),
                        self.both(self.both(a, c), -ge[9])])
        self.finish([legal, bad])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    pairs = [tuple(map(read, parts(neg(c.goal)))) for c in cases]
    for code in range(1024):
        flags = [code >> i & 1 for i in range(10)]
        x, h = flags[:6], (code >> 6) & 7
        apart = not any(x[i-1] and u for i, u in enumerate(x))
        far = 0 < h < 6 and all(not x[(i+j) % 6] for i in (0, h) for j in (-1, 0, 1))
        a, b, c, six, shared = flags[:5]
        ok = not (b and six) and (not (a and c and (b or six)) or shared)
        cost = (5 if shared else 0) if b else ((9 if shared else 6) if six else 10)
        expected = [(far and apart, sum(x) > 1), (ok, 3+3*a+3*c > cost+6*b)]
        for (u, v), (legal, fail) in zip(pairs, expected):
            require((u >> code) & 1 == legal, "premise")
            require((v >> code) & 1 == fail, "cost")
    require(all(read(c.goal) == full for c in cases), "local estimates")
    require(read(cases[0].control) != full, "second large neighbour is necessary")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [SharedHexagon(terms), Window(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
