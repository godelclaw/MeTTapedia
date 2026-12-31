"""Two identities for midpoint colours, checked one bit at a time."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess

from circuit import Order, Terms, TRUE
from compose import link
from readback import require
from replay import HERE, check_bridge, produce, rejected, verify


class Identity(Order):
    """Reuse the gate and proof exporter with four independent projections."""

    def __init__(self, terms, name):
        self.terms, self.n = terms, name
        self.symbols = [None, TRUE, *terms.inputs.values()]
        self.gates = {}
        a, b, c, d = range(2, 6)

        def xor(x, y):
            return self.any([self.both(x, -y), self.both(-x, y)])

        if name == "triangle":
            left, right = xor(xor(a, b), xor(a, c)), xor(b, c)
        else:
            left, right = xor(xor(a, b), xor(c, d)), xor(xor(a, c), xor(b, d))
        self.sides = self.sym(left), self.sym(right)
        self.constraints = [self.any([left, right]), self.any([-left, -right])]
        self.bad = terms.conjoin([self.sym(t) for t in self.constraints])
        self.goal = terms.neg(self.bad)


def readback(blob, cases):
    """Evaluate the actual serialized operands, including falsifiable subterms."""
    _, count = unpack_from("<QQ", blob, 8)
    end = 24 + 32 * count
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))

    # Check the equations themselves. Two unrelated true formulas would
    # also pass a truth-table check of the final conjunction alone.
    def neg(t):
        return t[1] if t[0] == "not" else ("not", t)

    def meet(x, y):
        return ("and", x, y)

    def union(x, y):
        return neg(meet(neg(x), neg(y)))

    def xor(x, y):
        return union(meet(x, neg(y)), meet(neg(x), y))

    def equal(x, y):
        return neg(meet(union(x, y), union(neg(x), neg(y))))

    def evaluate(a, b, c, d, flip, combine):
        value = {0: (a, b), 1: (c, d)}
        for out, op, x, y in definitions:
            if op in (5, 6):
                value[out] = value[x][op - 5]
            elif op == 2:
                value[out] = flip(value[x])
            else:
                require(op == 3, "unexpected op")
                value[out] = combine(value[x], value[y])
        return value

    a, b, c, d = "abcd"
    identity = equal(xor(xor(a, b), xor(a, c)), xor(b, c))
    exchange = equal(xor(xor(a, b), xor(c, d)), xor(xor(a, c), xor(b, d)))
    shape = evaluate(a, b, c, d, neg, meet)
    require(shape[goal] == meet(identity, exchange), "unexpected equations")
    for a, b, c, d in product((0, 1), repeat=4):
        value = evaluate(a, b, c, d, lambda x: 1 - x, int.__and__)
        expected = [((a ^ b) ^ (a ^ c), b ^ c), ((a ^ b) ^ (c ^ d), (a ^ c) ^ (b ^ d))]
        for case, pair in zip(cases, expected, strict=True):
            require(tuple(value[t] for t in case.sides) == pair, "changed operand")
            require(value[case.goal] == int(pair[0] == pair[1]), "changed comparison")
        require(value[goal] == 1, "failed conjunction")


def prove_laws(um, bridge, dk, folder, capacity, make_cases, inspect, false_target):
    """Prove Boolean laws and check their serialization. Join multiple results in Dedukti."""
    check_bridge(bridge)
    folder.mkdir(parents=True)
    subprocess.run(
        [
            "make",
            "-s",
            "-f",
            "Makefile",
            "-f",
            HERE / "native.mk",
            f"SRC={HERE}",
            f"OUT={folder}",
            folder / "lift",
            folder / "join",
            "build-axioms",
            "check-solution",
            "build/four-color/independent-check",
            "sat/cadical/build/cadical",
        ],
        cwd=um,
        check=True,
    )
    subprocess.run(
        [um / "build-axioms", "--fragment", "bool", folder / "base.umd"], check=True
    )
    terms = Terms((folder / "base.umd").read_bytes(), capacity=capacity)
    cases = make_cases(terms)
    root = terms.conjoin([o.goal for o in cases])
    raw = terms.dump(root)
    inspect(raw, cases)
    (folder / "all.umd").write_bytes(raw)
    (folder / "challenge.umd").write_bytes(raw)
    steps = 0 if len(cases) == 1 else 3 + len(cases)
    for o in cases:
        d = folder / o.n
        d.mkdir()
        (d / "challenge.umd").write_bytes(terms.dump(o.goal))
        o.export(d)
        solve = subprocess.run(
            [
                um / "sat/cadical/build/cadical",
                "-q",
                "--lrat",
                "--no-binary",
                "input.cnf",
                "proof.lrat",
            ],
            cwd=d,
            capture_output=True,
        )
        require(solve.returncode == 20, o.n)
        r = produce(
            [
                folder / "lift",
                d / "challenge.umd",
                d / "circuit",
                d / "proof.lrat",
                d / "proof.ump",
            ]
        )
        verify(um, d, d / "proof.ump")
        steps += r["exported"]
    if len(cases) == 1:
        single = folder / cases[0].n
        require((single / "challenge.umd").read_bytes() == raw, "single goal")
        (folder / "all.ump").write_bytes((single / "proof.ump").read_bytes())
    else:
        steps += link(bridge, dk, folder, cases, root)
    print(steps, "instructions", verify(um, folder, folder / "all.ump"))
    broken = folder / "broken"
    broken.mkdir()
    (broken / "challenge.umd").write_bytes(terms.dump(false_target(cases)))
    rejected(um, broken, folder / "all.ump")


def main(um, bridge, dk, folder):
    # The negative control asks for b XOR c itself to be universally true.
    prove_laws(
        um,
        bridge,
        dk,
        folder,
        3,
        lambda terms: [Identity(terms, name) for name in ("triangle", "seam")],
        readback,
        lambda cases: cases[0].sides[1],
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
