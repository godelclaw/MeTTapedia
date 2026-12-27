"""Direct fillings or earlier exchanges for three hexagon layouts."""

from argparse import ArgumentParser
from pathlib import Path
import re

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


LEAN = Path(__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor"
PROFILES = {
    "565556": ("Quad", "0120a0bc", 18),
    "565666": ("Pair", "0120ab0c0d", 54),
    "565656": ("Three", "0120ab0cd", 36),
}


def choices(profile):
    name, mask, _ = PROFILES[profile]
    text = (LEAN / f"LocalPortFlood{name}Turns.lean").read_text()
    result = []
    for kind, width in (("stops", 7), ("stalls", len(mask))):
        found = re.findall(rf"^def {kind}{profile} : List ℕ := \[([0-3,\s]+)\]", text, re.M)
        require(len(found) == 1, "unique input list")
        rows = [s.strip() for s in found[0].split(",")]
        require(len(rows) == len(set(rows)) and all(len(s) == width for s in rows), kind)
        result.append([tuple(map(int, row)) for row in rows])
    return result


class Pivot(Law):
    def __init__(self, terms, profile):
        super().__init__(terms, "rim" + profile)
        require(len(terms.inputs) == 10, "ten input bits")
        self.profile = profile
        stops, stalls = choices(profile)
        _, mask, _ = PROFILES[profile]

        def colour(x):
            return tuple(1 if (x >> i) & 1 else -1 for i in range(2))

        def same(u, v):
            return -self.any([self.xor(i, j) for i, j in zip(u, v)])

        xs = {c: (2 + 2*i, 3 + 2*i) for i, c in enumerate("abcd")}
        row = [colour(int(c)) if c.isdigit() else xs[c] for c in mask]
        valid = -self.any([same(u, colour(0)) for u in xs.values() if u in row] +
                          [same(u, v) for u, v in zip(row, row[1:] + row[:1])])
        # Each petal reads both end positions of its interval.
        ends = [0]
        for x in profile:
            ends.append(ends[-1] + int(x) - 4)
        require(ends[-1] == len(row), "length")

        def opens(word, fill):
            hub, *ring = fill
            require(hub not in ring and all(a != b for a, b in zip(ring, ring[1:] + ring[:1])),
                    "hub and petals")
            return -self.any([same(word[j % len(row)], colour(x))
                              for x, a, b in zip(ring, ends, ends[1:]) for j in range(a, b+1)])

        # A nonzero colour is 1, 2 or 3 according to whether it
        # matches the new first entry, the second, or neither.
        def rename(word):
            return [self_pair(x, word[1], word[2]) for x in word]

        def self_pair(x, a, b):
            live = -same(x, colour(0))
            return self.both(live, -same(x, b)), self.both(live, -same(x, a))

        words = [row]
        if profile == "565656":
            words.extend(rename(row[i:] + row[:i]) for i in (3, 6))
        immediate = self.any([opens(w, f) for w in words for f in stops])

        def later(allowed):
            return self.any([-self.any([-same(x, colour(t)) for x, t in zip(w, u)])
                             for w in words for u in allowed])

        exchange = later(stalls)
        self.fields = list(map(self.sym, (valid, -immediate, -exchange)))
        if profile == "565656":
            rest = [u for u in stalls if u != tuple(map(int, "012023031"))]
            self.broken = terms.neg(terms.conjoin(
                [self.sym(valid), self.sym(-immediate), self.sym(-later(rest))]))
        self.finish([valid, -immediate, -exchange])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require([c.profile for c in cases] == list(PROFILES), "layouts")
    for case in cases:
        tag = case.profile
        _, mask, count = PROFILES[tag]
        stops, stalls = choices(tag)
        a, b = parts(neg(case.goal))
        require((*parts(a), b) == tuple(case.fields), "three tests")
        fields = list(map(read, case.fields))
        legal, delayed = set(), set()
        for u in range(1024):
            w = tuple(int(c) if c.isdigit() else (u >> (2 * "abcd".index(c))) & 3 for c in mask)
            valid = all(x != 0 for x, c in zip(w, mask) if c.isalpha()) and all(
                w[i] != w[i-1] for i in range(len(w)))
            require((fields[0] >> u) & 1 == valid, "admissible words")
            if not valid:
                continue
            legal.add(w)
            orbit = [w]
            if tag == "565656":
                for i in (3, 6):
                    names = {}
                    orbit.append(tuple(names.setdefault(x, len(names)) for x in w[i:] + w[:i]))

            def accepts(v, fill):
                start, *petals = fill
                pos = 0
                for i, c in enumerate(petals):
                    size = int(tag[i]) - 4
                    if c in (start, petals[i-1]) or c in (v+v)[pos:pos+size+1]:
                        return False
                    pos += size
                return True

            direct = any(accepts(v, f) for v in orbit for f in stops)
            exchange = any(v in stalls for v in orbit)
            require([(r >> u) & 1 for r in fields[1:]] == [not direct, not exchange], tag)
            if not direct:
                delayed.add(w)
            if tag == "565656":
                require((read(case.broken) >> u) & 1 == (w != tuple(map(int, "012023031"))),
                        "omitted orbit")
        require(len(legal) == count and 0 < len(delayed) < count, "layout counts")
        require(read(case.goal) == full, "coverage")
        print(tag, len(legal), "distinct words,", len(delayed), "need an exchange")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Pivot(t, tag) for tag in PROFILES],
               readback, lambda cs: cs[-1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
