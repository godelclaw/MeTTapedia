"""Direct fillings or earlier exchanges for anchored pentagons and hexagons."""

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
TIES = {
    "55556": ("TieTurns55556", "010abc", 21),
    "55566": ("TieTurns55566", "010ab0c", 18),
    "56556": ("TieTurns56556", "01ab0cd", 42),
    "55666": ("TieTurns55666", "01ab0c0d", 63),
    "56566": ("TieTurns56566", "01a0bc0d", 36),
}
SEAMS = {
    "565565": ("SewnTurns565565", "0120a0bc", 18),
    "565665": ("SewnTurns565665", "0120ab0cd", 36),
    "566665": ("SewnTurns566665", "0120a0b0cd", 54),
}
THIRD = {
    "566555": ("ThirdTurns", "0120a0bc", 18),
    "566655": ("ThirdTurns", "0120a0b0c", 27),
}
AXIAL = {
    "565656": ("AxialShort", "0120a0b0c", 27),
    "565666": ("AxialLong", "0120a0bc0d", 54),
}
AXIAL_OMIT = {"565666": "0120103201"}
FLANKS = {
    "565666": ("FlankTurns565666", "010abc0d0e", 189),
    "566566": ("FlankTurns566566", "010ab0cd0e", 108),
    "566666": ("FlankTurns566666", "010ab0c0d0e", 162),
}
FLANK_OMIT = {"566666": "01012010302"}
LAYOUTS = {**PROFILES, **TIES, **SEAMS, **THIRD}
OMIT = {"565656": "012023031", "56566": "01201201", "566665": "0120101023",
        "566655": "012020301"}


def choices(profile, axial, flanks):
    name, mask, _ = (FLANKS if flanks else AXIAL if axial else LAYOUTS)[profile]
    suffix = name + "Turns" if profile in PROFILES and not (axial or flanks) else name
    text = (LEAN / f"LocalPortFlood{suffix}.lean").read_text()
    result = []
    names = (("flankEnds", "flankWait") if flanks else
             ("axialEnds", "axialWait") if axial else ("stops", "stalls"))
    for kind, width in zip(names, (len(profile) + 1, len(mask))):
        found = re.findall(rf"^def {kind}{profile} : List ℕ := \[([0-3,\s]+)\]", text, re.M)
        require(len(found) == 1, "unique input list")
        rows = [s.strip() for s in found[0].split(",")]
        require(len(rows) == len(set(rows)) and all(len(s) == width for s in rows), kind)
        result.append([tuple(map(int, row)) for row in rows])
    return result


class Pivot(Law):
    def __init__(self, terms, profile, axial, flanks):
        super().__init__(terms, "rim" + profile)
        require(len(terms.inputs) == 10, "ten input bits")
        self.profile = profile
        stops, stalls = choices(profile, axial, flanks)
        _, mask, _ = (FLANKS if flanks else AXIAL if axial else LAYOUTS)[profile]
        omit = FLANK_OMIT if flanks else AXIAL_OMIT if axial else OMIT

        def colour(x):
            return tuple(1 if (x >> i) & 1 else -1 for i in range(2))

        def same(u, v):
            return -self.any([self.xor(i, j) for i, j in zip(u, v)])

        xs = {c: (2 + 2*i, 3 + 2*i) for i, c in enumerate("abcde")}
        row = [colour(int(c)) if c.isdigit() else xs[c] for c in mask]
        forbidden = [] if flanks or profile in TIES else [
            same(u, colour(0)) for u in xs.values() if u in row]
        valid = -self.any(forbidden + [same(u, v) for u, v in zip(row, row[1:] + row[:1])])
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
        if profile == "565656" and not axial:
            words.extend(rename(row[i:] + row[:i]) for i in (3, 6))
        if profile in ("565565", "566665"):
            words.append(rename(row[:1] + row[:0:-1]))
        if flanks or profile in TIES:
            # The first edge is 01. The other naming exchanges 2 with 3.
            words.append([(self.xor(a, b), b) for a, b in row])
        immediate = self.any([opens(w, f) for w in words for f in stops])

        def later(allowed):
            return self.any([-self.any([-same(x, colour(t)) for x, t in zip(w, u)])
                             for w in words for u in allowed])

        exchange = later(stalls)
        self.fields = list(map(self.sym, (valid, -immediate, -exchange)))
        if profile in omit:
            rest = [u for u in stalls if u != tuple(map(int, omit[profile]))]
            self.broken = terms.neg(terms.conjoin(
                [self.sym(valid), self.sym(-immediate), self.sym(-later(rest))]))
        self.finish([valid, -immediate, -exchange])


def readback(raw, cases, profiles, axial, flanks):
    omit = FLANK_OMIT if flanks else AXIAL_OMIT if axial else OMIT
    read, neg, parts, full = decode(raw, cases)
    require([c.profile for c in cases] == list(profiles), "layouts")
    for case in cases:
        tag = case.profile
        _, mask, count = profiles[tag]
        stops, stalls = choices(tag, axial, flanks)
        a, b = parts(neg(case.goal))
        require((*parts(a), b) == tuple(case.fields), "three tests")
        fields = list(map(read, case.fields))
        legal, delayed = set(), set()
        for u in range(1024):
            w = tuple(int(c) if c.isdigit() else (u >> (2 * "abcde".index(c))) & 3 for c in mask)
            valid = all(w[i] != w[i-1] for i in range(len(w)))
            if not flanks and tag not in TIES:
                valid &= all(x != 0 for x, c in zip(w, mask) if c.isalpha())
            require((fields[0] >> u) & 1 == valid, "admissible words")
            if not valid:
                continue
            legal.add(w)
            orbit = [w]
            if tag == "565656" and not axial:
                for i in (3, 6):
                    names = {}
                    orbit.append(tuple(names.setdefault(x, len(names)) for x in w[i:] + w[:i]))

            if tag in SEAMS and tag == tag[::-1]:
                names = {}
                orbit.append(tuple(names.setdefault(w[-i], len(names)) for i in range(len(w))))
            if flanks or tag in TIES:
                orbit.append(tuple((0, 1, 3, 2)[i] for i in w))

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
            if tag in omit:
                require((read(case.broken) >> u) & 1 == (tuple(map(int, omit[tag])) not in orbit),
                        "omitted orbit")
        require(len(legal) == count and 0 < len(delayed) < count, "layout counts")
        require(read(case.goal) == full, "coverage")
        print(tag, len(legal), "distinct words,", len(delayed), "need an exchange")


def main(um, bridge, dk, folder, ties=False, seams=False, third=False, axial=False,
         flanks=False):
    profiles = AXIAL if axial else THIRD if third else SEAMS if seams else TIES if ties else PROFILES
    if flanks:
        profiles = FLANKS
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Pivot(t, tag, axial, flanks) for tag in profiles],
               lambda raw, cs: readback(raw, cs, profiles, axial, flanks), lambda cs: cs[-1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--ties", action="store_true", help="allow unmarked sites of colour zero")
    group.add_argument("--seams", action="store_true", help="two consecutive pentagonal petals")
    group.add_argument("--third", action="store_true", help="seam between hexagons after a pentagon")
    group.add_argument("--axial", action="store_true", help="large face on a private rim site")
    group.add_argument("--flanks", action="store_true", help="private site beside a pentagon")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.ties, args.seams, args.third,
         args.axial, args.flanks)
