"""One shared Boolean decision on the other arc of a pentagon or hexagon."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Contact(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        both, some, xor = self.both, self.any, self.xor
        row = list(range(2, 10))
        if name == 'arc':
            # x-a-b-c-d-y, with a on the left cycle and d on the right.
            # In a pentagon identify c=d and disable the last edge.
            # u,v,w select ab,bc,cd. The remaining flags label b and c.
            six, u, v, w, bl, br, cl, cr = row
            adj = [some([u, bl]), some([w, cr]),
                   some([v, -xor(bl, cl)]), some([v, -xor(br, cr)])]
            match = -both(v, some([u, w]))
            labels = -some([both(bl, br), both(cl, cr)])
            # A link joins the two marked components. If no link occurs,
            # the middle edge is on a third cycle, free to change phase.
            links = [both(u, br), both(v, some([both(bl, cr), both(br, cl)])), both(w, cl)]
            spare = both(both(u, w), -some([bl, br, cl, cr]))
            self.no_link = -some(links)
            choices = links + [spare]
            clash = some(both(i, j) for i, j in combinations(choices, 2))
            self.finish([some([six, -w]), match, labels, *adj, some([-some(choices), clash])])
        elif name in ('phase', 'consistent'):
            # Each mask records the phases requested by a piece on
            # one common cycle. A marked cycle cannot be flipped.
            keep, flip, stay, change, marked = row[:5]
            joint = some([-some([flip, change]), -some([keep, stay, marked])])
            clash = some([both(flip, keep), both(change, stay), both(flip, stay),
                          both(change, keep), both(marked, some([flip, change]))])
            self.finish([joint, clash] if name == 'phase' else [-joint, -clash])
        elif name == 'seven':
            # At size seven the integral capacity is three. The two
            # neighbours of every received incidence must remain clear.
            bits = row[:7]
            self.constraints = []
            self.threshold(bits, 4, 7)
            self.finish([self.constraints[0], *[-both(a, b) for a, b in zip(bits, bits[1:]+bits[:1])]])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        if self.n == 'arc':
            six, u, v, w, bl, br, cl, cr = bits[:8]
            left, right = (1, 0), (0, 1)
            labels = [left, (bl, br), (cl, cr), right]
            # Read even malformed labels literally. The separate label guard excludes them.
            links = sum(on and ((a[0] and b[1]) or (a[1] and b[0]))
                        for on, a, b in zip((u, v, w), labels, labels[1:]))
            spare = u and w and labels[1:3] == [(0, 0)] * 2
            return [six or not w, u+v <= 1 and v+w <= 1, all(sum(p) <= 1 for p in labels),
                    u or bl, w or cr, v or bl == cl, v or br == cr, links+spare != 1]
        if self.n in ('phase', 'consistent'):
            keep, flip, stay, change, marked = bits[:5]
            requests = [p for p, flag in enumerate((keep, flip, stay, change)) if flag]
            allowed = (0,) if marked else (0, 1)
            possible = any(all(p % 2 == i for p in requests) for i in allowed)
            incompatible = (keep or stay or marked) and (flip or change)
            if self.n == 'phase':
                return [possible, incompatible]
            return [not possible, not incompatible]
        ring = bits[:7]
        return [sum(ring) >= 4, *[ring[i] + ring[i-1] <= 1 for i in (1, 2, 3, 4, 5, 6, 0)]]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Contact(terms, n) for n in ('arc', 'phase', 'consistent', 'seven')]

    def controls(proofs):
        # Dropping the spare-cycle option incorrectly forces a link.
        # The hexagon with u=w=1, v=0 and b,c unmarked refutes it.
        p = proofs[0]
        bad = args.output / 'forced-link'
        bad.mkdir()
        t = p.terms
        claim = t.neg(t.conjoin([p.sym(v) for v in p.constraints[:-1] + [p.no_link]]))
        (bad / 'challenge.umd').write_bytes(t.dump(claim))
        rejected(args.micromath, bad, args.output / 'arc/proof.ump')
        return p.sym(p.constraints[-1])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
