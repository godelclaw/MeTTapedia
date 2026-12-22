"""Micromath edge and incidence laws for a common minimum-change departure.

The centre and each target have their own compulsory matching.
An edge is rejected when a *different* compulsory edge meets either end.
The Lean induction applies the same incidence laws to arbitrary families.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Departure(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        a, b, r, s, x, y, c, t, z, w = range(2, 12)
        both, some, xor = self.both, self.any, self.xor

        def lower(p, q, reject):
            return some([p, both(q, -reject)])

        def test(p, q, fail, block, chosen):
            need = lower(p, q, fail)
            permitted = some([-chosen, -block, p])
            return both(some([-need, chosen]), permitted)

        if name == 'arrival':
            # x is a legal departure bit, y is arbitrary. The target
            # must be legal and the edit must equal the conflict bit.
            # Equivalently x is ready and y is uniquely determined.
            clash = some([both(a, s), both(b, r)])
            legal = both(some([-b, y]), -both(y, s))
            exact = both(legal, -xor(xor(x, y), clash))
            ready = test(a, b, r, s, x)
            fixed = -xor(y, lower(b, x, s))
            self.finish([some([-a, x]), -both(x, r), -both(b, s),
                         xor(exact, both(ready, fixed))])
        elif name == 'meeting':
            # Two incident edges are requested by different branches.
            # A common matching x,y for that pair forbids a collision
            # between the requests in the union of all lower bounds.
            self.finish([test(a, b, r, s, x), test(c, t, z, w, y), -both(x, y),
                         both(lower(a, b, r), lower(c, t, z))])
        elif name == 'veto':
            # At one edge x realizes both requests. Whatever other
            # branches are present, this contribution to the union
            # cannot violate the second branch's upper bound.
            self.finish([test(a, b, r, s, x), test(a, c, r, t, x),
                         -a, t, lower(a, b, r)])
        elif name == 'spare':
            # y extends a feasible union x. At a new edge every target
            # is free, and its own arrival gains exactly the same edge.
            self.finish([some([-x, y]), -both(y, r), test(a, b, r, s, x),
                         test(a, b, r, s, y), -x, y,
                         some([a, b, s, lower(b, x, s), -lower(b, y, s)])])
        elif name == 'copy':
            # Start with a ready x. A spare edge c uses only vertices
            # free in both systems. It preserves readiness, and is
            # copied to the arrival with no extra edit.
            extended = some([x, c])
            next_bit = lower(b, extended, s)
            prior = lower(b, x, s)
            self.finish([test(a, b, r, s, x), -both(c, some([a, b, r, s, x])),
                         some([-test(a, b, r, s, extended),
                               xor(next_bit, some([prior, c])),
                               xor(xor(extended, next_bit), xor(x, prior))])])
        elif name == 'gate':
            # x is the current greedy bit. A competing transition goes
            # from z to y. The target requires a and rejects by r.
            k = lower(a, x, r)
            step, distance = xor(x, k), xor(k, y)
            payment = some([xor(x, z), xor(z, y)])
            self.finish([some([-a, y]), -both(r, y),
                         some([both(step, distance), xor(some([step, distance]), xor(x, y)),
                               both(some([step, distance]), -payment)])])
        elif name == 'period':
            # x,y are the outputs of the lap so far on 0,1. Append
            # one field and check monotonicity and fixed points.
            first, last = lower(a, x, r), lower(a, y, r)
            self.finish([some([-x, y]), some([both(first, -last),
                         xor(first, both(first, last)), xor(last, some([first, last]))])])
        elif name == 'cut':
            # x,y are the bits for two incident edges at the first
            # node, z,w their bits at the second. Delete the overlap.
            u, v = xor(x, z), xor(y, w)
            i = xor(both(x, -y), both(z, -w))
            j = xor(both(y, -x), both(w, -z))
            self.finish([some([i, j]), some([-some([u, v]),
                                             both(both(i, j), -both(u, v))])])
        elif name == 'trim':
            # a,b require the two incident edges. Each separate cut
            # respects these requirements and the opposite exclusions.
            first, second = both(x, -y), both(y, -x)
            self.finish([some([-a, x]), some([-b, y]), -both(a, y), -both(b, x),
                         some([both(a, -first), both(b, -second), both(first, second)])])
        elif name == 'return':
            # A four-step loop cannot change this edge exactly once.
            # x,y,z,w are its actual four matching bits.
            self.finish([xor(x, y), -xor(y, z), -xor(z, w), -xor(w, x)])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        a, b, r, s, x, y, c, t, z, w = bits

        def fits(p, q, fail, block, chosen):
            if chosen:
                return not block or p
            return not p and (fail or not q)

        if self.n == 'arrival':
            legal = b <= y <= 1-s
            conflict = (a and s) or (b and r)
            exact = legal and (x != y) == conflict
            unique = fits(a, b, r, s, x) and y == (b or (x and not s))
            return [a <= x, x+r <= 1, b+s <= 1, exact != unique]
        if self.n == 'meeting':
            need = (a or (b and not r)) and (c or (t and not z))
            return [fits(a, b, r, s, x), fits(c, t, z, w, y), x+y <= 1, need]
        if self.n == 'veto':
            return [fits(a, b, r, s, x), fits(a, c, r, t, x), not a, t, a or (b and not r)]
        if self.n == 'gate':
            k = a or (x and not r)
            cost = abs(x-k) + abs(k-y)
            return [a <= y, r+y <= 1, cost != abs(x-y) or cost > abs(x-z) + abs(z-y)]
        if self.n == 'period':
            result = [a or (v and not r) for v in (x, y)]
            return [x <= y, result[0] > result[1] or any(result[v] != v for v in result)]
        if self.n == 'cut':
            before = abs(x-z) + abs(y-w)
            after = abs(max(0, x-y)-max(0, z-w)) + abs(max(0, y-x)-max(0, w-z))
            return [after > 0, before == 0 or (after == 2 and before < 2)]
        if self.n == 'trim':
            i, j = max(0, x-y), max(0, y-x)
            return [a <= x, b <= y, a+y <= 1, b+x <= 1, a > i or b > j or i+j > 1]
        if self.n == 'return':
            return [x != y, y == z, z == w, w == x]
        before = b or (x and not s)
        if self.n == 'spare':
            after = b or (y and not s)
            return [x <= y, y+r <= 1, fits(a, b, r, s, x), fits(a, b, r, s, y),
                    not x, y, any((a, b, s, before, not after))]
        new = max(x, c)
        after = b or (new and not s)
        return [fits(a, b, r, s, x), not c or not any((a, b, r, s, x)),
                not fits(a, b, r, s, new) or after != max(before, c)
                or abs(new-after) != abs(x-before)]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Departure(terms, n) for n in (
            'arrival', 'meeting', 'veto', 'spare', 'copy', 'gate', 'period', 'return',
            'cut', 'trim'
        )]

    def controls(proofs):
        # Without the common matching condition x+y <= 1, both branches
        # can ask to use a different edge at the very same vertex.
        p = proofs[1]
        bad = args.output / 'independent'
        bad.mkdir()
        t = p.terms
        claim = t.neg(t.conjoin([p.sym(v) for i, v in enumerate(p.constraints) if i != 2]))
        (bad / 'challenge.umd').write_bytes(t.dump(claim))
        rejected(args.micromath, bad, args.output / 'meeting/proof.ump')
        return p.sym(p.constraints[-1])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
