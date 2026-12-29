"""Exact controls for component soundness, event overlap and randomization."""
from fractions import Fraction
from itertools import product
from math import log


def verify():
    runs = comparisons = 0
    for blocks in (1, 2, 3):
        # Disjoint four-cycles. A program checks that one specified shore
        # of every component is empty. It reads no variable twice.
        words = tuple(product(range(16), repeat=blocks))
        legal = {x for x in words if all(z & 3 == 0 or z & 12 == 0 for z in x)}
        programs = tuple(product((3, 12), repeat=blocks))
        covers = {}
        for a in programs:
            event = {x for x in words if all(z & mask == 0 for z, mask in zip(x, a))}
            assert event <= legal
            covers[a] = event
            runs += len(words)
        assert set.union(*covers.values()) == legal
        assert set.intersection(*covers.values()) == {(0,)*blocks}
        # An accept-all component would get the entire legal mass.
        assert set(words) - legal
        for base in (1, 2, 179):
            weights = {x: base**(4*blocks-sum(z.bit_count() for z in x)) for x in legal}
            total = sum(weights.values())
            q = Fraction((base+1)**2, 2*(base+1)**2-base**2)**blocks
            assert q < 1 and len(programs)*q >= 1
            random_mass = 0
            for event in covers.values():
                mass = Fraction(sum(weights[x] for x in event), total)
                assert mass == q
                random_mass += mass / len(programs)
            assert random_mass == q
            counts = {x: sum(x in e for e in covers.values()) for x in legal}
            assert min(counts.values()) == 1 and max(counts.values()) == len(programs)
            assert Fraction(min(counts.values()), len(programs)) <= q
            # Pick uniformly among successful components after seeing x.
            joint = {(a, x): Fraction(weights[x], total*counts[x])
                     for a, event in covers.items() for x in event}
            assert sum(joint.values()) == 1
            for a in programs:
                assert sum(joint[a, x] for x in covers[a]) == Fraction(1, len(programs))
            info = sum(float(p)*log(p*len(programs)*total/weights[x])
                       for (a, x), p in joint.items())
            assert -log(q) <= info <= log(len(programs))
            comparisons += len(joint)
    return runs, comparisons


if __name__ == "__main__":
    print(verify())
