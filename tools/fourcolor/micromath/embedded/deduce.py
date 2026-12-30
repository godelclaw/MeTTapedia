"""Use checked implications when composing Boolean proof modules.

If A, B and not(Z and (A and B)) have all been proved, derive not Z.
Emit ordinary equality instructions. Every join uses those three
proofs and definitions from the original statement.
"""

from circuit import AND, FALSE, NOT, TRUE
from readback import require
from reindex import Reindex


class Deduce(Reindex):
    """First instantiate a library, then detach conclusions in dependency order."""

    def __init__(self, terms, copies, applications):
        super().__init__(terms, copies)
        self.applications = list(applications)
        for target, _, _, _ in self.applications:
            require(target not in self.goals, "repeated conclusion")
            self.goals.add(target)

    def premises(self, by_id):
        rows = super().premises(by_id)
        for target, law, a, b in self.applications:
            _, op, z, same = by_id[target]
            require(op == NOT and z == same, "expected negative conclusion")
            _, op, bad, other = by_id[law]
            require(op == NOT and bad == other, "expected implication")
            _, op, test, pair = by_id[bad]
            require(op == AND and z == test, "wrong conclusion")
            require(by_id[pair] == (pair, AND, a, b), "wrong premises")
            if by_id[target] not in rows:
                rows.append(by_id[target])
        return rows

    def prove(self, step, subst, names, imports):
        super().prove(step, subst, names, imports)
        refs = {h: f"Challenge.h{i}" for i, h in enumerate(imports)}
        const, neg, unit = "Challenge.h0", "Challenge.h1", "Challenge.h2"

        def definition(w):
            return refs[self.defs[w]]

        for target, law, a, b in self.applications:
            z = self.defs[target][2]
            bad = self.defs[law][2]
            pair = self.defs[bad][3]
            pre = f"take{target}n"

            def sub(i, mode, eq, *premises):
                key = pre + str(i)
                subst(key, eq, f"sub{mode}", *premises)
                return key

            # First conjoin our two already proved antecedents.
            yes = sub(0, 2, (TRUE, pair, 0, 1), definition(pair), names[a], names[b], "both")

            # Make the stock unit Z = Z and True at the circuit Z.
            step(pre+"p", (1, 1, z, 1), "proj2", (z, 1))
            step(pre+"q", (z, 0, z, 1), "proj1", (z, 1))
            zero = sub(1, 2, (FALSE, FALSE, z, 1), const, pre+"p", pre+"p", const)
            one = sub(2, 2, (TRUE, TRUE, z, 1), neg, zero, zero, neg)
            fixed = sub(3, 1, (z, AND, z, TRUE), unit, pre+"q", one, pre+"q")

            # Replace the proved pair inside the negated conjunction.
            step(pre+"r", (z, z, 0, 1), "refl", (z,))
            keep = sub(4, 2, (z, bad, 0, 1), definition(bad), pre+"r", yes, fixed)
            conclude = sub(5, 1, (TRUE, NOT, z, z), definition(law), keep, keep, names[law])
            names[target] = sub(6, 2, (TRUE, target, 0, 1), definition(target),
                                pre+"r", pre+"r", conclude)
