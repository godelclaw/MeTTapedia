"""Exchange the two arguments of an already checked Boolean equation.

Each reflected gate is proved from the original definition, the reflected
definition and the two child transports. The use of True at swapped inputs
requires a proof too. A substitution step is checked again for each gate
in the final stream.
"""
from circuit import AND, FALSE, NOT, TRUE


class Reflection:
    def __init__(self, instances):
        self.pairs = {a.goal: b.goal for a, b in instances}
        self.goals = set(self.pairs.values())

    def premises(self, by_id):
        self.defs = by_id
        idx = {s[1:]: s for s in by_id.values()}
        self.yes = idx[TRUE, 1, 0]
        self.no = idx[FALSE, 1, 0]
        self.comm = (AND, AND, 1, 0)
        rows = [self.no, self.yes, self.comm]
        seen = set()

        def walk(v):
            if v in seen or v < 2:
                return
            seen.add(v)
            _, _, l, r = by_id[v]
            walk(l)
            walk(r)
            rows.append(by_id[v])

        for a, b in self.pairs.items():
            walk(a)
            walk(b)
        return rows

    def prove(self, step, subst, names, imports):
        def read(h):
            return f"Challenge.h{imports.index(h)}"

        # k and j are False and True applied to the reversed arguments.
        k, j = self.no[0], self.yes[0]
        rev_false, rev_true = read(self.no), read(self.yes)
        step("a", (1, 0, 1, 0), "proj1", (1, 0))
        step("b", (0, 1, 1, 0), "proj2", (1, 0))
        step("x", (0, 0, 0, 1), "proj1", (0, 1))
        step("y", (1, 1, 0, 1), "proj2", (0, 1))
        step("left", (TRUE, 0, TRUE, 0), "proj1", (TRUE, 0))
        step("right", (0, 1, TRUE, 0), "proj2", (TRUE, 0))
        step("u", (j, 0, j, 1), "proj1", (j, 1))
        step("v", (1, 1, j, 1), "proj2", (j, 1))
        step("same", (j, j, 0, 1), "refl", (j,))
        const, neg, unit = ("Challenge.h0", "Challenge.h1", "Challenge.h2")
        subst("fzero", (k, FALSE, 0, 0), "sub1", const, "b", "b", rev_false)
        subst("fleft", (k, FALSE, TRUE, 0), "sub2", const, "right", "right", "fzero")
        subst("jneg", (j, NOT, k, k), "sub1", neg, rev_false, rev_false, rev_true)
        subst("jleft", (j, TRUE, TRUE, 0), "sub2", neg, "fleft", "fleft", "jneg")
        subst("tj", (TRUE, AND, TRUE, j), "sub1", unit, "left", "jleft", "left")
        step("reverseLeft", (j, 1, TRUE, j), "proj2", (TRUE, j))
        step("reverseRight", (TRUE, 0, TRUE, j), "proj1", (TRUE, j))
        subst("jt", (TRUE, AND, j, TRUE), "sub1", read(self.comm), "reverseLeft", "reverseRight", "tj")
        subst("fright", (FALSE, FALSE, j, 1), "sub2", const, "v", "v", const)
        subst("tright", (TRUE, TRUE, j, 1), "sub2", neg, "fright", "fright", neg)
        subst("equal", (TRUE, 0, j, 1), "sub2", unit, "u", "tright", "jt")
        subst("proved", (TRUE, j, 0, 1), "sub2", "u", "same", "y", "equal")
        subst("constant", (TRUE, TRUE, 1, 0), "sub1", rev_true, "y", "x", "proved")

        done = {(0, 1): "a", (1, 0): "b"}

        def reflect(m, n):
            if (m, n) in done:
                return done[m, n]
            original, mirror = self.defs[m], self.defs[n]
            if original[1] != mirror[1]:
                raise ValueError("not a reflected circuit")
            l, r = (reflect(original[i], mirror[i]) for i in (2, 3))
            key = f"flip{m}"
            subst(key, (n, m, 1, 0), "sub2", read(original), l, r, read(mirror))
            done[m, n] = key
            return key

        for m, n in self.pairs.items():
            edge = reflect(m, n)
            source, name = f"source{m}", f"target{n}"
            subst(source, (TRUE, m, 1, 0), "sub1", names[m], "a", "b", "constant")
            subst(name, (TRUE, n, 0, 1), "sub2", edge, "y", "x", source)
            names[n] = name
