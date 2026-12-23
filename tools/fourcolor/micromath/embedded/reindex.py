"""Instantiate a proved Boolean equation at a new tuple of signals.

The source reads two binary trees through projections. Build two
replacement trees from the target wires and prove every projection,
gate transport and application in the stock equality fragment.
"""

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE

PAIR = 4
FST = (0, LEFT, PAIR, PAIR)
SND = (1, RIGHT, PAIR, PAIR)
COMMUTE = (AND, AND, 1, 0)


class Reindex:
    def __init__(self, terms, instances):
        self.instances = []
        self.goals = set()
        for source, target, wires in instances:
            if target in self.goals:
                raise ValueError("duplicate target")
            self.goals.add(target)
            it = iter(wires)

            def pack(n):
                if n == 1:
                    return next(it)
                return terms.define(PAIR, pack((n + 1) // 2), pack(n // 2))

            n = len(terms.inputs)
            if n != len(wires):
                raise ValueError("wrong number of input wires")
            x, y = pack((n + 1) // 2), pack(n // 2)
            zero = terms.define(FALSE, y, y)
            one = terms.define(NOT, zero, zero)
            self.instances.append((source, target, x, y, zero, one))

    def premises(self, by_id):
        self.defs = by_id
        rows = [FST, SND, COMMUTE]
        seen = set()

        def walk(v):
            if v in seen or v <= 18:
                return
            seen.add(v)
            _, _, l, r = by_id[v]
            walk(l)
            walk(r)
            rows.append(by_id[v])

        for instance in self.instances:
            for v in instance:
                walk(v)
        return rows

    def prove(self, step, subst, names, imports):
        refs = {h: f"Challenge.h{i}" for i, h in enumerate(imports)}

        def definition(w):
            return refs[self.defs[w]]

        for source, target, x, y, zero, one in self.instances:
            prefix = f"copy{target}n"
            seq = 0

            def fresh():
                nonlocal seq
                seq += 1
                return prefix + str(seq)

            def proj(i, u, v):
                key = fresh()
                step(key, ((u, v)[i], i, u, v), f"proj{i+1}", (u, v))
                return key

            def identity(u):
                key = fresh()
                step(key, (u, u, 0, 1), "refl", (u,))
                return key

            def sub(mode, eq, *premises):
                key = fresh()
                subst(key, eq, f"sub{mode}", *premises)
                return key

            # True(x,y) = True. Derive the constancy from the unit
            # law and commutativity, including both argument changes.
            const, neg, unit = "Challenge.h0", "Challenge.h1", "Challenge.h2"
            p = proj(1, TRUE, y)
            z = sub(2, (zero, FALSE, TRUE, y), const, p, p, definition(zero))
            u = sub(2, (one, TRUE, TRUE, y), neg, z, z, definition(one))
            keep = proj(0, TRUE, y)
            tj = sub(1, (TRUE, AND, TRUE, one), unit, keep, u, keep)
            jt = sub(1, (TRUE, AND, one, TRUE), refs[COMMUTE],
                     proj(1, TRUE, one), proj(0, TRUE, one), tj)
            p = proj(1, one, 1)
            z = sub(2, (FALSE, FALSE, one, 1), const, p, p, const)
            u = sub(2, (TRUE, TRUE, one, 1), neg, z, z, neg)
            keep = proj(0, one, 1)
            eq = sub(2, (TRUE, 0, one, 1), unit, keep, u, jt)
            eq = sub(2, (TRUE, one, 0, 1), keep, identity(one), identity(1), eq)
            p = proj(1, x, y)
            z = sub(2, (zero, FALSE, x, y), const, p, p, definition(zero))
            u = sub(2, (one, TRUE, x, y), neg, z, z, definition(one))
            fixed = sub(1, (TRUE, TRUE, x, y), u, identity(x), identity(y), eq)

            # For each source signal m, record its value on (x,y) and
            # the proof that this is the corresponding target signal.
            a, b = proj(0, x, y), proj(1, x, y)
            done = {0: (x, a), 1: (y, b), TRUE: (TRUE, fixed)}

            def project(m):
                if m in done:
                    return done[m]
                _, op, l, r = self.defs[m]
                if op not in (LEFT, RIGHT) or l != r:
                    raise ValueError("malformed input projection")
                parent, access = project(l)
                _, pack, i, j = self.defs[parent]
                if pack != PAIR:
                    raise ValueError("incompatible input tree")
                child = i if op == LEFT else j
                pair = definition(parent)
                link = sub(1, (child, op, parent, parent), refs[FST if op == LEFT else SND],
                           pair, pair, proj(op - LEFT, i, j))
                get = sub(2, (child, m, x, y), definition(m), access, access, link)
                done[m] = child, get
                return child, get

            def carry(m, n):
                if m not in done:
                    _, op, l, r = self.defs[m]
                    if op in (LEFT, RIGHT):
                        project(m)
                    else:
                        _, other, i, j = self.defs[n]
                        if op not in (AND, NOT) or op != other:
                            raise ValueError("different gate")
                        out = sub(2, (n, m, x, y), definition(m), carry(l, i),
                                  carry(r, j), definition(n))
                        done[m] = n, out
                if done[m][0] != n:
                    raise ValueError("inconsistent substitution")
                return done[m][1]

            transport = carry(source, target)
            use = sub(1, (TRUE, source, x, y), names[source], a, b, fixed)
            names[target] = sub(2, (TRUE, target, 0, 1), transport,
                                identity(x), identity(y), use)
