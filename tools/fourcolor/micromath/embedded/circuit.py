"""Finite embedded induction. The statement has only edge and face inputs.

An arbitrary five starts the numbering. Its five neighbours are in cyclic
order. Scan known pairs lexicographically, naming any new face corners next.
The two inputs to the Micromath equations are trees of independent bits.
"""

from hashlib import sha256
from itertools import combinations
from struct import pack, unpack_from


# First six colours and five repeating choices. L is least available, H greatest.
RULES = (
    ("012123", "LLHLL"),
    ("012323", "LHHLH"),
    ("012123", "HLLLL"),
    ("012312", "LLHLH"),
    ("012323", "LLLHL"),
    ("012132", "HHHHL"),
    ("012312", "LLLHL"),
    ("012123", "HLHLH"),
    ("012132", "HLLLH"),
    ("012132", "LHHLH"),
)

# Pinned Boolean profile. The raw foundation is copied byte for byte.
NOT, AND, LEFT, RIGHT, TRUE, FALSE = 2, 3, 5, 6, 8, 7


class Terms:
    """Append fresh definitions only. The underlying .umd contains no CNF grants."""

    def __init__(self, base, capacity=18):
        if (
            sha256(base).hexdigest()
            != "93fc3f29e861f4dcfce25ba5a492316224320bdb0f38ae47f36c318aedf22dce"
        ):
            raise ValueError("unexpected stock Boolean foundation")
        self.last, self.count = unpack_from("<QQ", base, 8)
        end = 24 + 32 * self.count
        assert (self.last, self.count) == (18, 22)
        assert unpack_from("<QQQ", base, end) == (TRUE, FALSE, 0)
        self.base, self.meta = base[24:end], base[end + 24 :]
        self.defs, self.intern = [], {}
        self.inputs = {}
        names = list(combinations(range(capacity), 2)) + list(combinations(range(capacity), 3))

        def tree(root, labels):
            if len(labels) == 1:
                self.inputs[labels[0]] = root
            else:
                mid = (len(labels) + 1) // 2
                tree(self.define(LEFT, root, root), labels[:mid])
                tree(self.define(RIGHT, root, root), labels[mid:])

        mid = (len(names) + 1) // 2
        tree(0, names[:mid])
        tree(1, names[mid:])

    def define(self, f, x, y):
        key = f, x, y
        if key not in self.intern:
            self.last += 1
            self.defs.append(pack("<4Q", self.last, f, x, y))
            self.intern[key] = self.last
        return self.intern[key]

    def neg(self, a):
        return self.define(NOT, a, a)

    def conjoin(self, row):
        if len(row) == 1:
            return row[0]
        m = (len(row) + 1) // 2
        return self.define(AND, self.conjoin(row[:m]), self.conjoin(row[m:]))

    def dump(self, root):
        return (
            b"MiMATH\0\4"
            + pack("<2Q", self.last, self.count + len(self.defs))
            + self.base
            + b"".join(self.defs)
            + pack("<3Q", TRUE, FALSE, root)
            + self.meta
        )


class Order:
    """A signed wire means a formula or its complement. 1 is the constant true."""

    def __init__(self, terms, n, rules=RULES):
        self.terms, self.n = terms, n
        self.symbols = [None, TRUE]
        self.wire = {}
        for r in (2, 3):
            for key in combinations(range(n), r):
                self.wire[key] = len(self.symbols)
                self.symbols.append(terms.inputs[key])
        self.gates, self.constraints = {}, []
        self.geometry()
        self.before = len(self.constraints)
        self.fields = []
        for seed, schedule in rules:
            rows, failure = self.sweep(seed, schedule)
            self.fields.append(rows)
            self.constraints.append(failure)
        self.bad = terms.conjoin([self.sym(x) for x in self.constraints])
        self.goal = terms.neg(self.bad)

    def sym(self, x):
        return self.symbols[x] if x > 0 else self.terms.neg(self.symbols[-x])

    def both(self, a, b):
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        if a == -1 or b == -1 or a == -b:
            return -1
        if (a, b) not in self.gates:
            self.gates[a, b] = len(self.symbols)
            self.symbols.append(self.terms.define(AND, self.sym(a), self.sym(b)))
        return self.gates[a, b]

    def any(self, row):
        result = -1
        for bit in row:
            result = -self.both(-result, -bit)
        return result

    def threshold(self, row, lo, hi):
        # q[k] holds exactly when the processed prefix contains at least k ones.
        q = [1] + [-1] * (hi + 1)
        for t in row:
            for k in range(hi + 1, 0, -1):
                q[k] = self.any([q[k], self.both(t, q[k - 1])])
        self.constraints.extend((q[lo], -q[hi + 1]))
        return q[hi]

    def geometry(self):
        v = range(self.n)

        def bit(*key):
            return self.wire[tuple(sorted(key))]

        for i in range(1, 6):
            self.constraints.append(bit(0, i, 1 + i % 5))
        six = [self.threshold([bit(i, j) for j in v if i != j], 5, 6) for i in v]
        self.constraints.append(-six[0])
        self.threshold(six, self.n - 12, self.n - 12)
        seen = [-1] * self.n
        for i, j in combinations(v, 2):
            edge = bit(i, j)
            faces = [bit(i, j, k) for k in v if k != i and k != j]
            # Exactly two incident faces on an edge, zero on a non-edge.
            self.threshold(faces + [-edge, -edge], 2, 2)
            if i == 0:
                continue
            for k in range(max(j + 1, 6), self.n):
                face = bit(i, j, k)
                if k > 6:
                    self.constraints.append(self.any([-face, seen[k - 1]]))
                seen[k] = self.any([seen[k], face])
        self.constraints.extend(seen[6:])

    def sweep(self, seed, schedule):
        # A row is a four-bit colour mask. Every vertex sees the SAME prefix.
        rows = []
        errors = []
        for j in range(self.n):
            occupied = [
                self.any(self.both(self.wire[i, j], rows[i][k]) for i in range(j)) for k in range(4)
            ]
            if j < 6:
                row = [1 if k == int(seed[j]) else -1 for k in range(4)]
            else:
                row = [-1] * 4
                skip = 1
                for k in range(4) if schedule[(j - 6) % 5] == "L" else reversed(range(4)):
                    row[k] = self.both(skip, -occupied[k])
                    skip = self.both(skip, occupied[k])
            errors.append(-self.any(row))
            # Test all earlier edges even if the constructor changes.
            errors.extend(self.both(row[k], occupied[k]) for k in range(4))
            rows.append(row)
        return rows, self.any(errors)

    def export(self, folder):
        # A gate never enters the statement as an independent variable.
        clauses = [(1,)]
        for (x, y), z in self.gates.items():
            clauses.extend([(-z, x), (-z, y), (z, -x, -y)])
        clauses.extend((t,) for t in self.constraints)
        (folder / "input.cnf").write_text(
            f"p cnf {len(self.symbols) - 1} {len(clauses)}\n"
            + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
        )
        with (folder / "circuit").open("w") as f:
            print(len(self.symbols) - 1, len(self.gates), len(self.constraints), self.bad, file=f)
            print(*self.symbols[1:], file=f)
            for (x, y), z in self.gates.items():
                print(z, x, y, file=f)
            print(*self.constraints, file=f)
