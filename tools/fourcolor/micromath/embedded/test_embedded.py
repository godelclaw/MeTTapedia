"""Independent rotation, induction, and input-translation controls."""

import ast
from itertools import product
import json
from pathlib import Path
from struct import iter_unpack, unpack_from
import sys
import unittest

from circuit import Terms, Order, RULES
from readback import check
from replay import POLICIES, SIZES
from sphere import encode, run, colour

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[3] / "lean/fourcolor-classical/MettapediaFourColor"


def star(module):
    text = (LEAN / (module + ".lean")).read_text()
    table = (
        text.split("def star : V → List V :=", 1)[1].split("!", 1)[1].split("private theorem", 1)[0]
    )
    return ast.literal_eval(table.strip())


def evaluate(raw, keys):
    """Evaluate every serialized equation on many Boolean assignments at once."""
    u = (1 << len(keys)) - 1
    slots = {8: u, 7: 0}
    _, size = unpack_from("<QQ", raw, 8)
    end = 24 + 32 * size
    names = [(i, j) for i in range(18) for j in range(i + 1, 18)]
    names += [(i, j, k) for i, j in names for k in range(j + 1, 18)]
    tree = {0: names[:485], 1: names[485:]}
    for z, op, x, y in iter_unpack("<4Q", raw[24 + 32 * 22 : end]):
        if op in (5, 6):
            part = tree[x]
            m = (len(part) + 1) // 2
            tree[z] = part[:m] if op == 5 else part[m:]
            if len(tree[z]) == 1:
                slots[z] = sum(1 << j for j, s in enumerate(keys) if tree[z][0] in s)
        elif op == 2:
            slots[z] = slots[x] ^ u
        elif op == 3:
            slots[z] = slots[x] & slots[y]
        else:
            raise ValueError(op)
    return slots


class TestEmbedded(unittest.TestCase):
    out = None

    def files(self):
        if self.out is None:
            self.skipTest("Pass a replay directory to test the serialized statements")
        return self.out

    def test_control(self):
        rows = json.loads((HERE / "turn19.json").read_text())
        self.assertIsNone(colour(rows, 0, 1))
        self.assertEqual(colour(rows, 0, 2), (1, list(map(int, "0312120120330102321"))))
        rows[1].reverse()
        with self.assertRaisesRegex(ValueError, "orientation"):
            encode(rows, 0, 1)

    def test_readback(self):
        raw = (self.files() / "all.umd").read_bytes()
        base = (self.files() / "base.umd").read_bytes()
        check(base, raw, SIZES, POLICIES)
        corrupt = bytearray(raw)
        corrupt[24 + 32 * 22 + 8] ^= 3  # left becomes right
        with self.assertRaises((KeyError, ValueError)):
            check(base, corrupt, SIZES, POLICIES)
        forged = bytearray(raw)
        forged[24 + 32 * 22 + 16] = 9
        with self.assertRaises((KeyError, ValueError)):
            check(base, forged, SIZES, POLICIES)

    def test_all_rootings(self):
        base = (self.files() / "base.umd").read_bytes()
        raw = (self.files() / "all.umd").read_bytes()
        t = Terms(base)
        orders = {n: Order(t, n) for n in SIZES}
        self.assertEqual(t.dump(t.conjoin([o.goal for o in orders.values()])), raw)
        for name in ("SixteenContact", "EighteenContact"):
            original = star(name)
            n = len(original)
            o = orders[n]
            keys, edges = [], []
            for root, reverse in product(range(n), (False, True)):
                if len(original[root]) != 5:
                    continue
                rows = [r[::-1] if reverse else r for r in original]
                for first in rows[root]:
                    _, es, fs = encode(rows, root, first)
                    self.assertIsNotNone(colour(rows, root, first))
                    keys.append(es | fs)
                    edges.append(es)
            self.assertEqual(len(keys), 120)
            # Include malformed encodings with one missing face or wrong edge.
            broken = [k - {(0, 1, 2)} for k in keys] + [k - {(0, 1)} for k in keys]
            values = evaluate(raw, keys + broken)

            def mask(x):
                return values[o.symbols[abs(x)]] ^ ((1 << 360) - 1 if x < 0 else 0)

            legal = (1 << (3 * len(keys))) - 1
            for x in o.constraints[: o.before]:
                legal &= mask(x)
            self.assertEqual(legal, (1 << 120) - 1)
            for i, es in enumerate(edges):
                for rule, row, fail in zip(RULES, o.fields, o.constraints[o.before :], strict=True):
                    c = run(n, es, *rule)
                    self.assertEqual(mask(fail) >> i & 1, len(c) != n)
                    for j, v in enumerate(c):
                        at = [k for k, x in enumerate(row[j]) if mask(x) >> i & 1]
                        self.assertEqual(at, [v])
                    if len(c) < n:
                        self.assertFalse(any(mask(x) >> i & 1 for x in row[len(c)]))


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        TestEmbedded.out = Path(sys.argv.pop(1))
    unittest.main()
