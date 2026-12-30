"""Generate cf027 and cf035 terms using only the stock geometric source.

The bit paths and balanced concatenations follow Olšák's bit-path.cpp and
extension-code.cpp. Every claimed decoded set and cyclic shift is checked
separately by the finitary proofs. No disk colouring is read here.
"""

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "embedded"))
from hinge_disks import CHARTS, align, consecutive, read, require


class Terms:
    def __init__(self):
        self.ops = {}
        self.fields = {}

    def new(self, op, x, y):
        return self.ops.setdefault((op, x, y), len(self.ops) + 2)

    def pair(self, a, b):
        return self.new("pair", a, b)

    def word(self, values):
        tail = 0
        for x in reversed(values):
            tail = self.new("cons", x, tail)
        return tail

    def tree(self, values):
        if len(values) < 2:
            return self.word(values)
        m = len(values) // 2
        return self.new("cat", self.tree(values[:m]), self.tree(values[m:]))

    def labels(self, indices):
        def paths(n, prefix):
            if n == 1:
                return [self.word(prefix)]
            m = (n + 1) // 2
            return paths(m, prefix + [0]) + paths(n - m, prefix + [1])

        bits = iter(paths(2 * len(indices), []))
        return {v: self.pair(next(bits), next(bits)) for v in indices}

    def union(self, a, b):
        return self.new("join", a, b)

    def pack(self, values):
        acc = 0
        for n in reversed(values):
            acc = self.union(acc, self.new("single", n, n))
        return acc

    def disk(self, side, g, cut, *, marks=((0, 1),)):
        ring = g["ring"]
        inside = sorted(set(range(g["vertices"])) - set(ring))
        positions = self.labels(inside) | self.labels(ring)
        name = {v: self.pair(int(v in ring), t) for v, t in positions.items()}
        self.fields.update({side + str(k): v for k, v in name.items()})
        raw = [name[v] for v in ring]
        edges = [(u, v) for u, v in g["edges"] if u in inside and v in inside]

        def edge(u, v):
            return self.new("edge", name[u], name[v])

        def adjacent(v):
            return [
                a if b == v else b
                for a, b in g["edges"]
                if (b == v and a in inside) or (a == v and b in inside)
            ]

        groups = [
            self.pair(positions[v], self.tree([positions[w] for w in adjacent(v)]))
            for v in ring
        ]
        internal = self.tree([self.pair(positions[u], positions[v]) for u, v in edges])
        code = self.pair(
            internal,
            self.pair(self.word(groups), self.word([positions[v] for v in inside])),
        )
        require(tuple(g["contract"]) == marks, "ordered marked edges")
        mark = self.word([self.pair(name[a], name[b]) for a, b in marks])
        require(self.fields.setdefault("Marks", mark) == mark, "common marked names")
        self.fields["Marked"] = self.pack([edge(a, b) for a, b in marks])
        spokes = 0
        for v in reversed(ring):
            spokes = self.union(spokes, self.pack([edge(v, w) for w in adjacent(v)]))
        cut = [name[v] for v in cut]
        start, end = (raw, cut) if side == "h" else (cut, raw)
        i = start.index(end[0])
        require(start[i:] + start[:i] == end, "oriented cut")
        fields = {
            "Code": code,
            "Nodes": self.union(self.pack([name[v] for v in inside]), self.pack(raw)),
            "Inner": self.pack([edge(u, v) for u, v in edges]),
            "Cross": spokes,
            "Rim": self.pack([edge(u, v) for u, v in reversed(consecutive(ring))]),
            "Cut": self.word(cut),
            "Head": self.word(start[:i]),
            "Tail": self.word(start[i:]),
            "Rest": self.word(cut[2 if side == "h" else 3 :]),
        }
        for k, v in fields.items():
            self.fields[side + k] = v

    def write(self, path, prover):
        make = "term(" if prover else "definition_term(s,"
        with path.open("w") as f:
            print(
                "typedef struct {Symbol " + ",".join(self.fields) + ";} StockPair;",
                file=f,
            )
            print("static StockPair stock_pair(DefinitionState*s){", file=f)
            print(
                "  Symbol cat=require_list_concat(s),cons=require_list_cons(s);", file=f
            )
            for var, symbol in [
                ("zero", "bool.False"),
                ("one", "bool.True"),
                ("pair", "bool.Pair"),
                ("single", "set.Singleton"),
                ("join", "set.Union2"),
                ("edge", "set.Upair"),
            ]:
                value = (
                    symbol.replace("bool.", "boolean.").replace("set.", "sets.")
                    if prover
                    else f'definition_symbol(s,"{symbol}")'
                )
                print(f"  Symbol {var}={value};", file=f)
            print(f"  Symbol cells[{len(self.ops) + 2}]={{zero,one}};", file=f)
            for (op, a, b), i in self.ops.items():
                print(f"  cells[{i}]={make}{op},cells[{a}],cells[{b}]);", file=f)
            print(
                "  StockPair data={"
                + ",".join(f"cells[{v}]" for v in self.fields.values())
                + "};\n  return data;\n}",
                file=f,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("producer", type=Path)
    args = parser.parse_args()
    require(args.producer.resolve() != args.stock.resolve(), "use a separate producer")
    g = read(args.stock.resolve())
    terms = Terms()
    for side, disk, cut in zip("hk", [27, 35], align(g, CHARTS[0]), strict=True):
        terms.disk(side, g[disk], cut)
    for folder in ["prover", "definitions"]:
        terms.write(
            args.producer / folder / "four-color/triangle-values.inc",
            folder == "prover",
        )


if __name__ == "__main__":
    main()
