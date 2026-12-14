"""Prove the contact laws and compare their actual Micromath statements to graph semantics."""

import argparse
import ast
from functools import cache
import hashlib
import re
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from link import instructions


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


@cache
def rotation():
    """Recover the ordered incidence lists and compute the contacts independently."""
    source = (HERE.parents[3]/"lean/fourcolor-classical/MettapediaFourColor/EighteenContact.lean")
    text = source.read_text()
    rows = ast.literal_eval(text.split("def star : V → List V :=", 1)[1].split("!", 1)[1]
                            .split("private theorem", 1)[0].strip())
    ring = ast.literal_eval(text.split("def ring : Fin 6 → V := !", 1)[1].splitlines()[0])
    ensure(len(rows) == 18 and len(ring) == len(set(ring)) == 6, "chart size")
    ensure(set(ring) == {i for i, row in enumerate(rows) if len(row) == 6}, "centres")
    ensure(all(ring[i-1] in rows[v] for i, v in enumerate(ring)), "cycle edges")
    sites = []
    for v, row in enumerate(rows):
        owners = set(row) & set(ring)
        ensure(owners and len(row) == len(set(row)), "contact")
        if v in ring:
            sites.append(("centre", ring.index(v)))
        elif len(owners) == 1:
            sites.append(("tip", ring.index(next(iter(owners)))))
        else:
            sites.append(("shared", 0))
    labels = text.split("def site : V → Site 6 :=", 1)[1].split("theorem", 1)[0]
    extracted = [(role, int(num or 0)) for role, num in re.findall(
        r"\.(centre|tip|shared)(?: (\d+))?", labels)]
    ensure(extracted == sites, "the submitted roles differ from the actual contacts")
    return rows, sites


def read_labels(source):
    """Read the three ordered position lists used by SixContactCycle.positions."""
    text = re.sub(r"\s+", "", source)
    for i, t in enumerate("CHA"):
        ensure(f"abbrev{t}(i:Fin6):Label:=({i},i)" in text, "unexpected label")
    ensure("![Site.centre,fun_=>Site.shared,Site.tip]u.1u.2" in text, "role order")
    ensure("![row,aroundShared,aroundTip]u.1u.2" in text, "position order")
    result = []
    for name in ("row", "aroundShared", "aroundTip"):
        match = re.search(r"def"+name+r"\(i:Fin6\):FinsetLabel:=\{([^}]+)\}", text)
        ensure(match, "position definition")
        offsets = []
        for term in match.group(1).split(","):
            token = re.fullmatch(r"([CHA])(?:i|\(i([+-]\d+)\))", term)
            ensure(token, "position offset")
            offsets.append(("CHA".index(token[1]), int(token[2] or 0)))
        result.extend([[6*k+(i+j) % 6 for k, j in offsets] for i in range(6)])
    return result


@cache
def diagram():
    """Build the adjacency lists from the three six-position rows in SixContactFrame."""
    rows = []
    sites = []
    for group in ("centre", "shared", "tip"):
        for i in range(6):
            def c(j):
                return j % 6

            def h(j):
                return 6+c(j)

            def p(j):
                return 12+c(j)

            if group == "centre":
                row = [c(i-1), h(i), c(i+1), h(i+1), p(i), h(i-1)]
            elif group == "shared":
                row = [c(i-1), c(i), c(i+1), p(i-1), p(i+1)]
            else:
                row = [c(i), h(i-1), h(i+1), p(i-2), p(i+2)]
            sites.append((group, i))
            rows.append(row)
    ensure(all(len(set(row)) == len(row) and i not in row and all(i in rows[v] for v in row)
               for i, row in enumerate(rows)), "symbolic diagram")
    path = HERE.parents[3]/"lean/fourcolor-classical/MettapediaFourColor/SixContactFrame.lean"
    source = path.read_text()
    ensure(read_labels(source) == rows, "Lean neighbourhoods differ from the diagram")
    altered = source.replace("A (i+2)}", "A (i+1)}", 1)
    ensure(read_labels(altered) != rows, "tip edge mutation missed")
    return rows, sites


def pentagon(bits):
    edges = {pair for pair, bit in zip(combinations(range(5), 2), bits, strict=True) if bit}

    def edge(a, b):
        return tuple(sorted((a, b))) in edges

    def split(y):
        return any(not edge(a, b) for a, b in combinations([v for v in range(5) if edge(y, v)], 2))

    # A missing chord from the centre to y requires the other diagonal.
    arms = range(2, 5)
    chords = all(edge(a, b) for y in (0, 1) for a, b in combinations(arms, 2)
                 if edge(y, a) and edge(y, b))
    paths = [(a, b) for a in arms for b in arms if a != b and edge(0, 1) and edge(0, a)
             and edge(1, b) and not edge(1, a) and not edge(0, b)]
    chords &= all(not edge(a, b) for a, b in paths)
    return chords and split(0) and split(1), any(not edge(a, b) for a, b in paths)


def belt_data(name):
    rows, sites = diagram() if name == "diagram" else rotation()
    return (" ".join(f"{role[0]}{i}" for role, i in sites)+"\n"+
            "".join(f"{x} {y}\n" for x, row in enumerate(rows) for y in row)).encode()


def edge_tests(bits, name):
    rows, sites = diagram() if name == "diagram" else rotation()
    colours = [bits[i:i+2] for i in range(0, 8, 2)]
    field = [colours[3 if t == "shared" else (i + (t == "tip")) % 3] for t, i in sites]
    pairs = [colours[i] != colours[j] for i in range(4) for j in range(i)]
    darts = [field[i] != field[j] for i, row in enumerate(rows) for j in row]
    return pairs, darts


def semantics(name, bits):
    if name == "gap":
        return pentagon(bits)
    if name in ("four", "five"):
        n = 4 if name == "four" else 5
        vertices = range(n)
        neighbours = [set() for _ in vertices]
        for (u, v), edge in zip(combinations(vertices, 2), bits, strict=True):
            if edge:
                neighbours[u].add(v)
                neighbours[v].add(u)

        def clique(group):
            return all(v in neighbours[u] for u, v in combinations(group, 2))

        chorded = all(clique(neighbours[u] & neighbours[v])
                      for u, v in combinations(vertices, 2) if v not in neighbours[u])
        split = all(not clique(row) for row in neighbours)
        if n == 4:
            return chorded, not split
        return chorded and split, len(neighbours[0]) <= 2
    if name == "rim":
        marked = {i for i in range(6) if bits[i]}
        adjacent = all((j-i) % 6 in (1, 5) for i, j in combinations(marked, 2))
        accepted = len(marked) <= 1 or any(marked == {i, (i+1) % 6} for i in range(6))
        return adjacent, accepted
    if name == "tip":
        x, y = 2*bits[0]+bits[1], 2*bits[2]+bits[3]
        # Check the conclusion even outside the legal domain of the operation.
        u = 2*bits[1]+(x == 0)
        v = 2*bits[3]+(y == 0)
        return x < 3 and y < 3, u < 3 and v < 3 and x != u and ((x == y) == (u == v))
    if name in ("belt", "diagram"):
        pairs, darts = edge_tests(bits, name)
        return all(pairs), all(darts)
    if name == "seam":
        p, q, x, y = bits
        return p == q, (p and (x != (not y))) == (q and x == y)
    valid = bits[0] and bits[1::2] == bits[2::2]
    return valid, valid


def verify_shell(terms, inputs, n):
    """Check all assignments as bit vectors. Count each present five by binary addition."""
    ensure(len(inputs) == 3*n, "spoke arity")
    rows = 1 << (3*n)
    mask = (1 << rows)-1

    def column(i):
        # Alternating blocks of zeros and ones of length 2**i.
        block = 1 << (1 << i)
        return mask // (block+1) * block

    values = {v: column(i) for i, v in enumerate(inputs)}
    for label, (op, x, y) in terms.items():
        a, b = values[x], values[y]
        if op == "and":
            values[label] = a & b
        elif op == "or":
            values[label] = a | b
        elif op == "not":
            values[label] = mask ^ a
        else:
            ensure(op == "implies", "unexpected counting gate")
            values[label] = (mask ^ a) | b

    count = [0] * (3*n).bit_length()
    outside = mask
    for i in range(0, 3*n, 3):
        six, first, second = (values[v] for v in inputs[i:i+3])
        outside &= first & (mask ^ (six & (mask ^ second)))
        for carry in (mask ^ six, first, six & second):
            for j, bit in enumerate(count):
                carry, count[j] = carry & bit, carry ^ bit
            ensure(not carry, "binary count overflow")

    def at_least(k):
        good = mask
        for j, bit in enumerate(count):
            good = good & bit if (k >> j) & 1 else good | bit
        return good

    op, cap, match = terms["challenge"]
    ensure(op == "and" and terms[cap][0] == "not", "missing upper bound")
    op, fwd, back = terms[match]
    impl, left, right = terms[fwd]
    ensure(op == "and" and impl == "implies" and terms[back] == ("implies", right, left),
           "tightness equivalence")
    ensure(values[cap] == mask ^ at_least(2*n+1), "upper threshold")
    ensure(values[left] == outside and values[right] == at_least(2*n), "wrong counting test")
    return rows


def verify_statement(base, dumped, name):
    """Read back subterms, since checking just the truth of a tautology misses mistranslation."""
    ensure(dumped.startswith(base), "foundation changed")
    terms = {}
    projections = {"X": 0}
    inputs = []
    for line in dumped[len(base):].splitlines():
        decl, symbol, eq, op, a, b = line.split()
        ensure((decl, eq) == ("def", "="), "unexpected premise")
        if op in ("p0", "p1"):
            ensure(a == b and a in projections, "bad projection tree")
            if op == "p0":
                ensure(projections[a] == len(inputs), "projection order")
                inputs.append(symbol)
            else:
                projections[symbol] = projections[a]+1
        else:
            ensure(op in ("not", "or", "and", "implies") and (op != "not" or a == b),
                   "unknown connective")
            terms[symbol] = op, a, b
    if name.startswith("shell"):
        return verify_shell(terms, inputs, int(name[5:]))
    op, a, b = terms["challenge"]
    if name in ("rim", "belt", "diagram") or name.startswith("strip"):
        ensure(op == "and", "equivalence expected")
        first, second = terms[a], terms[b]
        op, a, b = first
        ensure(second == ("implies", b, a), "reverse direction")
    ensure(op == "implies", "implication expected")
    counts = {"diagram": 8, "gap": 10, "belt": 8, "rim": 6, "four": 6, "five": 10, "seam": 4, "tip": 4}
    n = counts[name] if name in counts else 1+2*int(name[5:])
    ensure(len(inputs) == n, "input count")
    if name in ("belt", "diagram"):
        def leaves(node):
            op, x, y = terms[node]
            if op == "and":
                return leaves(x) + leaves(y)
            ensure(op == "not", "expected inequality")
            return [node]

        left, right = leaves(a), leaves(b)
        ensure((len(left), len(right)) == (6, 96), "missing test")
    if n <= 10:
        vectors = product((False, True), repeat=n)
    else:
        # The proof covers all phases. These readback controls flip each seam separately.
        vectors = []
        for start in (False, True):
            for phase in (False, True):
                row = [start]+[phase]*(n-1)
                vectors.append(row)
                for i in range(1, n):
                    vectors.append(row[:i]+[not phase]+row[i+1:])
    count = 0
    for bits in vectors:
        count += 1
        values = dict(zip(inputs, bits, strict=True))
        for symbol, (conn, s, t) in terms.items():
            x, y = values[s], values[t]
            values[symbol] = {"and": x and y, "or": x or y,
                              "not": not x, "implies": not x or y}[conn]
        ensure((values[a], values[b]) == semantics(name, bits), (name, bits))
        if name in ("belt", "diagram"):
            # The final truth value alone cannot detect an omitted repeated incidence.
            observed = ([values[t] for t in left], [values[t] for t in right])
            ensure(observed == edge_tests(bits, name), ("incidence mismatch", bits))
    return count


def run(um, out):
    out.mkdir(parents=True, exist_ok=False)

    def invoke(folder, cmd, data=None):
        result = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, check=True, cwd=folder)
        return result.stdout.decode()

    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE/"native.mk",
                    f"SRC={HERE}", f"OUT={out}", out/"statement", out/"derive",
                    "print-dump", "build-axioms", "check-solution",
                    "build/four-color/independent-check"], cwd=um, check=True)
    invoke(out, [um/"build-axioms", "--fragment", "bool", "base.umd"])
    base = invoke(out, [um/"print-dump", "--named", "base.umd"])
    metrics = {}
    for proof in ("four", "five", "rim", "tip", "belt", "belt-regroup",
                  "seam", "strip1", "strip2", "strip8", "strip32",
                  "shell1", "shell2", "shell7", "gap", "diagram", "diagram-regroup"):
        case = proof.split("-")[0]
        directory = out/proof
        directory.mkdir()
        invoke(directory, [out/"statement", out/"base.umd", case, "challenge.umd"],
               belt_data(case) if case in ("belt", "diagram") else None)
        statement = invoke(directory, [um/"print-dump", "--named", "challenge.umd"])
        tests = verify_statement(base, statement, case)
        options = ["--regroup"] if proof.endswith("-regroup") else []
        if case.startswith("shell"):
            options = ["--shell"]
        elif options:
            ensure((directory/"challenge.umd").read_bytes() == (out/case/"challenge.umd").read_bytes(),
                   "the two proofs must use identical inputs")
        start = time.perf_counter()
        output = invoke(directory, [out/"derive", "challenge.umd", "proof.ump", *options])
        created = time.perf_counter()
        counters = {k: int(v) for k, v in (token.split("=") for token in output.split())}
        data = (directory/"proof.ump").read_bytes()
        ensure(counters["exported"] == instructions(data), "instruction count")
        for result in (invoke(directory, [um/"check-solution", "challenge.umd", "proof.ump"]),
                       invoke(directory, [um/"build/four-color/independent-check"], data)):
            ensure(result.strip() == "challenge proven", result)
        checked = time.perf_counter()
        print(proof, output.strip(), f"generate {created-start:.4f}s, read and check {checked-created:.4f}s")
        metrics[proof] = dict(counters, bytes=len(data), readback_tests=tests,
                             both_checkers="challenge proven", sha256={
                                 file: hashlib.sha256((directory/file).read_bytes()).hexdigest()
                                 for file in ("challenge.umd", "proof.ump")})
    (out/"receipt.json").write_text(json.dumps(metrics, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("micromath", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    run(args.micromath.resolve(), args.output.resolve())
