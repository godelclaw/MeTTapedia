"""Typecheck a Dedukti consumer, then link its proof to checked MiPROOF producers."""

import shutil
import subprocess
import sys
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, TRUE, NOT


def symbol(i):
    return ("MmEquality.first", "MmEquality.second")[i] if i < 2 else f"Challenge.s{i}"


def args(seq):
    return " ".join(map(symbol, seq))


def claim(eq):
    return "MmEquality.holds " + args(eq)


def interface(case, declarations, imports, definitions):
    """Emit the signatures of the proof inputs and the actual definitional equalities."""
    with (case / "Challenge.dk").open("w") as f:
        for i in declarations:
            print(f"s{i} : MmEquality.Op.", file=f)
        for h in definitions:
            body = args(h[1:]).replace("Challenge.", "")
            print(f"def s{h[0]} : MmEquality.Op := MmEquality.compose {body}.", file=f)
        for i, h in enumerate(imports):
            t = claim(h).replace("Challenge.", "")
            if h in definitions:
                print(
                    f"thm h{i} : {t} := MmEquality.definition {args(h[1:]).replace('Challenge.', '')}.",
                    file=f,
                )
            else:
                print(f"h{i} : {t}.", file=f)


def rules(f, imports):
    """Keep names in the proof text. Recover the nine explicit operands of substitution."""
    proofs = {f"Challenge.h{i}": h for i, h in enumerate(imports)}

    def step(name, goal, op, fields, refs=()):
        text = " ".join([f"MmEquality.{op}", args(fields), *refs])
        print(f"thm {name} : {claim(goal)} := {text}.", file=f)
        proofs[name] = goal

    def subst(name, goal, op, *refs):
        h, left, right, z = [proofs[v] for v in refs]
        step(name, goal, op, (*h, left[0], right[0], z[0], left[2], left[3]), refs)

    return step, subst


def true_meet(step, subst, constant, complement, identity):
    # False ignores the first input, as does its complement True.
    step("second", (1, 1, TRUE, 1), "proj2", (TRUE, 1))
    step("first", (TRUE, 0, TRUE, 1), "proj1", (TRUE, 1))
    subst(
        "no",
        (FALSE, FALSE, TRUE, 1),
        "sub2",
        constant,
        "second",
        "second",
        constant,
    )
    subst("yes", (TRUE, TRUE, TRUE, 1), "sub2", complement, "no", "no", complement)
    subst("both", (TRUE, AND, TRUE, TRUE), "sub1", identity, "first", "yes", "first")


def link(bridge, dk, folder, orders, root, *, derived=None):
    sys.path.insert(0, str(bridge / "recipes"))
    from lower_dedukti import decode_source
    from repack_micromath import write_proof

    case = folder / "dedukti"
    case.mkdir()
    shutil.copyfile(bridge / "MmEquality.dk", case / "MmEquality.dk")
    raw = (folder / "all.umd").read_bytes()
    frontier, count = unpack_from("<QQ", raw, 8)
    snapshot = list(iter_unpack("<4Q", raw[24 : 24 + 32 * count]))
    slots = {h: i for i, h in enumerate(snapshot)}
    # Dedukti checks a parametrized composition, with open input ports for
    # the child theorems. No assertion about their truth enters the dump.
    imports = [(FALSE, FALSE, 1, 1), (TRUE, NOT, FALSE, FALSE), (0, AND, 0, TRUE)]
    children = [o.goal for o in orders]
    labels = [slots[h] for h in imports]
    imports.extend((TRUE, k, 0, 1) for k in children)
    labels.extend(range(count + 3, count + 3 + len(orders)))
    definitions = []
    by_id = {h[0]: h for h in snapshot if h[0] > 18}

    leaves = set(children)
    declarations = [NOT, AND, FALSE, TRUE, *children]
    if derived is not None:
        leaves.update(derived.goals)
        extra = derived.premises(by_id)
        imports.extend(extra)
        labels.extend(slots[h] for h in extra)
        declarations = sorted({s for h in imports for s in h if s > 1})

    def split(k):
        if k in leaves:
            return
        h = by_id[k]
        if h[1] != AND:
            raise ValueError("unexpected conjunction")
        split(h[2])
        split(h[3])
        definitions.append(h)

    split(root)
    labels.extend(slots[h] for h in definitions)
    imports.extend(definitions)
    interface(case, declarations, imports, definitions)
    source = case / "Solution.dk"
    with source.open("w") as f:
        step, subst = rules(f, imports)
        true_meet(step, subst, "Challenge.h0", "Challenge.h1", "Challenge.h2")
        names = {k: f"Challenge.h{i + 3}" for i, k in enumerate(children)}
        if derived is not None:
            derived.prove(step, subst, names, imports)
        for i, h in enumerate(definitions):
            k, _, left, right = h
            names[k] = f"join{i}"
            subst(
                names[k],
                (TRUE, k, 0, 1),
                "sub2",
                f"Challenge.h{imports.index(h)}",
                names[left],
                names[right],
                "both",
            )
        print(f"thm delivered : {claim((TRUE, root, 0, 1))} := {names[root]}.", file=f)
    for name in ("MmEquality", "Challenge", "Solution"):
        subprocess.run([dk, "check", "-e", name + ".dk"], cwd=case, check=True)
    # The first join may use a transported theorem, even with just one producer.
    if not definitions:
        raise ValueError("missing first join")
    _, _, left, right = definitions[0]
    pair = f"{names[left]} {names[right]} both"
    broken = source.read_text().replace(pair, f"{names[left]} {names[left]} both", 1)
    if broken == source.read_text():
        raise ValueError("missing distinct branches in first join")
    (case / "Broken.dk").write_text(broken)
    check = subprocess.run([dk, "check", "Broken.dk"], cwd=case, capture_output=True)
    if not check.returncode:
        raise ValueError("Dedukti accepted a duplicated branch")
    # Use upstream's typed proof-body reader. Virtual input ports refer
    # to saved theorems in the current replay, never to new snapshot facts.
    body = decode_source(source, (frontier, len(imports), imports), [])
    labels.append(None)  # upstream reserves a dummy slot
    tail = []
    for op, fields in body:
        if op not in (3, 4, 5, 6, 7):
            raise ValueError("outside the linking fragment")
        if op >= 6:
            values = tuple(labels[i] for i in fields[:-1])
        else:
            values = fields[:-1]
        if fields[-1] != len(labels):
            raise ValueError("unexpected Dedukti allocator")
        dest = count + 3 + max(len(orders), len(leaves)) + len(tail)
        labels.append(dest)
        tail.append((op, (*values, dest)))
    suffix = write_proof(b"MiPROOF\1", tail)[8:]
    subprocess.run(
        [
            folder / "join",
            str(frontier),
            str(count),
            folder / "all.ump",
            *(["--reserve", str(len(leaves))] if derived is not None else []),
            *(folder / str(o.n) / "proof.ump" for o in orders),
        ],
        input=suffix,
        check=True,
    )
    return len(tail)
