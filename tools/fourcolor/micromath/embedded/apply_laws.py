"""Publish Boolean schemas once and compare their applications with direct proofs.

The same challenge bytes go to both paths. Every derived conclusion uses
an explicit substitution and binary applications checked in the stream.
"""

import shutil

from compose import link
from deduce import Deduce
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from port_laws import measure
from readback import require
from replay import rejected, verify


def assemble(terms, rules, make_cases):
    copies, joins = {}, {}
    inputs = list(terms.inputs.values())

    def record(k, target, wires, take=None):
        instance = (rules[k].goal, target, wires + inputs[len(wires):])
        require(copies.setdefault(target, instance) == instance, "two substitutions")
        if take:
            require(joins.setdefault(take[0], take) == take, "two derivations")

    cases = make_cases(record)
    engine = Deduce(terms, copies.values(), joins.values())
    # Allocate both conclusion trees before proving either. The input
    # snapshots of the reference and library now coincide.
    for group in (cases, rules):
        terms.conjoin([c.goal for c in group])
    return cases, rules, engine


def wrong_antecedent(um, shared, steps, count):
    """Replace the second hypothesis of the last application by the first."""
    from repack_micromath import read_proof, write_proof

    header, code = read_proof((shared / "all.ump").read_bytes())
    # One final conjunction per join of the finished theorems.
    i = len(code) - (count - 1) - 10
    op, fields = code[i]
    require(i >= len(code)-steps and op == 7 and fields[1] != fields[2], "application")
    code[i] = op, (fields[0], fields[1], fields[1], *fields[3:])
    path = shared / "misapplied.ump"
    path.write_bytes(write_proof(header, code))
    require(read_proof(path.read_bytes()) == (header, code), "control encoding")
    rejected(um, shared, path)


def compare(um, bridge, dk, folder, capacity, problems, inspect):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    engine = None
    rules = []

    def reference(terms):
        return problems(terms)[0]

    def generic(terms):
        nonlocal cases, engine, rules
        cases, rules, engine = problems(terms)
        return rules

    for out, producer in [(direct, reference), (folder / "library", generic)]:
        prove_laws(um, bridge, dk, out, capacity, producer, inspect, lambda row: row[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    terms = cases[0].terms
    for rule in rules:
        (shared / rule.n).mkdir()
        shutil.copy2(folder / "library" / rule.n / "proof.ump", shared / rule.n / "proof.ump")
    root = terms.conjoin([case.goal for case in cases])
    print(len(engine.instances), "specializations,", len(engine.applications), "applications")
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, rules, root, derived=engine)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    wrong_antecedent(um, shared, steps, len(cases))
    for output in (direct, shared):
        measure(um, output)
