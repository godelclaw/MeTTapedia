"""Rebuild and check the local proofs and their countermodels."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import contact
import link


CASES = ("clash", "drift", "fork", "frame", "build", "pairing", "short", "long")
SEVEN = ("0102012", "3231231", "0120102")


def seven_columns(folder):
    """Same two-band drift challenge, now at width seven."""
    width = 7

    def var(r, i, c):
        return 1 + (width * r + i % width) * 4 + c

    clauses = [[var(r, i, c) for c in range(4)] for r in range(3) for i in range(width)]

    def edge(r, i, s, j):
        for c in range(4):
            clauses.append([-var(r, i, c), -var(s, j, c)])

    for r in (0, 1):
        for i in range(width):
            edge(r, i, r, i + 1)
            edge(r + 1, i, r + 1, i + 1)
            edge(r + 1, i, r, i)
            edge(r + 1, i, r, i + 1)
    for r in (0, 2):
        for i in range(width):
            clauses.append([-var(r, i, 3)])
    edge(2, 0, 0, 1)
    total = width * 3 * 4
    chosen = {var(r, i, int(c)) for r, row in enumerate(SEVEN) for i, c in enumerate(row)}
    signed = [v if v in chosen else -v for v in range(1, total + 1)]
    if not all(set(row).intersection(signed) for row in clauses):
        raise ValueError("the displayed words violate the seven-column challenge")
    (folder / "input.cnf").write_text(
        f"p cnf {total} {len(clauses)}\n" +
        "".join(" ".join(map(str, row)) + " 0\n" for row in clauses))
    (folder / "words.model").write_text(
        "s SATISFIABLE\nv " + " ".join(map(str, signed)) + " 0\n")


def six_bands(folder):
    """Project each colour to its side of {0,1}|{2,3}.

    A proper triangle must use both sides. Retain only this necessary
    condition, with the two exterior words of the sharpness example.
    """
    def var(r, i):
        return 1 + 5*r + i % 5

    clauses = []
    for r, word in ((0, "01012"), (6, "20323")):
        for i, c in enumerate(word):
            clauses.append([var(r, i) if int(c) < 2 else -var(r, i)])
    for r in range(6):
        for i in range(5):
            for triangle in ([var(r, i), var(r, i + 1), var(r + 1, i)],
                             [var(r + 1, i), var(r + 1, i + 1), var(r, i + 1)]):
                clauses.extend((triangle, [-x for x in triangle]))
    (folder / "input.cnf").write_text(
        f"p cnf 35 {len(clauses)}\n" +
        "".join(" ".join(map(str, row)) + " 0\n" for row in clauses))


def replay(um, cadical, inputs, out):
    def run(cwd, args, expected=0, stdin=None):
        p = subprocess.run(args, cwd=cwd, input=stdin, capture_output=True)
        if p.returncode != expected:
            raise RuntimeError(f"{args} returned {p.returncode}\n{p.stdout!r}\n{p.stderr!r}")
        return p.stdout

    out.mkdir(parents=True, exist_ok=False)
    base = out / "base.umd"
    run(out, [um / "build-axioms", "--fragment", "bool", base])
    stock = um / "check-solution"
    independent = um / "build/four-color/independent-check"
    results = {}
    for case in (*CASES, "six_bands", "seven", "link_labels", "link_marks",
                 "link_labels_rooted", "link_marks_rooted", "link_labels_open", "link_marks_open",
                 "contact_forbidden", *contact.MODELS):
        folder = out / case
        folder.mkdir()
        negative = case == "seven" or case.endswith("_open") or case in contact.MODELS
        if case.startswith("contact_"):
            contact.challenge(folder, case)
        elif case.startswith("link_"):
            link.challenge(folder, case)
        elif negative:
            seven_columns(folder)
        elif case == "six_bands":
            six_bands(folder)
        else:
            src = (inputs / f"{case}.cnf").read_bytes()
            if src != (Path(__file__).parent / "cnf" / f"{case}.cnf").read_bytes():
                raise ValueError(f"{case} differs from the reference export")
            (folder / "input.cnf").write_bytes(src)
        run(folder, [um / "sat/build-challenge", base, "input.cnf", "challenge.umd"])
        if negative:
            run(folder, [um / "sat/disprove-model", "challenge.umd", "words.model", "proof.ump"])
        else:
            run(folder, [cadical, "-q", "--lrat", "--no-binary", "input.cnf", "proof.lrat"], 20)
            run(folder, [um / "sat/prove-lrat", "challenge.umd", "proof.lrat", "proof.ump"])
        proof = (folder / "proof.ump").read_bytes()
        expected = b"challenge disproven" if negative else b"challenge proven"
        for verdict in (run(folder, [stock, "challenge.umd", "proof.ump"]),
                        run(folder, [independent], stdin=proof)):
            if verdict.strip() != expected:
                raise ValueError(f"{case} unexpected verdict {verdict!r}")
        results[case] = {
            "both_checkers": expected.decode(),
            "sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in sorted(folder.iterdir())},
        }
        results[case]["steps_excluding_end"] = link.instructions(proof)
        print(case, expected.decode(), results[case]["steps_excluding_end"])
    (out / "receipt.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("micromath", type=Path)
    parser.add_argument("output", type=Path, help="a new directory")
    parser.add_argument("--inputs", type=Path, default=Path(__file__).parent / "cnf")
    parser.add_argument("--cadical", type=Path)
    args = parser.parse_args()
    root = args.micromath.resolve()
    solver = args.cadical.resolve() if args.cadical else root / "sat/cadical/build/cadical"
    replay(root, solver, args.inputs, args.output.resolve())
