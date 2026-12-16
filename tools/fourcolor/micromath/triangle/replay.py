"""Rebuild one-boundary-edge transport and replay with two stock checkers."""

import argparse
import hashlib
import json
import re
import struct
import subprocess as sp
import tempfile
from pathlib import Path

REV = "a0be60c64bb4f63d30dc090b81d2820c3cb2d764"
HERE = Path(__file__).resolve().parent
LAWS = (
    "trace-source-word",
    "trace-split-size",
    "trace-split-palette",
    "diagram-split-projection",
    "diagram-triangle-restriction",
    "diagram-triangle-repair",
    "color-avoid-three",
    "diagram-triangle-lift",
    "diagram-triangle-contract",
    "trace-turn-type",
    "trace-turn-palette",
    "trace-turn-closed",
    "diagram-turn-good",
    "diagram-turn-contract",
    "diagram-turn-by",
    "diagram-guard-repair",
    "diagram-triangle-guard",
)


def need(ok, what):
    if not ok:
        raise ValueError(what)


def run(*cmd):
    return sp.check_output(cmd, stderr=sp.STDOUT, text=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def steps(data):
    """Count the stream independently of the producer's report."""
    need(data[:8] == b"MiPROOF\1", "UMP header")
    i = 8
    n = 0
    while i < len(data) and data[i]:
        op = data[i]
        need(1 <= op <= 7, "opcode")
        n += 1
        i += 1
        for _ in range((0, 1, 5, 3, 3, 2, 5, 5)[op]):
            while data[i] & 128:
                i += 1
            i += 1
    need(data[i:] == b"\0", "UMP end")
    return n


def outer(data):
    """Locate a final implication or conjunction in an independently built challenge."""
    last, count = struct.unpack_from("<2Q", data, 8)
    pos = 24 + count * 32
    need(data[:8] == b"MiMATH\0\4", "UMD header")
    need(struct.unpack_from("<3Q", data, pos) == (8, 7, last), "goal")
    root, op, _, consequent = struct.unpack_from("<4Q", data, pos - 32)
    need(
        root == last and op in (3, 12) and consequent != 7, "implication or conjunction"
    )
    return pos, op


def negative(data):
    """Replace the consequent or final conjunct by false."""
    pos, _ = outer(data)
    return data[: pos - 8] + struct.pack("<Q", 7) + data[pos:]


def check(stock, folder, data, proof, accept):
    target = folder / "challenge.umd"
    target.write_bytes(data)
    for cmd in (
        [stock / "check-solution", target, proof],
        [stock / "build/four-color/independent-check"],
    ):
        with proof.open("rb") as stream:
            proc = sp.run(
                cmd, check=False, cwd=folder, stdin=stream, capture_output=True
            )
        passed = proc.returncode == 0 and proc.stdout.strip() == b"challenge proven"
        failed = proc.returncode > 0 and b"challenge proven" not in proc.stdout
        need(passed if accept else failed, f"{cmd[0].name} unexpected result")


def replay(stock, prover, folder, laws=LAWS):
    need(run("git", "-C", stock, "rev-parse", "HEAD").strip() == REV, "stock revision")
    run("git", "-C", stock, "diff", "--exit-code", "HEAD", "--")
    base = folder / "base.umd"
    goal = folder / "goal.umd"
    proof = folder / "proof.ump"
    run(stock / "build-axioms", "--fragment", "finitary", base)

    def axioms(path):
        rows = run(stock / "print-dump", "--named", path).splitlines()
        return [s for s in rows if s.startswith("axiom ")]

    original = axioms(base)
    need(len(original) == 43, "stock inventory")
    results = {}
    for name in laws:
        run(
            prover / "definitions/build-four-color-finitary-challenge", name, base, goal
        )
        need(axioms(goal) == original, "axiom inventory changed")
        statement = run(stock / "print-dump", "--math", goal).strip().splitlines()[-1]
        output = run(prover / "prover/prove-four-color-finitary", goal, proof)
        expected = int(re.search(r"Exported (\d+) of \d+ kernel steps", output)[1])
        data, ump = goal.read_bytes(), proof.read_bytes()
        count = steps(ump)
        need(count == expected, "mismatched count")
        check(stock, folder, data, proof, True)
        check(stock, folder, negative(data), proof, False)
        results[name] = {
            "instructions": count,
            "bytes": len(ump),
            "challenge_sha256": digest(data),
            "proof_sha256": digest(ump),
            "statement_sha256": digest(statement.encode()),
            "both_accepted": True,
            (
                "both_rejected_false_consequent"
                if outer(data)[1] == 12
                else "both_rejected_false_conjunct"
            ): True,
        }
        print(name, count, flush=True)
    return {"source": REV, "finitary_axioms": len(original), "fresh": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("prover", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        result = replay(args.stock.resolve(), args.prover.resolve(), Path(work))
    if args.out:
        args.out.write_text(json.dumps(result, indent=2) + "\n")
    else:
        need(
            result == json.loads((HERE / "receipt.json").read_text()), "receipt changed"
        )


if __name__ == "__main__":
    main()
