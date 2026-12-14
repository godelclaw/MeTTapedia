"""Generate and independently replay one closed proof through order eighteen."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from circuit import Order, Terms
from compose import link
from readback import check, require
from turn import turn

HERE = Path(__file__).resolve().parent
BRIDGE = "057625be5ae9f32505795296a0e02ecdcabd8e19"
# A second transcription uses little-endian five-bit masks.
POLICIES = [
    ("012123", 4),
    ("012323", 22),
    ("012123", 1),
    ("012312", 20),
    ("012323", 8),
    ("012132", 15),
    ("012312", 8),
    ("012123", 21),
    ("012132", 17),
    ("012132", 22),
]
SIZES = range(12, 19)


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def verify(um, folder, proof):
    for cmd in (
        [um / "check-solution", "challenge.umd", proof],
        [um / "build/four-color/independent-check"],
    ):
        with proof.open("rb") as f:
            p = subprocess.run(cmd, cwd=folder, stdin=f, check=True, stdout=subprocess.PIPE)
        require(p.stdout.strip() == b"challenge proven", "expected a positive theorem")
    return {
        "challenge": digest(folder / "challenge.umd"),
        "proof": digest(proof),
        "proof_bytes": proof.stat().st_size,
        "both_checkers": "challenge proven",
    }


def rejected(um, folder, proof):
    for cmd in (
        [um / "check-solution", "challenge.umd", proof],
        [um / "build/four-color/independent-check"],
    ):
        with proof.open("rb") as f:
            p = subprocess.run(cmd, cwd=folder, stdin=f, capture_output=True)
        require(p.returncode == 1, "wrong target or damaged proof escaped rejection")


def produce(command):
    output = subprocess.check_output(command, text=True)
    return {key: int(count) for key, count in re.findall(r"(\w+)=(\d+)", output)}


def check_bridge(bridge):
    require(
        digest(bridge / "MmEquality.dk")
        == "9f08bf8377c045c9df21b60be6483dd013b4bbae57ee9e2f8b053ef37040ac52",
        "equality library",
    )
    require(
        digest(bridge / "recipes/lower_dedukti.py")
        == "6d1c1e75e471a711c2c82e5195794512e830d94a2ae5d3ee3ae6d8bb0b800486",
        "proof reader",
    )


def run(um, bridge, dk, folder):
    folder.mkdir(parents=True)
    check_bridge(bridge)
    subprocess.run(
        [
            "make",
            "-s",
            "-f",
            "Makefile",
            "-f",
            HERE / "native.mk",
            f"SRC={HERE}",
            f"OUT={folder}",
            folder / "lift",
            folder / "join",
            folder / "instance",
            "build-axioms",
            "check-solution",
            "build/four-color/independent-check",
            "sat/cadical/build/cadical",
        ],
        cwd=um,
        check=True,
    )
    subprocess.run([um / "build-axioms", "--fragment", "bool", folder / "base.umd"], check=True)
    base = (folder / "base.umd").read_bytes()
    terms = Terms(base)
    orders = [Order(terms, n) for n in SIZES]
    root = terms.conjoin([o.goal for o in orders])
    target = terms.dump(root)
    (folder / "all.umd").write_bytes(target)
    (folder / "challenge.umd").write_bytes(target)
    require(check(base, target, SIZES, POLICIES) == [o.goal for o in orders], "target readback")
    try:
        check(base, target, SIZES, POLICIES[:-1] + [("012132", 26)])
    except (ValueError, KeyError):
        pass
    else:
        raise ValueError("readback missed a schedule mutation")
    receipt = {
        "foundation": digest(folder / "base.umd"),
        "bridge": BRIDGE,
        "inputs": {"edge_bits": 153, "face_bits": 816},
        "domain": "Rooted discovery coordinates, 12 through 18. No colouring inputs.",
        "instructions": "MiPROOF v1 before END",
        "orders": {},
    }
    for o in orders:
        d = folder / str(o.n)
        d.mkdir()
        (d / "challenge.umd").write_bytes(terms.dump(o.goal))
        o.export(d)
        print(f"Order {o.n}", flush=True)
        solve = subprocess.run(
            [
                um / "sat/cadical/build/cadical",
                "-q",
                "--lrat",
                "--no-binary",
                "input.cnf",
                "proof.lrat",
            ],
            cwd=d,
            capture_output=True,
        )
        require(solve.returncode == 20, f"coverage failed at {o.n}: {solve.stdout[:150]!r}")
        result = produce(
            [folder / "lift", d / "challenge.umd", d / "circuit", d / "proof.lrat", d / "proof.ump"]
        )
        result.update(verify(um, d, d / "proof.ump"))
        result["search_gates"] = len(o.gates)
        receipt["orders"][o.n] = result
    print("Linking the seven results", flush=True)
    steps = link(bridge, dk, folder, orders, root)
    joined = verify(um, folder, folder / "all.ump")
    joined.update(
        {
            "dedukti_steps": steps,
            "module_export_steps": 3 + len(orders),
            "exported": sum(r["exported"] for r in receipt["orders"].values())
            + steps
            + 3
            + len(orders),
        }
    )
    receipt["combined"] = joined
    # The same definitions with just the designated target changed.
    rejected(um, folder / "13", folder / "12/proof.ump")
    d = folder / "turn"
    d.mkdir()
    target, outcomes = turn(base)
    (d / "challenge.umd").write_bytes(target)
    result = produce([folder / "instance", d / "challenge.umd", d / "proof.ump"])
    result.update(verify(um, d, d / "proof.ump"))
    result["rootings"] = outcomes
    receipt["turn19"] = result
    damaged = (d / "proof.ump").read_bytes()[:-1]
    (d / "truncated.ump").write_bytes(damaged)
    rejected(um, d, d / "truncated.ump")
    receipt["rejected"] = [
        "changed schedule at readback",
        "duplicated Dedukti branch",
        "wrong target by both checkers",
        "truncated stream by both checkers",
    ]
    (folder / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("Combined proof and turn control accepted", joined["exported"], flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ("micromath", "curriculum", "dk", "output"):
        cli.add_argument(k, type=lambda x: Path(x).resolve())
    args = cli.parse_args()
    run(args.micromath, args.curriculum, args.dk, args.output)
