"""One local law in Dedukti and Micromath. No SAT solver or graph bound."""

from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import shutil
from struct import iter_unpack, pack
import subprocess
import sys

from compose import interface, rules, true_meet, claim
from replay import check_bridge, verify, rejected
from readback import require

# The stock profile supplies T = (C AND (A OR B)) and the equation
# T = (C AND A) OR (C AND B), where X packs C,A and Y carries B.
# C means that the proposed field uses this colour at the new vertex.
# A,B mean that some earlier neighbour uses it in the respective group.
# Symbols 13,18 are the conflicts on each side and 17 is their union.
NEW = [
    (19, 2, 17, 17),  # direct = NOT T
    (20, 2, 13, 18),  # left   = NOT (C AND A)
    (21, 2, 18, 18),  # right  = NOT (C AND B)
    (22, 3, 20, 21),  # split  = left AND right
    (23, 2, 19, 1),
    (24, 2, 22, 1),
    (25, 3, 23, 22),
    (26, 3, 24, 19),
    (27, 2, 25, 25),  # split implies direct
    (28, 2, 26, 26),  # direct implies split
    (29, 3, 27, 28),
]


def prove(f, imports):
    step, sub = rules(f, imports)
    h = [f"Challenge.h{i}" for i in range(len(imports))]
    # Slot 22 defines direct. Slots 23..25 define left, right and split.
    step("snd", (18, 1, 13, 18), "proj2", (13, 18))
    sub("right", (21, 9, 13, 18), "sub2", h[8], "snd", "snd", h[24])
    sub("split", (22, 10, 13, 18), "sub2", h[9], h[23], "right", h[25])
    # Distributivity (slot 21) and the definition of OR give T = NOT split.
    sub("unionBad", (17, 2, 22, 22), "sub1", h[10], "split", "split", h[21])
    step("pick", (22, 0, 22, 22), "proj1", (22, 22))
    sub("safe", (22, 2, 17, 17), "sub1", h[0], "unionBad", "unionBad", "pick")
    step("bad", (17, 17, 0, 1), "refl", (17,))
    sub("agree", (22, 19, 0, 1), "sub2", h[22], "bad", "bad", "safe")
    # 'agree' is the pointwise equality. Publish both implications as one
    # Boolean challenge so that stock checkers can verify it directly.
    for i in (0, 1, 19, 23, 24):
        step(f"id{i}", (i, i, 0, 1), "refl", (i,))
    sub("back", (19, 22, 0, 1), "sub2", "agree", "id0", "id1", "id19")
    for j, (side, op, equality) in enumerate([("forward", 19, "back"), ("reverse", 22, "agree")]):
        x, y = side + "X", side + "Y"
        step(x, (op, 0, op, 1), "proj1", (op, 1))
        step(y, (1, 1, op, 1), "proj2", (op, 1))
        sub(side + "Zero", (7, 7, op, 1), "sub2", h[6], y, y, h[6])
        sub(side + "Void", (7, 3, 23 + j, op), "sub1", h[5], h[26 + j], x, side + "Zero")
        no = side + "False"
        sub(no, (7, 25 + j, 0, 1), "sub2", h[28 + j], f"id{23 + j}", equality, side + "Void")
        sub(side, (8, 27 + j, 0, 1), "sub2", h[30 + j], no, no, h[7])
    true_meet(step, sub, h[6], h[7], h[13])
    goal = (8, 29, 0, 1)
    sub("glue", goal, "sub2", h[32], "forward", "reverse", "both")
    print(f"thm delivered : {claim(goal)} := glue.", file=f)


def main(um, bridge, dk, out):
    check_bridge(bridge)
    sys.path.insert(0, str(bridge / "recipes"))
    from lower_dedukti import decode_source
    from repack_micromath import write_proof

    out.mkdir(parents=True)
    subprocess.run([um / "build-axioms", "--fragment", "bool", out / "base.umd"], check=True)
    base = (out / "base.umd").read_bytes()
    require(
        sha256(base).hexdigest()
        == "93fc3f29e861f4dcfce25ba5a492316224320bdb0f38ae47f36c318aedf22dce",
        "foundation",
    )
    k = 24 + 22 * 32
    imports = list(iter_unpack("<4Q", base[24:k])) + NEW
    raw = base[:8] + pack("<QQ", 29, len(imports)) + b"".join(pack("<4Q", *h) for h in imports)
    raw += pack("<3Q", 8, 7, 29) + base[k + 24 :]
    (out / "challenge.umd").write_bytes(raw)
    shutil.copyfile(bridge / "MmEquality.dk", out / "MmEquality.dk")
    interface(out, range(2, 19), imports, NEW)
    source = out / "Solution.dk"
    with source.open("w") as f:
        prove(f, imports)
    for name in ("MmEquality", "Challenge", "Solution"):
        subprocess.run([dk, "check", "-e", name + ".dk"], cwd=out, check=True)
    body = decode_source(source, (29, len(imports), imports), [])
    proof = out / "proof.ump"
    proof.write_bytes(write_proof(b"MiPROOF\1", body))
    r = verify(um, out, proof)
    require(len(body) == 32, "unexpected size for direct proof")
    print(len(body), "instructions", r)
    # Substituting a left-hand conflict for a right-hand conflict breaks agreement.
    broken = out / "broken"
    broken.mkdir()
    bad = bytearray(raw)
    bad[k + 2 * 32 : k + 3 * 32] = pack("<4Q", 21, 2, 13, 13)
    (broken / "challenge.umd").write_bytes(bad)
    rejected(um, broken, proof)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
