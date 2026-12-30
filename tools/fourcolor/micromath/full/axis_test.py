"""Focused stock proofs for both directions of the one-coordinate rule."""
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from check_intern import HERE, check, require
from reduce_test import challenge
from schedule_test import encode


def case(d, shrink, failure):
    # F = H(0,1). Derive 8 = F(a,b) via H and feed it to the goal.
    # An earlier fact uses the same coordinate, but a different spelling.
    # Change just one hypothesis at a time.
    u = 11 + d
    pair = (11, 12)
    diagonal = (u, u)
    x, y = diagonal if shrink else pair
    a, b = pair if shrink else diagonal
    if failure == "coordinate":
        a, b = (12, 11) if shrink else (23-u, 23-u)
    tag = (3, 3, 0, 1) if failure == "law" else (3, 3, d, d)
    old = (9 if failure == "result" else 8, 3, a, b)
    rows = [tag, old, (3, 9, 0, 1), (8, 9, x, y), (10, 3, x, y)]
    ops = [(3+d, 11, 12, 6), (3, x, y, 7), (4, x, y, 8),
           (7, 2, 7, 8, 3, 9), (5, x, 10), (5, y, 11),
           (7, 4, 10, 11, 9, 12), (0,)]
    return challenge(rows), b"MiPROOF\x01" + encode(*ops)


def test(stock, tmp):
    binary = tmp / "compose"
    sp.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
            HERE / "compose.cpp", "-o", binary], check=True)
    spec = tmp / "challenge.umd"
    result = tmp / "test.ump"
    for d in (0, 1):
        for shrink in (False, True):
            for failure in ("", "coordinate", "law", "result"):
                data, proof = case(d, shrink, failure)
                result.write_bytes(proof)
                check(stock, tmp, data, result, True)
                run = sp.run([binary, spec, "7", "--axis"], input=proof, capture_output=True,
                             check=True)
                log = run.stderr.decode().splitlines()
                counts = [0]*4
                counts[2*shrink+d] = int(not failure)
                require("axis " + " ".join(map(str, counts)) in log,
                        f"rewrite counts at {(d, shrink, failure)}: {log}")
                result.write_bytes(run.stdout)
                check(stock, tmp, data, result, True)
    print("Both directions and all side conditions passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(sys.argv[1]).resolve(), Path(directory))
