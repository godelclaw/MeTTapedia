"""Small equations isolating the two composition rules and their side conditions."""
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

from check_intern import HERE, check, require
from schedule_test import encode


def challenge(rows):
    # A synthetic v4 theory. The goal symbol 10 denotes truth, and
    # symbols 11 and 12 can name equal but syntactically distinct inputs.
    rows = [*rows, (10, 8, 0, 1)]
    data = [12, len(rows), *(x for r in rows for x in r), 8, 7, 10, 48, *([0] * 6)]
    return b"MiMATH\x00\x04" + struct.pack(f"<{len(data)}Q", *data)


def neutral(rename):
    a = 11 if rename else 0
    data = challenge([(0,3,0,8), (8,8,0,0), (8,8,1,1), (9,3,9,8),
                      (9,10,a,1), (8,3,9,8), (8,8,0,1), (0,a,0,1)])
    body = encode((5,9,10), (5,1,11), (7,3,10,6,5,12), (6,4,7,11,12,12), (0,))
    return data, body, int(not rename), 0


def nested(inner, outer):
    a = 12 if inner else 0
    b = 11 if outer else 0
    # Use symbol 2 as the intermediate operator and 9 as the name.
    data = challenge([(9,10,b,1), (2,10,b,1), (8,2,a,1),
                      (b,b,0,1), (0,b,0,1), (a,0,0,1)])
    body = encode((5,1,8), (7,1,3,8,0,9), (7,9,5,8,2,9), (6,0,4,8,9,9), (0,))
    return data, body, 0, int(not inner and not outer)


def test(stock, tmp):
    binary = tmp / "compose"
    sp.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
            HERE / "compose.cpp", "-o", binary], check=True)
    spec = tmp / "challenge.umd"
    result = tmp / "test.ump"
    for data, body, nr, nf in (neutral(False), neutral(True),
                               nested(False, False), nested(True, False),
                               nested(False, True)):
        proof = b"MiPROOF\x01" + body
        result.write_bytes(proof)
        check(stock, tmp, data, result, True)
        run = sp.run([binary, spec, "7", "--reduce"], input=proof, capture_output=True,
                     check=True)
        require(f"neutral {nr}, unfolded {nf}".encode() in run.stderr.splitlines(),
                "unexpected reduction")
        result.write_bytes(run.stdout)
        check(stock, tmp, data, result, True)
    print("Both rewrites and all three argument-change controls passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(sys.argv[1]).resolve(), Path(directory))
