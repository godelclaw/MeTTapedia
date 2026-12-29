"""Small stock proofs exercising shared interchanges and their side conditions."""
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from check_intern import HERE, check, require
from reduce_test import challenge
from schedule_test import encode


def cases():
    identity = (3, 3, 0, 1)
    swap = (3, 3, 1, 0)
    goal = (10, 3, 11, 12)
    forward = (8, 3, 11, 12)
    back = (8, 3, 12, 11)
    # Opposite instance, both proofs of symmetry and no such proof.
    for law, flips in ((swap, 1), (identity, 0)):
        rows = [law, goal, back, forward]
        body = encode((5, 11, 5), (5, 12, 6), (7, 1, 5, 6, 3, 7), (0,))
        yield rows, body, flips, 0, 0, 0
    # The reversed equation has a different result, or comes later.
    for rows, slot in (([swap, goal, (9, 3, 12, 11), forward], 3),
                       ([swap, goal, forward, back], 2)):
        body = encode((5, 11, 5), (5, 12, 6), (7, 1, 5, 6, slot, 7), (0,))
        yield rows, body, 0, 0, 0, 0
    # A name for the reverse side can be reused only with symmetry.
    # An unconstrained fresh name can be specialised, even if a later
    # definition uses it. The next fresh name must keep the correct index.
    for law, rev in ((swap, 1), (identity, 0)):
        rows = [law, goal, forward]
        body = encode((1, 13), (2, 14, 0, 13, 1, 4), (2, 15, 3, 12, 11, 5),
                      (5, 11, 6), (5, 12, 7), (7, 1, 6, 7, 2, 8), (0,))
        yield rows, body, 0, rev, 0, 0

    # The law F = F(i,i) lets a single premise serve twice. Both
    # directions are possible. Changing the law or the result forbids it.
    for i, u in enumerate((11, 12)):
        diagonal = (3, 3, i, i)
        for law, value, count in ((diagonal, 8, 1), (identity, 8, 0), (diagonal, 9, 0)):
            rows = [law, goal, (value, 3, u, u), forward]
            body = encode((5, 11, 5), (5, 12, 6), (7, 1, 5, 6, 3, 7), (0,))
            yield rows, body, 0, 0, count, 0
        # Fold to the new name and unfold with a different spelling of
        # its second (or first) argument. Only the diagonal law lets
        # the name itself be replaced immediately.
        for law, count in ((diagonal, 1), (identity, 0)):
            rows = [law, goal, (8, 3, u, u), (u, 9, 0, 1), (23 - u, 9, 0, 1)]
            old, new = ((6, 3), (6, 4)) if not i else ((3, 7), (4, 7))
            left, right = (11, 9) if not i else (9, 12)
            body = encode((5, 11, 6), (5, 12, 7), (2, 13, 3, left, right, 8),
                          (7, 8, *old, 2, 9), (6, 8, *new, 9, 10),
                          (7, 1, 6, 7, 10, 11), (0,))
            yield rows, body, 0, 0, count, count


def test(stock, tmp):
    binary = tmp / "compose"
    sp.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
            HERE / "compose.cpp", "-o", binary], check=True)
    spec = tmp / "challenge.umd"
    result = tmp / "test.ump"
    for rows, body, flips, rev, fold, name in cases():
        data = challenge(rows)
        proof = b"MiPROOF\x01" + body
        result.write_bytes(proof)
        check(stock, tmp, data, result, True)
        run = sp.run([binary, spec, "7", "--commute"], input=proof, capture_output=True,
                     check=True)
        log = run.stderr.decode().splitlines()
        require(f"flips {flips}" in log and f"newrev {rev}" in log, "interchange counts")
        require(f"unary {fold} {name}" in log, "diagonal counts")
        summary = json.loads(next(s for s in log if s.startswith('{"input_steps"')))
        require(summary["opcodes"][0] == 0, "private parameter")
        result.write_bytes(run.stdout)
        check(stock, tmp, data, result, True)
    print("All interchanges, side conditions and name tests passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(sys.argv[1]).resolve(), Path(directory))
