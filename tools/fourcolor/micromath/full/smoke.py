"""Small positive and negative checks for composing two proof streams."""
from pathlib import Path
import subprocess as sp
import sys
import tempfile


def must(ok):
    if not ok:
        raise ValueError("unexpected test outcome")


def main():
    source = Path(__file__).resolve().parent
    um = Path(sys.argv[1]).resolve()
    proof = (um / "implementations/cantor-bernstein.ump").read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        spec, saved = d / "challenge.umd", d / "saved.ump"
        spec.write_bytes((um / "implementations/cantor-bernstein.umd").read_bytes())
        saved.write_bytes(proof)
        compiler = d / "compose"
        scanner = d / "reaches"
        for target in (compiler, scanner):
            sp.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
                    source / (target.name + ".cpp"), "-o", target], check=True)

        def verify(body, good):
            trial = d / "test.ump"
            trial.write_bytes(body)
            for cmd in ([um / "check-solution", spec, trial],
                        [um / "build/four-color/independent-check"]):
                r = sp.run(cmd, input=body, capture_output=True, cwd=d)
                must(r.returncode >= 0)
                must((r.returncode == 0) == good)
                must((r.stdout.strip() == b"challenge proven") == good)

        def transform(*args, body=proof, good=True):
            r = sp.run([compiler, spec, "17", *args], input=body, capture_output=True)
            must(r.returncode == (0 if good else 1))
            if good:
                verify(r.stdout, True)
                must(len(r.stdout) < len(body))
            return r.stdout

        verify(proof, True)
        result = transform()
        verify(result[:-1], False)
        verify(b"MiPROOF\1\0", False)
        transform(spec, saved)
        transform(body=proof[:-1], good=False)
        transform(body=proof+b"\0", good=False)
        bad = bytearray(spec.read_bytes())
        # An alternative input theorem may not enter through the module.
        bad[24] ^= 1
        broken = d / "broken.umd"
        broken.write_bytes(bad)
        transform(broken, saved, good=False)
        # Read all inputs before overwriting slot one in SUB1.
        # This is a dependency-graph fixture only, not a proof of a challenge.
        sample = b"MiPROOF\1" + bytes([5,2,1, 5,0,2, 5,1,3, 5,0,4,
                                      6,1,2,3,1,1, 0])
        r = sp.check_output([scanner, "1", "3", "4", "5"], input=sample)
        must(r == b"1 reaches\n3 reaches\n4 unused\n5 reaches\n")
        print("Positive, rejection and dependency checks passed.")


if __name__ == "__main__":
    main()
