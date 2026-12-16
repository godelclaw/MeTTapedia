"""Small positive and negative checks for composing two proof streams."""
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile


def must(ok):
    if not ok:
        raise ValueError("unexpected test outcome")


def with_consumer(spec, proof):
    """Repeat the last theorem by substitution after a real use of its result."""
    _, n = struct.unpack_from("<2Q", spec, 8)
    goal = struct.unpack_from("<Q", spec, 24 + n * 32 + 16)[0]
    data = iter(proof[8:])
    count, high = 0, n
    for op in data:
        if not op:
            break
        count += 1
        for _ in range((0, 1, 5, 3, 3, 2, 5, 5)[op]):
            x = shift = 0
            while True:
                byte = next(data)
                x |= (byte & 127) << shift
                if byte < 128:
                    break
                shift += 7
        if op != 1:
            high = max(high, x + 1)
    must(op == 0 and not list(data))
    body = bytearray(proof[:-1])
    for step in ((5, goal, high), (5, 0, high+1), (5, 1, high+2),
                 (6, high, high+1, high+2, x, x), (0,)):
        for v in step:
            while v >= 128:
                body.append(128 | (v & 127))
                v >>= 7
            body.append(v)
    return bytes(body), count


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
        extended, cut = with_consumer(spec.read_bytes(), proof)
        verify(extended, True)
        transform(spec, saved, str(cut), body=extended)
        transform(spec, saved, str(cut+1), body=extended, good=False)
        transform(spec, saved, str(cut+100), body=extended, good=False)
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
