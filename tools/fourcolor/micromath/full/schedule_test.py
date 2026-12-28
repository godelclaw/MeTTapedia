"""Small tests of equation scheduling on the stock Cantor–Bernstein proof."""
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

from check_intern import HERE, check, require


def encode(*rows):
    data = bytearray()
    for row in rows:
        for i in row:
            while i >= 128:
                data.append(128 | (i & 127))
                i >>= 7
            data.append(i)
    return bytes(data)


def last(proof, high):
    it = iter(proof[8:])
    count, slot = 0, 0
    for op in it:
        if not op:
            break
        count += 1
        for operand in range((0, 1, 5, 3, 3, 2, 5, 5)[op]):
            val = shift = 0
            while True:
                byte = next(it)
                val |= (byte & 127) << shift
                if byte < 128:
                    break
                shift += 7
            if op < 3 and operand == 0:
                high = val
        if op != 1:
            slot = val
    require(op == 0 and not list(it), "end of proof")
    return high + 1, count, slot


def test(stock, tmp):
    binary = tmp / "schedule"
    sp.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
            HERE / "schedule.cpp", "-o", binary], check=True)
    base = stock / "implementations/cantor-bernstein"
    spec = base.with_suffix(".umd")
    challenge = spec.read_bytes()
    high, n = struct.unpack_from("<2Q", challenge, 8)
    goal = struct.unpack_from("<Q", challenge, 24 + n * 32 + 16)[0]
    proof = base.with_suffix(".ump").read_bytes()
    fresh, cut, root = last(proof, high)
    before = proof[:-1]
    result = tmp / "out.ump"

    # Replace the new definition by a later copy of the root proof.
    # Both subsequent substitutions consume the definition's slot.
    d, g, x, y, z, t = range(root + 1, root + 7)
    start = [(2, fresh, goal, 0, 1, d), (5, goal, g), (5, 0, x), (5, 1, y)]
    finish = [(6, g, x, y, root, z), (7, d, x, y, z, t), (6, d, x, y, t, t), (0,)]
    pos = before + encode(*start, *finish)

    # The same apparent candidate depends on the very name to be
    # removed, via a projection mentioning it and a transitive premise.
    # Both intermediate results 0 = 0(0,1) look identical.
    hidden = [(3, 0, fresh, z), (5, fresh, t), (7, z, x, t, z, x)]
    cycle = before + encode(*start, *hidden, *finish)

    def run(body, window, *args, bad=False):
        cmd = [binary, spec, str(window), *map(str, args)]
        r = sp.run(cmd, input=body, capture_output=True)
        require(r.returncode == int(bad), str(r.stderr[-300:]))
        return r

    for stream in (pos, cycle):
        result.write_bytes(stream)
        check(stock, tmp, challenge, result, True)
        for window in (1, 31, cut, cut + 10):
            transformed = run(stream, window, 0, cut + 1)
            result.write_bytes(transformed.stdout)
            check(stock, tmp, challenge, result, True)
            pruned = cut % window + 5 < window and stream == pos
            line = transformed.stderr.splitlines()[-1]
            require(line.startswith(f"row {cut+1} -> ".encode()), "missing trace")
            require((int(line.split()[-1]) == 0) == pruned, "cycle or missed reuse")
    prefix = run(pos, cut, 1)
    require(not prefix.stdout and f"{cut} input,".encode() in prefix.stderr, "dry run")
    for args in ((0, 0), (2**32, 0), (1, -3), (2, 1, "x")):
        run(pos, *args, bad=True)
    for body in (pos[:-1], pos + b"x", before + encode((2, fresh, fresh, 0, 1, d), (0,))):
        run(body, cut, 0, bad=True)
    print("Forward use, hidden dependency, slot reuse, window boundaries and rejections passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(sys.argv[1]).resolve(), Path(directory))
