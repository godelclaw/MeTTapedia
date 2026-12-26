"""Build the Lean linker, then compare its output with the junction proof."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack, unpack_from
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import os
import shutil
import sys


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[4] / "lean/fourcolor-classical/compositional"
UPSTREAM = {
    "MeTTailCore/Tools/ReprMatchers":
        "728f2917cc2c0d1fdc810a0f9b9356bf57f0170b719cb02910ee972b6b912e0e",
    "Mettapedia/GSLT/Compilation/Correctness/SetHistory":
        "ea4aa6b0e4f83a525b0a962813c62ec1ee91f3ef326ea9373f9330d78bd61e20",
    "Mettapedia/Languages/Micromath/Kernel":
        "972abc722eca74323e2dfae487d4df71bdd3d3c534065872cb6360e9f9a578e0",
    "Mettapedia/Languages/Micromath/ModelExtension":
        "88e58821e7e2b95fdeadd0cef430ecf0be6a6e169a80f50909cfdc973077ae81",
    "Mettapedia/Languages/Micromath/InstructionSemantics":
        "56991460f6c03da8f104b9f93334914d807ca12878d3687b430e2df700c90d55",
    "Mettapedia/Languages/Micromath/PersistentReplay":
        "be4167f5be5215dff6e45d99ced8ed87c860eb11680a404e4f0acbbccdc08004",
}
LOCAL = ("Address", "Simulate", "History", "Publish", "Modules", "Composition",
         "Consumer", "Persistent", "Junction", "Compile", "Cache", "Accept", "JunctionAudit")
INPUTS = {"carry": 70, "request": 115, "reverse": 141, "concatenate": 168, "flow": 182}
SNAPSHOT = {6: (7, 7, 1, 1), 7: (8, 2, 7, 7), 13: (0, 3, 0, 8),
            186: (183, 3, 70, 115), 187: (184, 3, 183, 141),
            188: (185, 3, 168, 182), 189: (186, 3, 184, 185)}
EXPECTED = "624ebbe0809b17d7949d136bb9ea171e47afe53bf9863d1957358a715b76abed"
REPACK = "dcaaafd1c349acd50004cd16e21fe01030631c03561d56091fe53c5600c1da67"
HEADER = b"MiPROOF\1"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def build(root, upstream):
    paths = check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT, text=True)
    env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + paths.strip())
    for name, digest in UPSTREAM.items():
        project = "batteries/mettail-core" if name.startswith("MeTTailCore/") else "mettapedia"
        source = upstream / "lean" / project / (name + ".lean")
        data = source.read_bytes()
        check(sha256(data).hexdigest() == digest, f"source mismatch for {name}")
        path = root / (name + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    shutil.copytree(HERE / "MettapediaFourColor", root / "MettapediaFourColor")
    for name in [*UPSTREAM, *("MettapediaFourColor/Micro" + n for n in LOCAL)]:
        path = root / (name + ".lean")
        cmd = ["lean", "--root=" + str(root), "-o", path.with_suffix(".olean"), path]
        run(cmd, cwd=PROJECT, env=env, check=True)
    return env


def rows(path, lines):
    with path.open("w", encoding="ascii") as output:
        for line in lines:
            print(*line, file=output)


def prepare(root, folder, read_proof):
    data = (folder / "all.umd").read_bytes()
    check(data == (folder / "challenge.umd").read_bytes(), "challenge changed")
    check(data[:8] == b"MiMATH\0\4" and unpack_from("<QQ", data, 8) == (186, 190),
          "wrong snapshot")
    claims = list(iter_unpack("<4Q", data[24:6104]))
    check(max(map(max, claims)) <= 186, "fresh name in initial snapshot")
    check(all(claims[k] == v for k, v in SNAPSHOT.items()), "bad junction input")
    check(unpack_from("<QQQ", data, 6104) == (8, 7, 186), "wrong challenge")
    rows(root / "start", claims)
    for name, goal in INPUTS.items():
        local = (folder / name / "challenge.umd").read_bytes()
        check(local[:6104] == data[:6104], f"snapshot changed in {name}")
        check(unpack_from("<QQQ", local, 6104) == (8, 7, goal), f"wrong goal in {name}")
        header, ops = read_proof((folder / name / "proof.ump").read_bytes())
        check(header == HEADER, "unexpected format")
        frontier = 186
        source = []
        for op, args in ops:
            if op in (1, 2):
                frontier += 1
                check(args[0] == frontier, f"wrong fresh name in {name}")
                args = args[1:]
            source.append([op, *args])
        rows(root / name, source)


def compare(root, folder, write_proof):
    frontier = 186
    steps = []
    for line in (root / "linked").read_text(encoding="ascii").splitlines():
        op, *args = map(int, line.split())
        if op in (1, 2):
            frontier += 1
            args.insert(0, frontier)
        steps.append((op, tuple(args)))
    data = write_proof(HEADER, steps)
    check(len(steps) == 62906 and frontier == 186 + 8220, "wrong stream dimensions")
    check(data == (folder / "all.ump").read_bytes(), "Lean and linked stream differ")
    check(sha256(data).hexdigest() == EXPECTED, "different junction fixture")
    print(f"Identical streams, {len(steps)} instructions, {len(data)} bytes, SHA-256 {EXPECTED}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("curriculum", type=Path)
    parser.add_argument("junction", type=Path)
    args = parser.parse_args()
    codec = args.curriculum / "repack_micromath.py"
    check(sha256(codec.read_bytes()).hexdigest() == REPACK, "unexpected proof codec")
    sys.path.insert(0, str(args.curriculum.resolve()))
    from repack_micromath import read_proof, write_proof
    with TemporaryDirectory() as work:
        root = Path(work)
        prepare(root, args.junction, read_proof)
        env = build(root, args.upstream)
        run(["lean", "--run", HERE / "Link.lean", root], cwd=PROJECT, env=env, check=True)
        compare(root, args.junction, write_proof)


if __name__ == "__main__":
    main()
