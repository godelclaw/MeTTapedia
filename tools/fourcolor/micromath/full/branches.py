"""Reconstruct the two ordered disk charts with common parent cf219."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess as sp

from check_intern import digest, require
from marks import Terms, align, batch, drawings, in_host, inputs


MARKS = ((2, 9), (2, 8), (0, 2))
INDICES = {182: [23, 24, 31], 192: [23, 24, 32], 219: [24, 25, 31]}
CHARTS = {
    182: (182, 219, (17, 18, 6), 20,
          [*range(5), 6, 5, *range(7, 18), 19, 18, 21]),
    192: (192, 219, (15, 16, 5), 18,
          [0, 1, 2, 3, 6, 4, 5, *range(7, 16), 17, 16, 19, 20, 21]),
}
SOURCES = {
    182: "2975686ec4b2b5f25f6c19529250601b4aca6f9c505de606948390654f728caf",
    192: "059f521fc54d2ecfea575d299807b8d6277a2f2224ad5082544cc4b8184df5dd",
}
GOALS = {
    182: "15262f256539abd995088ac34776f59f996e600b86af0f45a94ca8f2a9546e22",
    192: "5371c4a7be092f06ca8d3b44c2f82ab841ff8248739a4ca072e99bf0fa95dbc0",
    219: "bffc5df8c5e976b8d413e284c1efa2c7321b7add56a0cdbde4048bfbe7ccf4c6",
}
PROOFS = {
    182: "2827eb3a2653fc2f60b45d7816b286a674ed8adc08bdd59c3b7734e5f6d74019",
    192: "26cdeec05be66477a65f0bbee820621c23fa17b47000c3a6dfd30107334f3468",
}
PARENT = "98232fecefc02e611cb09ca06726c75c65f4e339a1040b46412586210e7f3231"


def source(stock):
    return drawings(stock, INDICES, MARKS, {182: [27], 192: [27], 219: [28]})


def instantiate(template, chart):
    """Specialize the cf269 chart after the three-mark and reversal patches."""
    (_, _, (x, y, w), z, order) = chart
    n = len(order)
    require(n == 21 and sorted([*order, z]) == list(range(22)), "name map")

    def labels(letter, values):
        return "{" + ",".join(f"p.{letter}{i}" for i in values) + "}"

    # Length and final index of the old list, followed by the split triangle.
    text = re.sub(r"\b21\b", str(n - 1), template)
    text = re.sub(r"\b22\b", str(n), text)
    text = text.replace(".x=p.h9,.y=p.h10,.w=p.h3,.z=p.k14,",
                        f".x=p.h{x},.y=p.h{y},.w=p.h{w},.z=p.k{z},")
    text = text.replace("][9]", f"][{x}]").replace("][10]", f"][{y}]")
    text, count = re.subn(r"\.name=\{\{p.h0,.*?\}\}\};",
                          ".name={" + labels("h", range(n)) + ",\n           "
                          + labels("k", order) + "}};", text, flags=re.S)
    require(count == 1, "one naming chart")
    # The last part mentions the endpoints of the three old marked edges.
    where = text.index("  Symbol candidates[][2]")
    names = {"1": "0", "2": "2", "3": "9", "8": "8"}
    return text[:where] + re.sub(r"\bp\.h([1238])\b", lambda m: "p.h" + names[m[1]],
                                 text[where:])


def chart_source(stock, producer, index):
    require(stock != producer, "use a separate producer")
    disks, chart = source(stock), CHARTS[index]
    terms = Terms()
    orders = align(disks, chart)
    print("Cyclic orders", index, orders)
    for side, key, order in zip("hk", chart[:2], orders, strict=True):
        terms.disk(side, disks[key], order, marks=MARKS)
    for folder in ("prover", "definitions"):
        terms.write(producer / folder / "four-color/triangle-values.inc", folder == "prover")
    path = producer / "prover/four-color/triangle-instance.inc"
    text = instantiate(path.read_text(), chart)
    require(sha256(text.encode()).hexdigest() == SOURCES[index], "instance source")
    path.write_text(text)


def geometry(stock, folder):
    """Derive all three goals and prepare only the one parent repair."""
    geom = folder / "proof"
    geom.mkdir()
    disks = source(stock)
    for chart in CHARTS.values():
        align(disks, chart)
    facts = runpy.run_path(str(stock / "prover/four-color/experiment/structure-input.py"))
    host = (stock / "definitions/four-color/www/challenge.umd").read_bytes()
    for i, disk in disks.items():
        key = str(i)
        facts["write"](geom / key, facts["witnesses"](disk))
        sp.run([stock / "build/four-color/flip-certificate", "--build-exclusion-challenge",
                key, key + ".umd"], cwd=geom, check=True)
        goal = geom / (key + ".umd")
        require(digest(goal)[0] == GOALS[i], "exclusion goal")
        (geom / f"p{i}.umd").write_bytes(in_host(goal.read_bytes(), host))
    derived = inputs(stock, geom, "cf219", "28", INDICES[219])
    require(derived.read_bytes() == (geom / "219").read_bytes(), "same parent")


def modules(stock, folder):
    geom = folder / "proof"
    for i in CHARTS:
        work = folder / str(i)
        work.mkdir()
        record = batch(stock, folder / f"c{i}", geom / "inputs", work, geom / str(i),
                       ["cf219", f"cf{i}"], "module", parent="cf219", module_sha=GOALS[i])
        require(record["proof_sha256"] == PROOFS[i], "derived module")
    dictionary = folder / "dictionary"
    dictionary.mkdir()
    sp.run([stock / "build/four-color/flip-certificate", "--batch-exclusions",
            folder / "182/module2/manifest", "proof"], cwd=dictionary, check=True)
    require(digest(dictionary / "proof.umd")[0] ==
            "79c70461fee9691d12ea331a5b5dfe55e36ed53d9cc36d814be312e9f2546379",
            "syntax dictionary")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("action", choices=["prepare", "modules"])
    args = parser.parse_args()
    stock, folder = args.stock.resolve(), args.folder.resolve()
    if args.action == "prepare":
        for i in CHARTS:
            chart_source(stock, folder / f"c{i}", i)
        geometry(stock, folder)
    else:
        modules(stock, folder)


if __name__ == "__main__":
    main()
