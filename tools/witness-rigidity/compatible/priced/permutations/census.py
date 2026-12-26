"""Check the exact sign orbits and label counts. Requires Python 3.10+ and C++17."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from layers import ALL, GROUP, P, det, normalized, parity, search, transform

HERE = Path(__file__).resolve().parent


def orbits():
    """Only permutations, transpose and global negation act on the output."""
    lookup = {}
    counts = {}
    for s in range(ALL + 1):
        if s in lookup or not det(s):
            continue
        masks = {transform(s, g) for g in GROUP}
        masks |= {ALL ^ t for t in masks}
        assert s == min(masks)
        counts[s] = len(masks)
        for t in masks:
            assert t not in lookup and abs(det(t)) == abs(det(s))
            lookup[t] = s
    return lookup, counts


def representatives(families, group):
    remaining = set(families)
    while remaining:
        a = min(remaining, key=lambda t: (len(t), t))
        orbit = {tuple(sorted(transform(s, g) for s in a)) for g in group}
        yield a, len(remaining & orbit)
        remaining -= orbit


def check_rectangles():
    products = {}
    for p, q in product(P, repeat=2):
        key = tuple(tuple(sorted(pair)) for pair in zip(p, q))
        assert products.setdefault(key, parity(p) ^ parity(q)) == parity(p) ^ parity(q)


def verify(labels):
    """Check all 24 terms using one-line notation, independent of mask arithmetic."""
    assert len(labels) == 16 and all(sorted(p) == list("1234") for p in labels)
    powers = Counter()
    for t in P:
        diagonal = [labels[4 * i + j] for i, j in enumerate(t)]
        exponent = tuple(tuple(sorted(col)) for col in zip(*diagonal))
        powers[exponent] += (-1) ** parity(t)
    assert not any(powers.values())
    s = sum(parity(q) << i for i, q in enumerate(labels))
    assert det(s)
    rows = [labels[i : i + 4] for i in range(0, 16, 4)]
    distinct = all(len(set(line)) == 4 for line in rows + list(zip(*rows)))
    return s, len(set(labels)), int(distinct)


def run(binary, family, mode, size, lookup, answers):
    log = subprocess.run(
        [binary, str(mode)],
        text=True,
        check=True,
        capture_output=True,
        input=" ".join(map(str, family)),
    ).stdout.splitlines()
    print(mode, len(family), size, log[0], flush=True)
    for line in log[1:]:
        *key, word = line.split()
        labels = tuple(word[i : i + 4] for i in range(0, len(word), 4))
        s, k, d = verify(labels)
        assert [s, k, d] == list(map(int, key))
        if mode != "split":
            assert normalized(s) == mode
        answers.setdefault((lookup[s], k, d), labels)


def classify(binary, raw):
    families = search(raw)
    lookup, counts = orbits()
    answers = {}
    print("template layers multiplicity partitions pairs completions")
    if raw:
        for a, n in representatives([f for fs in families.values() for f in fs], GROUP):
            run(binary, a, "split", n, lookup, answers)
    else:
        for s, fs in families.items():
            group = [g for g in GROUP if normalized(transform(s, g)) == s]
            for a, n in representatives(fs, group):
                run(binary, a, s, n, lookup, answers)
    return families, answers, counts


def table(answers, counts):
    for s, n in counts.items():
        labels = sorted({k for t, k, d in answers if s == t})
        separate = sorted({k for t, k, d in answers if s == t and d})
        print(f"{s:04x} {n} |det|={abs(det(s))}", labels, separate)


def certificates(answers):
    lines = ["orbit,count,distinct,sign,labels"]
    for (s, k, d), labels in sorted(answers.items()):
        sign = verify(labels)[0]
        lines.append(f"{s:04x},{k},{d},{sign:04x}," + " ".join(labels))
    return "\n".join(lines) + "\n"


def main():
    if not __debug__:
        raise SystemExit("Enable assertions to verify the certificates")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true")
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    check_rectangles()
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "complete"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                HERE / "complete.cpp",
                "-o",
                binary,
            ],
            check=True,
        )
        families, answers, counts = classify(binary, False)
        table(answers, counts)
        if options.independent:
            other, second, _ = classify(binary, True)
            assert families == other
            assert set(answers) == set(second)
            print("Both searches give the same families and all the same signatures")
    path = HERE / "witnesses.csv"
    if options.write:
        path.write_text(certificates(answers))
    assert path.read_text() == certificates(answers)
    print(len(answers), "certificates checked")


if __name__ == "__main__":
    main()
