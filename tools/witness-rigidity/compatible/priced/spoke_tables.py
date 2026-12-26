"""Generate the base expansions in Petersen.lean and PetersenLower.lean."""

import csv
import json

from petersen import HERE, certificate, left, right


def pack(values, base):
    return sum(a * base**i for i, a in enumerate(values))


def words(rows):
    return pack([pack(row, 3) for row in rows], 243)


def inverse(rows):
    result = []
    for i in range(243):
        v = bytes((i // (3**a)) % 3 for a in range(5))
        result.append(rows.index(v) if v in rows else 0)
    return pack(result, 30)


def tables():
    s = dict(left=words(left), right=words(right), left_inv=inverse(left), right_inv=inverse(right))
    with open(HERE / "peel.csv") as f:
        for row in csv.DictReader(f):
            n, k = [int(row[a]) for a in ("size", "rounds")]
            if (n, k) in [(12, 1), (18, 2), (20, 3), (21, 5)]:
                cert = sorted(certificate(int(row["example_mask"]), k))
                s[n] = [
                    k,
                    pack([p for p, x, y in cert], k),
                    pack([left.index(x) for p, x, y in cert], 30),
                    pack([right.index(y) for p, x, y in cert], 30),
                ]
    return s


if __name__ == "__main__":
    print(json.dumps({a: str(b) if not isinstance(b, list) else list(map(str, b))
                      for a, b in tables().items()}, indent=2))
