"""Direct checks of the five-letter witnesses for the seven missing sign orbits."""

from collections import defaultdict
from itertools import permutations

BOARDS = """0124 12345 12453 12435 12345 14352 14253 14235 12345 15342 15243 15432 15432 54132 52143 54132 54132
0125 21345 54213 53214 24315 23145 54123 53124 23145 51243 53241 53241 54213 54213 54321 54321 54213
0127 21345 53214 23415 54213 21354 23154 23451 24153 21345 23145 53412 54213 51342 53241 53412 54213
0136 12345 13245 14325 12345 53214 53214 15324 52314 52341 15243 54321 54213 54213 54213 54321 54213
0137 21345 51243 21345 21543 24135 54231 21435 24531 54123 54321 51423 54321 54321 54321 54321 54321
0357 21345 24135 21345 24315 54231 53124 53214 54321 51243 54123 54213 54213 54321 53124 54321 54321
035e 12345 54312 14532 12543 14325 54321 14325 14523 54231 54231 14235 54213 54132 54132 54132 52143"""


def sign(p):
    # Cycle count gives the sign without tabulating inversions.
    seen = set()
    cycles = 0
    for i in range(len(p)):
        if i not in seen:
            cycles += 1
            while i not in seen:
                seen.add(i)
                i = p[i]
    return (len(p) - cycles) % 2


def check(row):
    mask, *labels = row.split()
    assert len(labels) == 16 and all(sorted(p) == list("12345") for p in labels)
    board = [tuple(int(i) - 1 for i in p) for p in labels]
    s = sum(sign(p) << i for i, p in enumerate(board))
    assert s == int(mask, 16)
    groups = defaultdict(lambda: [[], []])
    for t in permutations(range(4)):
        powers = [0] * 25
        for i, j in enumerate(t):
            for a, b in enumerate(board[4 * i + j]):
                powers[5 * a + b] += 1
        groups[tuple(powers)][sign(t)].append("".join(str(i + 1) for i in t))
    assert all(len(e) == len(o) for e, o in groups.values())
    print(mask, " ".join(",".join(e) + "=" + ",".join(o) for e, o in groups.values()))
    return s


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for verification")
    assert {check(r) for r in BOARDS.splitlines()} == {
        0x124,
        0x125,
        0x127,
        0x136,
        0x137,
        0x357,
        0x35E,
    }
