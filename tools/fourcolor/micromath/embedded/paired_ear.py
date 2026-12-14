"""Check the first one-ear auxiliary rotation and reconstruct its parent."""

from collections import Counter
from paired import check, geometry, optimum
from check_five_six_joint_examples import add_ears, flip, native, native_frame
from check_native_parity_routes import bent_fixture


def one_ear():
    if not __debug__:
        raise RuntimeError("geometry checks need Python assertions")
    child, _ = flip(native(*bent_fixture()), 24, 20)
    parent = add_ears(child, 0, [(28, 24)])
    native_frame(parent, child, 0, 1)
    check(list(child["vertices"]) == list(range(32)))
    rows = [child["rings"][i] for i in range(32)]
    check(Counter(map(len, rows)) == {5: 13, 6: 18, 7: 1})
    F, edges, adj = geometry(rows)
    proposed = [
        (0, 2),
        (0, 5),
        (1, 27),
        (2, 13),
        (2, 29),
        (3, 13),
        (4, 21),
        (5, 21),
        (6, 28),
        (7, 13),
        (9, 21),
        (10, 27),
        (11, 27),
        (12, 16),
        (14, 15),
        (14, 17),
        (15, 19),
        (15, 31),
        (16, 17),
        (16, 20),
        (17, 18),
        (18, 19),
        (19, 23),
        (22, 23),
        (22, 25),
        (24, 25),
        (25, 26),
        (26, 29),
        (30, 31),
    ]
    check(len({i for e in proposed for i in edges[e]}) == 58)
    r = Counter(v for e in proposed for v in e)
    check(all(r[v] <= {5: 1, 6: 3, 7: 2}[len(row)] for v, row in enumerate(rows)))
    hist, word = optimum(rows, F, adj)
    check(sum(hist.values()) == 3150 and max(hist) == 28)
    # The ear has three pairwise adjacent neighbours. Continue the
    # actual child colouring, then check every parent adjacency.
    unused = set("0123") - {word[v] for v in parent["rings"][32]}
    check(len(unused) == 1)
    word += unused.pop()
    check(all(word[i] != word[j] for i, row in parent["rings"].items() for j in row))
    return sum(hist.values()), max(hist), word


if __name__ == "__main__":
    print("Signed fields, maximum pairs, recovered parent", one_ear())
