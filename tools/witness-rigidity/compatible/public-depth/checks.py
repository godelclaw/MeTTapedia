"""Direct inspection of the three-outcome games, using shared subtrees."""
import runpy
from functools import cache
from pathlib import Path

ops = runpy.run_path(str(Path(__file__).resolve().parents[1] / "interleaving" / "checks.py"))
nodes, node, wins, level, dual = (ops[k] for k in ("nodes", "node", "wins", "level", "reverse"))
ANY, ALL = ops["ANY"], ops["ALL"]
majority = sum(1 << x for x in range(8) if x.bit_count() >= 2)


@cache
def joint_equal(g, h):
    # The scheduler picks the component. A reveal has to work on every edge.
    a, left = nodes[g]
    b, right = nodes[h]
    if not (a or b):
        return left == right
    mode = {ANY: any, ALL: all}
    return bool((a and mode[a](joint_equal(i, h) for i in left)) or
                (b and mode[b](joint_equal(g, j) for j in right)))


def le(g, h):
    return joint_equal(dual(g), h)


@cache
def depth(g):
    mode, kids = nodes[g]
    return 0 if not mode else 1 + max(map(depth, kids))


@cache
def binary(g):
    mode, kids = nodes[g]
    if not mode:
        return g
    x = tuple(map(binary, kids))
    size = 1 << (len(x) - 1).bit_length()
    x += (x[0],) * (size - len(x))
    while len(x) > 1:
        x = tuple(node(mode, x[i:i+2]) for i in range(0, len(x), 2))
    return x[0]


def validate(games):
    n = len(games)
    bs = list(map(binary, games))
    for j, g in enumerate(games):
        assert wins(g) == majority == wins(bs[j])
        assert le(g, bs[j]) and le(bs[j], g)
        cap = node(ANY, games[:j] + games[j+1:])
        assert not le(g, cap)
        assert any(not le(node(ALL, games[i:i+2]), g) for i in range(0, n, 2))
    assert all(le(g, h) == (i == j)
               for i, g in enumerate(bs) for j, h in enumerate(bs))
    print("pairs", n // 2, "moves", max(map(depth, games)),
          "binary", max(map(depth, bs)), "equalities", n * n)
    joint_equal.cache_clear()


def expand(games):
    m = len(games) // 2
    return tuple(dual(node(ANY, tuple(games[2*i + ((w >> i) & 1)] for i in range(m))))
                 for w in range(1 << m))


if __name__ == "__main__":
    batch = tuple(node(ALL, (level(i+1, 0), level(6-i, 1))) for i in range(6))
    for _ in range(3):
        validate(batch)
        batch = expand(batch)
    validate(batch)
    # The syntactic count keeps multiplicity, including repeated choices.
    count = 3
    for d in range(10):
        assert count * 2 == 6**(2**d)
        count = 2 * count**2
