"""Controls for the ordered observation theorem and its slice hypothesis."""
from collections import Counter
from itertools import product

V = list(product(range(3), repeat=3))


def add(a, b):
    return tuple((x+y) % 3 for x, y in zip(a, b))


def subspaces():
    whole = frozenset(V)
    zero = frozenset({(0, 0, 0)})
    lines = {frozenset({(0, 0, 0), x, add(x, x)}) for x in V if any(x)}
    planes = {frozenset(add(x, y) for x in u for y in v)
              for u in lines for v in lines if u != v}
    return {zero, whole} | lines | planes


def ordered(x, y, z):
    # The last offset has degree four. It may depend on both earlier inputs.
    return (x+x*x) % 3, (y+x*y) % 3, (z+(x+y)*z+x*x*y*y) % 3


def product_xy(a, b):
    x, y = a
    u, v = b
    return x*u % 3, (2*(x*v+y*u)) % 3


def misplaced(x, y, z):
    # At the last step only the translated plane x=1 sees all three values.
    return (x+x*x) % 3, (1-x)*y % 3, (z if x == 1 else 0)


def main():
    a, b = (1, 0), (0, 1)
    assert product_xy(product_xy(a, a), b) != product_xy(a, product_xy(a, b))
    sizes = Counter()
    spaces = subspaces()
    assert len(spaces) == 28
    for s in spaces:
        for i in range(4):
            exposed = len({v[:i] for v in s})
            dim = (1, 3, 9, 27).index(exposed)
            seen = len({ordered(*v)[:i] for v in s})
            assert seen >= 2**dim
            sizes[(dim, seen)] += 1
    print("checked", sum(sizes.values()), "prefix and subspace pairs")
    print("whole image", len({ordered(*v) for v in V}))

    first = {misplaced(*v)[:2] for v in V}
    full = {misplaced(*v) for v in V}
    assert (len(first), len(full)) == (4, 6)
    print("translated plane", len(first), "then", len(full))


if __name__ == "__main__":
    main()
