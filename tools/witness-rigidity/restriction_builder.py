"""Construct a read-once formula meeting two prescribed Hamming budgets.

P bounds the number of ones needed for each restriction, Q the number
of zeros. Witnesses may differ. For a layer k use P=k and Q=n-k.
For every layer i through j separately use P=i and Q=n-j.
"""
import argparse
from itertools import count

from read_once import show


def feasible(c, n, p, q):
    if c < 3 or min(n, p, q) < 0:
        raise ValueError("use c >= 3 and nonnegative n, P, Q")
    small = min(p, q)
    return (n >= c + 1 and 2 * small >= c and n + small >= 2*c
            and n + p + q + small >= 4*c and n + 2*(p + q) >= 5*c)


def balanced(op, trees):
    while len(trees) > 1:
        layer = [(op, trees[i], trees[i+1]) for i in range(0, len(trees)-1, 2)]
        if len(trees) % 2:
            layer.append(trees[-1])
        trees = layer
    return trees[0]


def build(c, n, p, q):
    """Output a signed binary tree or None. Size and construction time are O(c+n)
    in the word model, before formatting the fresh variable names.
    """
    if not feasible(c, n, p, q):
        return None
    flip = p > q
    if flip:
        p, q = q, p

    inside = count()
    outside = count()

    def x():
        return f"x{next(inside)}"

    def a(negative=False):
        return ("~" if negative != flip else "") + f"a{next(outside)}"

    def mixed(op, extra):
        # Extend a mixed-sign gate only on its negative side.
        return op, a(), balanced(1-op, [a(True) for _ in range(extra+1)])

    def pair(size, extra=0):
        if size == 3:
            assert not extra
            guard = a()
        else:
            guard = mixed(0, extra)
        left = mixed(1, 0) if size == 6 else a(True)
        right = mixed(1, 0) if size == 6 else a(True)
        return 1, guard, (1, (0, left, x()), (0, right, x()))

    def triple():
        if n == 4:
            guard = a(p == 2)
        else:
            guard = mixed(1, n - (7 if q == 2 else 5))
        left = mixed(0, 0) if q == 2 else a()
        right = mixed(0, 0) if q == 2 else a()
        return 1, (0, a(), x()), (0, guard, (0, (1, left, x()), (1, right, x())))

    parts = []
    while c > 3 and 2*p > c:
        parts.append((1, a(), x()))
        c, n, p, q = c-1, n-1, p-1, q-1
    while c > 4:
        size, price = (3, 3) if n < 2*c else (4, 2) if n < 3*c else (6, 1)
        parts.append(pair(size))
        c, n, p, q = c-2, n-size, p-1, q-price
    if c == 3:
        parts.append(triple())
    else:
        assert c == 4 and p == 2 and n >= 6
        left, right = ((3, 3) if n == 6 else (3, 4) if n == 7 else (4, 4) if n < 10
                       else (4, 6) if n < 12 else (6, 6))
        parts.extend([pair(left), pair(right, n-left-right)])
    return balanced(0, parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("c", "n", "P", "Q"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    tree = build(args.c, args.n, args.P, args.Q)
    print("infeasible" if tree is None else show(tree))


if __name__ == "__main__":
    main()
