"""An optimal joint partition for a conjunction of Tribes functions.

The number of groups in each factor is positive. All groups
have the same width m >= 2. See tribes.py for the word format.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import prod

from tribes import colors, cost, fib, lift, partition, times


def product_cost(m, sizes):
    if any(n <= 0 for n in sizes):
        raise ValueError("use positive group counts")
    even = sum(n % 2 == 0 for n in sizes)
    scale = prod(cost(m, n) if n % 2 else fib(m, n) for n in sizes)
    return scale * (4*m+1)**(even//2) * (m+1)**(even % 2)


@dataclass
class Triple:
    left: list
    right: list
    center: list
    with_left: list
    with_right: list

    def cross(self, other):
        return (times(self.left, other.with_left)
                + times(self.with_left, other.right)
                + times(self.right, other.with_right)
                + times(self.with_right, other.left)
                + times(self.center, other.center))

    def append(self, words):
        return Triple(*(times(w, words) for w in self.parts()))

    def parts(self):
        return self.left, self.right, self.center, self.with_left, self.with_right


def triple(n):
    if n < 2 or n % 2:
        raise ValueError("use a positive even number of groups")
    c = colors(n-1)
    return Triple(times(c.blue, ['-']),
                  times(c.red, ['-']) + times(c.not_blue, ['+']),
                  times(c.blue, ['+']), times(c.blue, ['*']),
                  times(c.red, ['*']) + times(c.not_red, ['+']))


def joint(sizes):
    """Keep groups in the supplied order, pairing consecutive even factors."""
    ready = ['']
    pending = None
    for s in sizes:
        if s <= 0:
            raise ValueError("use positive group counts")
        if s % 2:
            words = partition(s)
            if pending is None:
                ready = times(ready, words)
            else:
                pending = pending.append(words)
        elif pending is None:
            pending = triple(s)
        else:
            ready = times(ready, pending.cross(triple(s)))
            pending = None
    if pending is not None:
        ready = times(ready, pending.left + pending.with_right)
    return ready


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("sizes", type=int, nargs="+")
    parser.add_argument("--show", choices=("groups", "bits"))
    args = parser.parse_args()
    print(f"separate {prod(cost(args.m, s) for s in args.sizes)}")
    print(f"joint {product_cost(args.m, args.sizes)}")
    if args.show:
        words = joint(args.sizes)
        for word in (words if args.show == 'groups' else lift(args.m, words)):
            print(word)


if __name__ == '__main__':
    main()
