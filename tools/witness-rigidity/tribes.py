"""Exact subcube partitions for disjoint equal-width terms.

An event is the AND of m bits. A group word uses + for success,
- for failure and * for free. A bit word uses 1, 0 and *.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product


def fib(m, s):
    if m < 2 or s < 0:
        raise ValueError("use m >= 2 and s >= 0")
    x, y = 0, 1
    for _ in range(s):
        x, y = y, y+m*x
    return x


def cost(m, s):
    if s % 2:
        return fib(m, s) + 2*m*fib(m, s-1)
    return (m+1)*fib(m, s)


def times(xs, ys):
    """Concatenate on disjoint variables."""
    return [x+y for x in xs for y in ys]


@dataclass
class Colors:
    # Each list partitions the corresponding event.
    red: list
    not_red: list
    blue: list
    not_blue: list

    def swap(self):
        return Colors(self.blue, self.not_blue, self.red, self.not_red)

    def compose(self, right):
        """Take the first available color. Split each output four ways
        across a color and its complement, two boxes of groups per side.
        """
        a, b = self, right
        return Colors(times(a.red, b.not_red) + times(a.not_blue, b.red),
                      times(a.not_red, b.not_red) + times(a.blue, b.red),
                      times(a.blue, b.not_blue) + times(a.not_red, b.blue),
                      times(a.not_blue, b.not_blue) + times(a.red, b.blue))


def colors(s, split=lambda n: n//2):
    if s == 1:
        return Colors([], ['*'], ['+'], ['-'])
    k = split(s)
    if not 0 < k < s:
        raise ValueError("s must be positive and the split proper")
    l = colors(k, split)
    r = colors(s-k, split)
    return (l.swap() if (s-k) % 2 else l).compose(r)


def partition(s, split=lambda n: n//2):
    if s == 0:
        return []
    p = colors(s, split)
    return p.red + p.blue


def lift(m, group_words):
    """Iterate physical subcubes without storing the expanded partition."""
    if m < 2:
        raise ValueError("use m >= 2")
    options = {'+': ['1'*m], '*': ['*'*m],
               '-': ['1'*i + '0' + '*'*(m-i-1) for i in range(m)]}
    for word in group_words:
        for pieces in product(*(options[w] for w in word)):
            yield ''.join(pieces)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, help="group width in bits, at least two")
    parser.add_argument("s", type=int, help="number of groups")
    parser.add_argument("--show", choices=("groups", "bits"))
    args = parser.parse_args()
    print(cost(args.m, args.s))
    if args.show:
        words = partition(args.s)
        for word in (words if args.show == 'groups' else lift(args.m, words)):
            print(word)


if __name__ == '__main__':
    main()
