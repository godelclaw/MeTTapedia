"""Compile a fiber of a full read-once De Morgan formula.

Use the trees in read_once.py. A target is 0 or 1 for a constant,
or a nonempty frozenset of essential block names. A subcube is a
dict of pinned outside bits. Coefficients in a linear expansion are
integers. For one probability, use probability() directly.
"""
from dataclasses import dataclass
from math import prod

from read_once import leaves


@dataclass
class Boxes:
    cover: list
    signed: list

    @staticmethod
    def partition(boxes):
        return Boxes(boxes, [(1, box) for box in boxes])

    def times(self, other):
        return Boxes([u | v for u in self.cover for v in other.cover],
                     [(c*d, u | v) for c, u in self.signed for d, v in other.signed])

    def union(self, other, *, disjoint=False):
        terms = self.signed + other.signed
        if not disjoint:
            terms.extend((-c*d, u | v) for c, u in self.signed for d, v in other.signed)
        return Boxes(self.cover + other.cover, terms)

    def evaluate(self, biases):
        return sum(c * prod(biases[i] if b else 1-biases[i] for i, b in box.items())
                   for c, box in self.signed)


class Index:
    """Track constant availability and check reachability of all live codes."""

    def __init__(self, tree, block):
        names = leaves(tree)
        if len(set(names)) != len(names) or not set(block) <= set(names):
            raise ValueError("use distinct leaf names and a subset of them as block")
        self._parse(tree, frozenset(block))
        if len(self.can) != 2:
            raise ValueError("some constant is missing")

    def _parse(self, tree, block):
        if isinstance(tree, str):
            self.name = tree.removeprefix('~')
            self.sign = int(tree.startswith('~'))
            self.live = block & {self.name}
            self.can = set() if self.live else {0, 1}
            return
        self.op, x, y = tree
        if self.op not in (0, 1):
            raise ValueError("unknown gate")
        l, r = Index.__new__(Index), Index.__new__(Index)
        l._parse(x, block)
        r._parse(y, block)
        self.children = (l, r)
        a, e = self.op, 1-self.op
        if (l.live and e not in r.can) or (r.live and e not in l.can):
            raise ValueError("some live restriction is missing")
        self.live = l.live | r.live
        self.can = ({a} & (l.can | r.can)) | ({e} & l.can & r.can)

    def _check(self, target):
        if target not in (0, 1) and not (isinstance(target, frozenset)
                                         and target and target <= self.live):
            raise ValueError("use a constant or a nonempty frozenset of block names")

    def _split(self, target):
        e = 1-self.op
        if target == e:
            return e, e
        return tuple(target & child.live or e for child in self.children)

    def _exterior(self, b):
        """Short-circuit partition of an outside-only tree by output."""
        assert not self.live
        if hasattr(self, 'name'):
            return [{self.name: b ^ self.sign}]
        l, r = self.children
        pins = l._exterior(1-self.op)
        boxes = r._exterior(b)
        pairs = [u | v for u in pins for v in boxes]
        return pairs + l._exterior(b) if b == self.op else pairs

    def boxes(self, target):
        self._check(target)
        return self._boxes(target)

    def _boxes(self, target):
        if not self.live:
            return Boxes.partition(self._exterior(target))
        if target in (0, 1) and target not in self.can:
            return Boxes.partition([])
        if hasattr(self, 'name'):
            return Boxes.partition([{}])
        l, r = self.children
        if target != self.op:
            i, j = self._split(target)
            return l._boxes(i).times(r._boxes(j))
        if target not in l.can:
            return r._boxes(target)
        if target not in r.can:
            return l._boxes(target)
        if len(self.can) == 2:
            return l._boxes(target).union(r._boxes(target))
        # One child has no block leaves. Sort its two output cases
        # before expanding the other child on the neutral case only.
        if l.live:
            l, r = r, l
        rest = l._boxes(1-target).times(r._boxes(target))
        return l._boxes(target).union(rest, disjoint=True)

    def probability(self, target, biases):
        """One bottom-up pass, no covers or linear expansions required."""
        self._check(target)
        return self._probability(target, biases)

    def _probability(self, target, biases):
        if target in (0, 1) and target not in self.can:
            return 0
        if hasattr(self, 'name'):
            if self.live:
                return 1
            p = biases[self.name]
            return p if target ^ self.sign else 1-p
        l, r = self.children
        if target == self.op:
            x, y = l._probability(target, biases), r._probability(target, biases)
            return x + y - x*y
        i, j = self._split(target)
        return l._probability(i, biases)*r._probability(j, biases)
