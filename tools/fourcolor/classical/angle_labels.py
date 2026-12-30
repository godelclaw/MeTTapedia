"""An equality test for twelve large vertices.

Labels are read at directed edges. Each is the degree word at its
source, starting with the target. A 7 means any degree at least 7.
Enumerate local labels, never maps. Require every permitted edge to
close both triangles and every vertex to support all rotations. Two
applications of the same neighbourhood construction then suffice.
"""

import argparse
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path


def need(test, explanation):
    if not test:
        raise ValueError(explanation)


def rot(w, k):
    k %= len(w)
    return w[k:] + w[:k]


def reflection(w):
    return w[:1] + w[:0:-1]


# Prices in StraightAngleRate. The two outer letters are read at
# distance two in their respective cyclic orders.
def price(w):
    b = w[0]
    l, a, c, r = w[-2], w[-1], w[1], w[2]
    first, last = sorted((a, c))
    if len(w) == 5:
        if b == '5':
            return 0
        if b == '7':
            if w.count('7') == 1 or a == c == '5':
                return 20
            return 15 if first != last == '7' else 10
        if '7' not in w:
            return 8
        if a == c == '7' and l == r == '5':
            return 20
        return 10 if last == '7' or l == a == '5' or c == r == '5' else 5
    if b == '5':
        if last < '7':
            return -8 if a == c == '6' and '5' not in l+r else -5
        if first == '7' and '7' not in l+r:
            return -20
        return -15 if a+l == '67' or c+r == '67' else -10
    if b == '6':
        if (l+a+c == '756' and r != '5') or (a+c+r == '657' and l != '5'):
            return -5
        return 0
    return {'55': 20, '56': 15, '57': 5}.get(first + last, 10)


def delta(d, sector, hat):
    if hat != '7':
        return 0
    if d == 5:
        return {'5667': -5, '5767': 10, '7665': 5, '7675': -10}.get(sector, 0)
    return {'5566': -5, '6655': 5}.get(sector, 0)


def send(w, u):
    return (price(w) + delta(len(w), w[-1:] + w[:3], u[-2])
            - delta(len(w), w[-2:] + w[:2], u[2]))


def peak(w):
    b = w[0]
    l, a, c, r = w[-2], w[-1], w[1], w[2]
    if b == '7':
        return 0
    if b == '6':
        return {'55': 20, '56': 15, '57': 5}.get(''.join(sorted((a, c))), 10)
    if a == c == '7':
        return 10
    if '7' in a+c:
        return 15
    forced = len(w) == 7 and '5' in l+r
    if not forced or a == c == '5' or l+a+c == '765' or a+c+r == '567':
        return 20
    return 10


@cache
def slack(w):
    return sum(peak(rot(w, i)) for i in range(len(w))) - 40 * (len(w) - 5)


def admissible(w):
    d = len(w)
    k = w.count('7')
    both = w + w
    if d <= 6:
        if '5' in w and not k or '575' in both and k < 2 or '555' in both:
            return False
        if d == 5 and '565' in both:
            return False
        if d == 6 and any(s in both for s in ('5565', '5655', '5665')):
            return False
        return sum(price(rot(w, i)) for i in range(d)) == 40 * (6 - d)
    if d + k > 10 or k > 2:
        return False
    if d == 7:
        return not any(s in both for s in ('5555', '5565', '5655')) and slack(w) >= 0
    return slack(w) == 0


def compatible(w, u):
    """The flanks and the tags of both endpoints have already been matched."""
    if len(w) < len(u):
        w, u = u, w
    if len(u) >= 7:
        return True
    if len(w) <= 6:
        if len(u) == 5 and len(w) == 6 and '7' not in u and '5' in w[-2] + w[2]:
            return False
        return send(w, u) + send(u, w) == 0
    if len(w) == 7 and len(u) == 5 and '5' in w[2] + w[-2] and u.count('7') == 1:
        return False
    return slack(w) > 0 or send(u, w) == peak(w)


def initial():
    slots = defaultdict(set)
    for d in range(5, 11):
        for letters in product('567' if d < 10 else '56', repeat=d):
            w = ''.join(letters)
            if admissible(w):
                slots[str(min(7, d)), w[0], w[-1], w[1]].add(w)
    return {w: {u for u in slots.get((b, a, r, l), ()) if compatible(w, u)}
            for (a, b, l, r), words in slots.items() for w in words}


class Links:
    """A label, cyclic rotation, reflection, and a relation across each edge."""

    def __init__(self, pairs, step, back, word):
        self.step, self.back, self.word = step, back, word
        self.rim = {x: tuple(step(x, i) for i in range(len(word(x)))) for x in pairs}
        for x, ys in pairs.items():
            n = len(self.rim[x])
            need(self.step(x, n) == x, "wrong period")
            need(all(self.rim[z] == rot(self.rim[x], i)
                     for i, z in enumerate(self.rim[x])), "incomplete rotations")
            need(self.rim[x][0] == x and self.step(x, -1) == self.rim[x][-1], "rotation")
            need(all(x in pairs[y] for y in ys), "edge reversal")
            need({back(y) for y in ys} == pairs[back(x)], "reflection")
        self.pairs = self.reduce(pairs)

    def reduce(self, pairs):
        """For an edge xy with next neighbour z at x, xz and yz have
        the same head. At z the directions zx and zy are consecutive.
        Use this requirement on both sides, then require a full rim.
        """
        r = self.step
        self.rounds = 0
        while True:
            def face(x, y, i):
                return any(r(z, i) in pairs[r(y, -i)] for z in pairs[r(x, i)])
            cand = {x: {y for y in ys if face(x, y, 1) and face(x, y, -1)}
                    for x, ys in pairs.items()}
            keep = {x for x in cand if all(cand[z] for z in self.rim[x])}
            smaller = {x: cand[x] & keep for x in keep}
            if smaller == pairs:
                return smaller
            pairs = smaller
            self.rounds += 1

    def orbit(self, x):
        return set(self.rim[x]) | set(self.rim[self.back(x)])

    def representatives(self, xs):
        return sorted({min(self.orbit(x)) for x in xs})

    def components(self):
        unseen = set(self.pairs)
        while unseen:
            stack = [min(unseen)]
            found = set()
            while stack:
                x = stack.pop()
                if x not in found:
                    ring = self.orbit(x)
                    found.update(ring)
                    for y in ring:
                        stack.extend(self.pairs[y] - found)
            unseen -= found
            yield found

    def rings(self, x):
        """An actual occurrence supplies one tuple of joint choices."""
        r = self.step

        def extend(t):
            if len(t) == len(self.rim[x]):
                if r(t[0], 1) in self.pairs[r(t[-1], -1)]:
                    yield t
                return
            for z in self.pairs[self.rim[x][len(t)]]:
                if not t or r(z, 1) in self.pairs[r(t[-1], -1)]:
                    yield from extend(t + (z,))
        return extend(())

    def expand(self):
        """Retain the complete neighbourhood. Two new labels must agree
        on both endpoints and on each of their two common corners.
        """
        step, back = self.step, self.back
        labels = {(x, row) for x in self.pairs for row in self.rings(x)}
        keys = sorted(labels)
        index = {x: i for i, x in enumerate(keys)}
        by_edge = defaultdict(set)
        for i, (x, row) in enumerate(keys):
            by_edge[x, row[0], step(row[-1], -1), step(row[1], 1)].add(i)
        pairs = {i: by_edge[row[0], x, row[1], row[-1]]
                 for i, (x, row) in enumerate(keys)}

        def turn(i, k):
            x, row = keys[i]
            return index[step(x, k), rot(row, k)]

        def mirror(i):
            x, row = keys[i]
            return index[back(x), tuple(map(back, reflection(row)))]
        return Links(pairs, turn, mirror, lambda i: self.word(keys[i][0]))


def subcubic(w):
    return (len(w) >= 7 and '7' not in w or
            len(w) <= 6 and len(w) - w.count('7') <= 3)


def tiles(w):
    if len(w) == 5:
        return w.count('5') == 2 and '55' in w + w
    return all('5' in w[i-1] + w[i] for i in range(len(w)))


def valid(bits):
    direction, level = 1, 0
    for bit in bits:
        level += direction
        if bit:
            direction *= -1
    return direction == 1 and level % 3 == 0


def marking(links, component):
    """Opposite darts get one unknown. Search the small resulting
    system, then independently check every admitted dart and full fan.
    """
    classes = {}
    for x in sorted(component):
        if x in classes:
            continue
        queue = [x]
        while queue:
            y = queue.pop()
            if y not in classes:
                classes[y] = x
                queue.extend(links.pairs[y])
                queue.append(links.back(y))
    choices = {}
    for x in links.representatives(component):
        ids = [classes[y] for y in links.rim[x]]
        possible = []
        for bits in product((0, 1), repeat=len(ids)):
            p = dict(zip(ids, bits, strict=True))
            if [p[y] for y in ids] == list(bits) and valid(bits):
                possible.append(p)
        choices[x] = possible

    def solve(options):
        if not options:
            return {}
        x = min(options, key=lambda a: len(options[a]))
        for assignment in options[x]:
            reduced = {y: [q for q in rows if all(q.get(e, b) == b for e, b in assignment.items())]
                       for y, rows in options.items() if y != x}
            result = solve(reduced)
            if result is not None:
                return {**result, **assignment}
        return None

    found = solve(choices)
    need(found is not None, "no common bit assignment")
    bits = {x: found[classes[x]] for x in component}
    for x in component:
        need(all(bits[x] == bits[y] for y in links.pairs[x]), "boundary conflict")
        need(valid(bits[y] for y in links.rim[x]), "fan not closed")
        need(valid(bits[links.step(x, -i)] for i in range(len(links.word(x)))),
             "reverse traversal")
    return bits


def read_words(path):
    out = {}
    for line in path.read_text().splitlines():
        x, *ys = line.split()
        need(x not in out and len(ys) == len(set(ys)), "duplicate label or pair")
        out[x] = set(ys)
    return out


def audit(words):
    pairs = initial()
    if words is not None:
        need(pairs == read_words(words), "initial relation differs from Lean")
    print("initial", len(pairs), "opposite pairs", sum(map(len, pairs.values())))
    step = Links(pairs, rot, reflection, lambda x: x)
    for i in range(3):
        if i:
            step = step.expand()
        print(i, "rounds", step.rounds, "directed labels", len(step.pairs), "opposite pairs",
              sum(map(len, step.pairs.values())))
    coverage = set()
    for side in step.components():
        need(side.isdisjoint(coverage), "overlapping groups")
        coverage.update(side)
        for x in side:
            need(set(step.rim[x]) <= side and step.pairs[x] <= side, "repair changes")
        if all(subcubic(step.word(x)) for x in side):
            kind = "subcubic"
        elif all(tiles(step.word(x)) for x in side):
            kind = "tiles"
        else:
            marking(step, side)
            kind = "edge bits"
        print(len(side), "directed labels,", len(step.representatives(side)), "fans,", kind)
    need(coverage == set(step.pairs), "missing repair")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="output of AngleWords.lean")
    audit(parser.parse_args().lean)
