"""Periodic words for three interleaved paths.

Micromath checks the two-letter joins, names of the colours and the parity
constraints inside every repeat and tail. The lift to arbitrary lengths,
the edge recognition theorem and the grid lower bound are in Lean.
"""
from argparse import ArgumentParser
from pathlib import Path

import networkx as nx

from augment import check, geometry, short_separators
from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


# Base lengths, initial pairs, left repeat and tail, right repeat and tail.
# The exceptional right segment of length two cannot be extended in that row.
ROWS = (
    (0, 1, '01', '01', '0132', '', '0123', '0'),
    (0, 3, '02', '02', '0231', '', '0231', '023'),
    (1, 6, '01', '12', '0123', '0', '1203', '120320'),
    (5, 2, '03', '02', '0321', '03213', None, '02'),
    (1, 4, '01', '12', '0123', '0', '1203', '1203'),
    (2, 1, '03', '21', '0321', '03', '2103', '2'),
    (2, 3, '01', '20', '0123', '01', '2031', '203'),
    (3, 2, '01', '03', '0123', '012', '0312', '03'),
    (3, 4, '02', '10', '0231', '023', '1023', '1023'),
)
TURN = '1203'


def rotate(word):
    return ''.join(TURN[int(x)] for x in word)


def unfold(d, n):
    length = 2*d+1
    r = 2*n % length
    s = length-r
    choices = [(a, b, x, u, y, v) for a, b, _, _, x, u, y, v in ROWS
               if r >= a and (r-a) % 4 == 0 and s >= b and (s-b) % 4 == 0
               and (y or s == b)]
    check(len(choices) == 1)
    a, b, x, u, y, v = choices[0]
    word = x*((r-a)//4) + u + (y or '')*((s-b)//4) + v
    check(len(word) == length)
    full = word + rotate(word) + rotate(rotate(word))
    return {(j, i): int(full[(2*i+j*length) % len(full)]) for j in range(3)
            for i in range(n+1)}


def triangles(d, n):
    yield tuple((a, 0) for a in range(3))
    yield tuple((a, n) for a in range(3))
    for a in range(3):
        b = (a+1) % 3
        i = j = 0
        for bit in '0'*(d+1) + '10'*(n-d-1) + '1'*(d+1):
            if bit == '0':
                yield (a, i), (b, j), (a, i+1)
                i += 1
            else:
                yield (a, i), (b, j), (b, j+1)
                j += 1
        check(i == j == n)


def verify(d, n, deep):
    paint = unfold(d, n)
    g, dual, arcs = nx.Graph(), nx.Graph(), {}
    for i, face in enumerate(triangles(d, n)):
        check(len({paint[v] for v in face}) == 3)
        for u, v in zip(face, face[1:]+face[:1]):
            e = tuple(sorted((u, v)))
            g.add_edge(u, v)
            sides = arcs.setdefault(e, [])
            if sides:
                dual.add_edge(i, sides[0], rail=u[0] == v[0], ink=paint[u] ^ paint[v])
            sides.append(i)
    check(all(len(t) == 2 for t in arcs.values()))
    check(len(dual) == 6*n+2 and len(g) == 3*(n+1))
    check(all({e['ink'] for e in dual[i].values()} == {1, 2, 3} for i in dual))
    rails = [e for e in dual.edges() if dual.edges[e]['rail']]
    check(nx.is_matching(dual, rails) and len(rails) == 3*n)
    loose = nx.Graph(dual)
    loose.remove_edges_from(rails)
    check(nx.is_bipartite(loose) and {i for i in loose if loose.degree(i) == 3} == {0, 1})
    check(min(dict(g.degree).values()) == 5 and max(dict(g.degree).values()) == d+4)
    if deep:
        result = short_separators(dual, geometry(dual))
        check(result == {(5, (5, len(dual)-5)): 6*d})
        print(n, d, len(dual), 'cubic vertices, short cuts checked')


def records():
    for k, (r, s, a, b, x, u, y, v) in enumerate(ROWS):
        check((r+s) % 2 == 1 and len(u) == r and len(v) == s)
        for side, start, end, rep, tail in [(0, a, b, x, u), (1, b, rotate(a), y, v)]:
            for loop, word in enumerate((tail, rep)):
                if word is None:
                    continue
                check(not loop or len(word) == 4)
                yield (k, side, loop), (r % 2, int(b[0]), start, start if loop else end, word)


class Tile(Law):
    """The input chooses a table entry, a side, and a repeat or a tail."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        both, some, xor = self.both, self.any, self.xor
        side, loop = 6, 7
        rows = list(records())
        def all_of(t):
            return -some(-x for x in t)
        def select(k, v, t):
            return all_of([i+2 if k & (1 << i) else -(i+2) for i in range(4)]
                          + [side if v else -side, loop if t else -loop])
        selectors = [select(*stamp) for stamp, _ in rows]
        def bit(test):
            return some(z for z, (_, data) in zip(selectors, rows) if test(*data))
        def digit(read):
            return tuple(bit(lambda *row: (int(read(*row)) >> i) & 1) for i in range(2))
        def eq(x, y):
            return all_of(-xor(i, j) for i, j in zip(x, y))
        def turn(x):
            l, h = x
            return -xor(l, h), l
        odd = bit(lambda r, *_: r)
        pin = digit(lambda r, h, *_: h)
        a = [digit(lambda r, h, start, end, w: start[j]) for j in range(2)]
        b = [digit(lambda r, h, start, end, w: end[j]) for j in range(2)]
        text = [digit(lambda r, h, start, end, w: (w+end+'00000000')[j]) for j in range(8)]
        take = [bit(lambda r, h, start, end, w: i < len(w)) for i in range(6)]
        self.views = odd, pin, a, b, text, take
        wrong = [-eq(text[i], a[i]) for i in range(2)]
        wrong.extend([both(-side, some(a[0])), both(side, -eq(a[0], pin)), all_of(pin)])
        for i in range(7):
            last = both(take[i-1] if i else 1, -take[i] if i < 6 else 1)
            wrong.extend(both(last, -eq(text[i+j], b[j])) for j in range(2))
        if name == 'words':
            for i, active in enumerate(take):
                x, y, z = text[i:i+3]
                wrong.append(both(active, some([eq(x, y), eq(y, z), eq(x, z)])))
                same = odd if i % 2 else -odd
                one = both(x[0], -x[1])
                wrong.append(all_of([active, -side, same, eq(turn(x), pin)]))
                wrong.append(all_of([active, side, same, one]))
                wrong.append(all_of([active, side, eq(x, pin)] if i % 2 else [active, -side, one]))
        else:
            wrong.extend(both(loop, -eq(a[j], b[j])) for j in range(2))
            wrong.append(both(loop, some([-take[3], take[4]])))
        self.finish([some(selectors), some(wrong)])

    def inspect(self, val, bits):
        k = sum(bits[i] << i for i in range(4))
        key = k, bits[4], bits[5]
        if key not in dict(records()):
            return [False, self.n != "words" and bool(bits[5])]
        def read(x):
            return val[self.symbols[abs(x)]] ^ int(x < 0)
        def colour(x):
            return read(x[0]) + 2*read(x[1])
        def word(y):
            return ''.join(str(colour(x)) for x in y)
        odd, pin, a, b, text, take = self.views
        r, h, start, end, w = dict(records())[key]
        check((read(odd), colour(pin), word(a), word(b)) == (r, h, start, end))
        check(word(text) == (w+end).ljust(8, '0'))
        check([read(t) for t in take] == [i < len(w) for i in range(6)])
        return [True, False]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    for width in range(2, 7):
        verify(width, max(2*width+1, width*width), True)
    for width in range(2, 9):
        for height in range(2*width+1, 4*width+2):
            verify(width, height, False)

    def cases(terms):
        return [Tile(terms, name) for name in ('words', 'repeat')]

    def controls(proofs):
        # A request to identify the two different colours at the first join.
        p = proofs[0]
        a = p.views[2]
        bad = args.output / 'equal'
        bad.mkdir()
        (bad / 'challenge.umd').write_bytes(p.terms.dump(p.terms.conjoin(
            [p.sym(-p.xor(i, j)) for i, j in zip(*a)])))
        rejected(args.micromath, bad, args.output / 'all.ump')
        return p.sym(p.constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
