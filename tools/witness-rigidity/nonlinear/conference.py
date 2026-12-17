"""Recompute the finite matrix certificate for the twelve-point example."""
from endpoint import eliminate, evaluate, CONFERENCE, MODULES


def companion(h):
    h = [[t % 3 for t in row] for row in h]
    # Solve H^t R = I. Since H^t H = 0, C = R + H R^t R satisfies
    # H^t C = I and C^t C = 0 over the ternary field. Check directly.
    a = [list(row) + [int(i == j) for j in range(6)] for i, row in enumerate(zip(*h))]
    piv = eliminate(a, 12)
    assert len(piv) == 6
    r = [[0] * 6 for _ in range(12)]
    for i, row in zip(piv, a):
        r[i] = row[12:]
    def dot(u, v):
        return sum(x*y for x, y in zip(u, v)) % 3
    assert all(dot(x, y) == 0 for x in zip(*h) for y in zip(*h))
    b = [[dot(x, y) for y in zip(*r)] for x in zip(*r)]
    c = [[(dot(x, y)+z) % 3 for y, z in zip(b, w)] for x, w in zip(h, r)]
    assert all((dot(h[i], c[j])+dot(c[i], h[j])) % 3 == int(i == j)
               for i in range(12) for j in range(12))
    return c


def certificate():
    points = [(0xeef17b41cd51061 >> (5*i)) % 32 for i in range(12)]
    h = [[(x >> j) & 1 for j in range(5)] + [1] for x in points]
    c = companion(h)
    return sum(x << (2*(6*i+j)) for i, row in enumerate(c) for j, x in enumerate(row))


def signed():
    points = [x for x in range(32) if evaluate(CONFERENCE, x)]
    h = [[(-1)**(x >> j & 1) for j in range(6)] for x in points]
    c = companion(h)
    rows = {x: row for x, row in zip(points, c)}
    rows.update({63-x: [(-v) % 3 for v in row] for x, row in zip(points, c)})
    return sum(x << (2*(6*i+j)) for i, row in rows.items() for j, x in enumerate(row))


if __name__ == '__main__':
    for file, value in [('DecoderConference', certificate()), ('DecoderSection', signed())]:
        assert hex(value) in (MODULES / (file+'.lean')).read_text()
        print(file, 'matrix verified')
