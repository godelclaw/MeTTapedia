"""Two opposing odd circuits and a way around them on spherical triangulations.

The first pair of transversals cannot be merged even with every
pentagon released. Change one actual two-colour component, then take
opposite decisions on two strings. The size of the intervening band
and the number of degree-seven vertices can grow together.
"""

from argparse import ArgumentParser

from double_return import component, proper, switch
from pentagon_relay import bundle
from port_surface import sphere
from readback import require


START = "1321320210320213103213030232032312101321203032010132121323000"
FINAL = "0201313012302020123023131230130320312302013120121230203203132"


def fixture(k):
    edges, g, fold = bundle(k)
    for i, j, a, b in [(15, 16, 6, 25)] + [
            (31+d, 41+d, 32+d, 40+d) for d in range(0, 18*k, 18)]:
        require(g[i] & g[j] == {a, b} and (a, b) not in edges, "flanks")
        edges.remove((i, j))
        edges.add((a, b))
    g = sphere(len(fold), edges)
    degree = list(map(len, g))
    require(degree.count(7) == 3 + 2*k and degree.count(9) == 1, "large vertices")
    require(degree.count(5) == 18 + 2*k and max(degree) == 9, "pentagons")
    require(all(degree[i] in (5, 6, 7, 9) for i in range(len(fold))), "degree range")
    for i, j in edges:
        if degree[i] == degree[j] and degree[i] in (5, 6):
            require(any(degree[t] != 5 for t in g[i] & g[j]), "twins or diamond")
    pairs = [(7, 16), (11, 12)] + [(i+18*k, i+1+18*k) for i in (49, 51, 53)]
    require(len({t for pair in pairs for t in pair}) == 10, "disjoint contacts")
    require(all((i, j) in edges and degree[i] == degree[j] == 5 for i, j in pairs),
            "five contacts")
    return edges, g, fold


def shade(g, bits, side):
    """Choose one binary shade on each complete component of a palette."""
    p = {}
    for i, bit in enumerate(bits):
        if i in p or side != bit:
            continue
        p[i] = 0
        queue = [i]
        for j in queue:
            for t in g[j]:
                if bits[t] == side:
                    if t not in p:
                        queue.append(t)
                        p[t] = 1-p[j]
                    require(p[t] != p[j], "unshaded edge")
    return p


def proposals(g, edges, left, marked):
    right = [b ^ (i in marked) for i, b in enumerate(left)]
    require(all(len(g[i]) == 5 for i in marked if left[i]), "gap degree")
    for i, j in edges:
        for f in (left, right):
            require(all(len({f[i], f[j], f[t]}) == 2 for t in g[i] & g[j]), "triangle")
        if i in marked and j in marked:
            require(left[i] != left[j], "changed edge")
    shade(g, left, 0)
    shade(g, right, 1)
    return right


def circuit(g, bits, ring, bit):
    require(len(ring) % 2 == 1 and len(set(ring)) == len(ring), "odd circuit")
    for j, i in enumerate(ring):
        require(ring[j-1] in g[i] and bits[i] == bit, "monochromatic circuit")


def force(g, fixed, steps, at):
    for a, b, c in steps:
        i, j, t = at(a), at(b), at(c)
        require(j in g[i] and t in g[i] & g[j], "forcing triangle")
        require(fixed[i] == fixed[j] and t not in fixed, "two fixed corners")
        fixed[t] = 1-fixed[i]


def blocked(g, first, second, at):
    """Hold only the common high-degree bits. No search for completions."""
    hub = 4
    require(len(g[hub]) == 6 and g[hub] & {12, at(60)} == {12, at(60)}, "two ends")
    for y in (12, at(60)):
        require({first[j] for j in g[hub] & g[y]} == {0, 1}, "unequal flanks")
    for bit, steps, ring in [
        (0, [(1, 8, 7), (3, 4, 60), (5, 6, 0), (8, 18, 9), (0, 1, 59)],
         [2, 9, 19, 28, 27, 17, 7, 6, 5, 60, 59]),
        (1, [(4, 13, 12)], [3, 10, 20, 21, 12]),
    ]:
        fixed = {i: v for i, v in enumerate(first) if len(g[i]) != 5 and i != hub}
        require(all(second[i] == v for i, v in fixed.items()), "pin")
        fixed[hub] = bit
        force(g, fixed, steps, at)
        circuit(g, fixed, list(map(at, ring)), 1-bit)


def one(k):
    edges, g, fold = fixture(k)

    def at(i):
        return i if i < 40 else i+18*k

    x, y = at(59), at(60)
    p = {i: int(START[j]) for i, j in enumerate(fold)}
    outside = edges - {(x, y)}
    proper(outside, p)
    require(p[x] == p[y] == 0, "fault")
    left = [int(p[i] in (0, 2)) for i in range(len(g))]
    right = proposals(g, edges, left, {4, 12, at(60)})
    blocked(g, left, right, at)

    take = component(outside, p, 1, 0)
    require(take == {0, 3, 6, 8, 9, 12, 16, 17, x, y}, "whole component")
    q = switch(p, 1, take)
    proper(outside, q)
    require(q[x] == q[y] == 1, "fault transported")
    # Keep the same partition {0,2} | {1,3}, naming the faulty half 1.
    left = [q[i] & 1 for i in range(len(g))]
    a, b = {15, 25}, {at(53), at(54)}
    right = proposals(g, edges, left, a | b)
    for i, j in [(15, 25), (at(53), at(54))]:
        require(g[i] & (a | b) == {j} and g[j] & (a | b) == {i}, "one gap per component")
        require(left[i] != left[j] and {left[t] for t in g[i] & g[j]} == {0, 1},
                "a whole pair must change together")
    require(len(g[25]) == 7, "overlap above six")

    # All pentagons alone still fail, even after this component change.
    fixed = {i: v for i, v in enumerate(left) if len(g[i]) != 5}
    force(g, fixed, [(1, 6, 0), (2, 3, 59), (5, 0, 60), (24, 25, 15)], at)
    circuit(g, fixed, list(map(at, [1, 59, 60, 4, 14, 15, 6])), 1)

    # The first circuit forces the first edge to turn. The second
    # circuit forces the second edge to stay.
    for turn_a in (False, True):
        for turn_b in (False, True):
            changed = (a if turn_a else set()) | (b if turn_b else set())
            bits = [right[i] if i in changed else v for i, v in enumerate(left)]
            if not turn_a:
                circuit(g, bits, list(map(at, [1, 59, 60, 4, 14, 15, 6])), 1)
            if turn_b:
                circuit(g, bits, list(map(at, [45, 54, 58, 56, 46])), 0)
            if turn_a and not turn_b:
                ink = {i: int(FINAL[j]) for i, j in enumerate(fold)}
                require(all(ink[i] >> 1 == v for i, v in enumerate(bits)), "joint solution")
                proper(edges, ink)
    print(len(g), "vertices,", 4+2*k, "above six, both obstructions and repair verified")


def branch(m):
    """An overlap of degree 2m with m branches and no competing ends."""
    n = 2*m
    require(n >= 6, "short antiprism")

    def a(i):
        return 2 + 2*(i % n)

    def b(i):
        return a(i)+1

    edges = {tuple(sorted(e)) for i in range(n) for e in (
        (0, a(i)), (1, b(i)), (a(i), a(i+1)), (b(i), b(i+1)), (a(i), b(i)), (a(i+1), b(i)))}
    g = sphere(2*n+2, edges)
    left = [0, 0] + [v for i in range(n) for v in (1-i%2, i%2)]
    marked = {0} | {v for i in range(0, n, 2) for v in (a(i), b(i))}
    right = proposals(g, edges, left, marked)
    require(len(g[0] & marked) == m, "branch degree")
    for i in range(0, n, 2):
        require(g[a(i)] & marked == {0, b(i)}, "middle gap")
        require({right[t] for t in g[0] & g[a(i)]} == {0}, "equal flanks")
    print("verified", m, "branches at one common overlap")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("repeats", nargs="*", type=int, default=[0, 1, 5])
    for number in parser.parse_args().repeats:
        one(number)
        branch(3 + number)
