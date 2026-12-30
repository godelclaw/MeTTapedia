"""Two twenty-turn returns and a choice of hidden correction."""

from loom import edge
from port_surface import sphere
from readback import require
from spin import parts, switch

EXAMPLES = [
    ("2 12 030 120 011", "002013230123020102120301213130301313232010232123202101323101301020102013"),
    ("2 12 111 300 111 111",
     "00201313013202022012021031031031303103202102102021021013031033103103202102102312321313213210"),
]
LIP = set(range(1, 6))


def polygon(code, n):
    rim = sorted(LIP)
    edges = {(0, i) for i in rim}
    for word in code.split()+[None]:
        edges.update(map(edge, rim, rim[1:]+rim[:1]))
        if word is None:
            break
        counts = list(map(int, word))*5
        require(len(counts) == len(rim), "one fan per inner site")
        outer = list(range(rim[-1]+1, rim[-1]+1+sum(counts)))
        k = -1
        for i, d in zip(rim, counts, strict=True):
            edges.update((i, outer[j % len(outer)]) for j in range(k, k+d+1))
            k += d
        rim = outer
    require(rim[-1] == n-2, "last ring")
    edges.update((i, n-1) for i in rim)
    return sphere(n, sorted(edges)), sorted(e for e in edges if e[0] != 0)


def rim(step):
    return [1+(3*step+i) % 5 for i in range(5)]


def values(p, adj, edges):
    n = len(p)
    sign = (n+sum(len(adj[i]-{0}) for i in range(1, n) if p[i] == 0)) % 2
    inv = (sum(x % 2 for x in p[1:])+sum(p[i] > p[j] for i, j in edges)) % 2
    return sign+2*inv


def closing(p, edges):
    """Test every actual switch for immediate completion at 0."""
    for d in (1, 2, 3):
        for component, _ in parts(p, edges, d):
            q = switch(p, component, d)
            left = set(range(4)) - set(q[1:6])
            if left:
                c = min(left)
                require(all(q[i] != q[j] for i, j in edges) and
                        all(q[i] != c for i in LIP), "full colouring")
                return (c, *q[1:])
    return None


def enclosed(adj, blocked, start):
    """Include the regions behind the component, seen from the gap."""
    todo = [start]
    active = set(range(1, len(adj))) - {start}
    for v in todo:
        for i in (adj[v] & active) - blocked:
            active.remove(i)
            todo.append(i)
    return active


def turn(p, adj, edges, step, other=False, extra=None):
    z = rim(step)
    require([p[i] for i in z] == [0, 2, 0, 1, 3], "port labels")
    pieces = list(parts(p, edges, 1))
    first = next(c for c, _ in pieces if z[0] in c)
    second = next(c for c, _ in pieces if z[2] in c)
    require(first & LIP == {z[0]} and second & LIP == {z[2], z[3]}, "two components")
    if extra is not None:
        chosen = first | extra
    elif other:
        low = {i for i in range(1, len(p)) if p[i] < 2}
        chosen = low ^ enclosed(adj, second, z[1])
    else:
        chosen = enclosed(adj, first, z[1])
    require(chosen & LIP == {z[0]}, "move only the first port")
    k = 0
    q = p
    for component, inside in pieces:
        if component & chosen:
            require(component <= chosen, "whole connected component")
            k += 1
            q = switch(q, component, 1)
            require(all(q[i] != q[j] for i, j in edges), "proper on the exterior")
            if not other:
                odd = (len(component)+len(inside)) % 2
                require(odd == (component != first or first == chosen), "correction parity")
    if not other:
        require(k <= 2, "at most one correction")
    # Keep the opened site fixed during normalization.
    return (0, *((c-1) % 4 for c in q[1:]))


def replay(example):
    code, colours = EXAMPLES[example]
    p = tuple(map(int, colours))
    adj, edges = polygon(code, len(p))
    expect = 20
    require(all(p[i] != p[j] for i, j in edges), "input colouring")
    states = []
    q = p
    for i in range(expect):
        require(q not in states and closing(q, edges) is None, "fresh and no immediate finish")
        require(values(q, adj, edges) == (values(p, adj, edges)+i) % 4, "inversion clock")
        states.append(q)
        q = turn(q, adj, edges, i, other=bool(example))
    require(q == p, "exact return")
    alternate = turn(p, adj, edges, 0, other=not example)
    require(closing(alternate, edges) is not None, "escape using the opposite component")
    print(len(p), "sites, period", expect, "opposite choice admits a finishing exchange")
    if not example:
        initial = states[1]
        choices = {}
        for c, e in parts(initial, edges, 1):
            if c.isdisjoint(LIP) and (len(c)+len(e)) % 2:
                target = turn(initial, adj, edges, 1, extra=c)
                choices[tuple(sorted(c))] = (target == states[2], closing(target, edges) is not None)
        require(choices == {(7, 8): (False, True), (37, 52): (True, False),
                            (40, 55, 66): (False, True), (43, 58): (False, True)}, "corrections")
        print("correction -> (return track, immediate finish)", choices)


if __name__ == "__main__":
    for index in range(len(EXAMPLES)):
        replay(index)
