"""Straight returns and the limit of fixed exterior colours in triangulated spheres."""

from collections import Counter, defaultdict


def check(ok, claim):
    if not ok:
        raise ValueError(claim)


def edges(row):
    return zip(row, row[1:] + row[:1])


def caps(n, depths, straight):
    """Build the strip and fill two polygons by rings and a final cone."""
    faces = []
    a, b, z = 'a', 'b', 'z'
    c = [a] + [f't{i}' for i in range(1, n+1)] + [b]
    u, v = [[f'{p}{i}' for i in range(n+1)] for p in 'uv']
    for rail in (u, v):
        for i in range(n+1):
            faces.append((c[i], c[i+1], rail[i]))
        for i in range(1, n+1):
            faces.append((c[i], rail[i-1], rail[i]))
    faces += [(a, b, u[0]), (a, v[0], z), (a, z, b)]
    if straight:
        faces += [(b, u[0], u[-1]), (b, z, v[-1])]
        holes = [u, [z] + v]
    else:
        holes = [u + [b], [z] + v + [b]]
    for side, (outer, depth) in enumerate(zip(holes, depths, strict=True)):
        for layer in range(depth):
            inner = [f'{side}.{layer}.{j}' for j in range(len(outer))]
            for i, x in enumerate(inner):
                faces += [(outer[i-1], outer[i], x), (x, inner[i-1], outer[i-1])]
            outer = inner
        faces.extend((x, y, f'pole{side}') for x, y in edges(outer))
    return c, faces


def connected(g, allowed):
    todo = [min(allowed)]
    seen = set()
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend((g[x] & allowed) - seen)
    return seen == allowed


def sphere(faces):
    """Check the triangulation, links and all induced cycles up to length five."""
    g = defaultdict(set)
    counts = Counter()
    cells = {frozenset(f) for f in faces}
    check(len(cells) == len(faces), 'duplicate triangle')
    for f in faces:
        for i, j in edges(f):
            check(i != j, 'loop')
            g[i].add(j)
            g[j].add(i)
            counts[frozenset((i, j))] += 1
    check(set(counts.values()) == {2}, 'edge incidence')
    check(len(g) - len(counts) + len(faces) == 2 and connected(g, set(g)), 'Euler sphere')
    for v, rim in g.items():
        check(len(rim) >= 5 and connected(g, rim), 'link')
        for x in rim:
            check(len(g[x] & rim) == 2, 'link is an induced cycle')
            check(all(frozenset((v, x, y)) in cells for y in g[x] & rim), 'facial triangles')

    def visit(path):
        start, end = path[0], path[-1]
        if len(path) >= 3 and end in g[start]:
            if len(path) > 3:
                centres = set.intersection(*(g[t] for t in path))
                check(len(path) == 5 and any(len(g[y]) == 5 for y in centres), 'short hole')
            return
        if len(path) < 5:
            for t in g[end]:
                if t > start and t not in path and g[t].isdisjoint(path[1:-1]):
                    visit(path + [t])

    for v in g:
        visit([v])
    return g


def cells(g, c, straight):
    """Pair the triangle tips on each forward edge with its starting vertex."""
    n = len(c) - 2
    check(n >= 4 and len(set(c)) == len(c), 'length')
    check(len(g[c[0]]) == 5, 'initial degree')
    for i, x in enumerate(c):
        check(g[x] & set(c) == {c[i-1], c[(i+1) % len(c)]}, 'induced cycle')
        if 0 < i <= n or (i == n+1 and straight):
            check(len(g[x]) == 6 and g[c[i-1]] & g[c[(i+1) % len(c)]] == {x}, 'straight')
        for j in range(i+3, min(len(c), i+n)):
            check(not g[x] & g[c[j]], 'shortcut')
    return [{x} | (g[x] & g[y]) for x, y in zip(c, c[1:])]


def paint(g, pins):
    """One deterministic small quotient witness. No original-map search."""
    q = dict(pins)

    def go():
        if len(q) == len(g):
            return True

        def used(t):
            return {q[y] for y in g[t] if y in q}

        x = max(g.keys() - q.keys(), key=lambda t: (len(used(t)), len(g[t]), t))
        ban = used(x)
        for j in range(4):
            if j not in ban:
                q[x] = j
                if go():
                    return True
                del q[x]
        return False

    check(go(), 'quotient colouring')
    return q


def run(n, depths, straight=False, blocked=False):
    """In the last example the endpoint turns and the odd return hypothesis fails."""
    c, faces = caps(n, depths, straight)
    g = sphere(faces)
    stations, b = c[:-1], c[-1]
    collapse = {x: x for x in g}
    groups = cells(g, c, straight)
    for x, group in zip(stations, groups, strict=True):
        check(len(group) == 3 and connected(g, group) and connected(g, set(g) - group), 'disk')
        check(all(collapse[t] == t and (t == x or t not in c) for t in group), 'disjoint')
        for t in group:
            collapse[t] = x
    h = defaultdict(set)
    loss = 0
    for v in g:
        for w in g[v]:
            if collapse[v] == collapse[w]:
                loss += 1
            else:
                h[collapse[v]].add(collapse[w])
    check(loss == 4*(n+1), 'dart descent')
    check(len(g) - len(h) == 2*(n+1), 'vertex count')
    pins = {}
    if blocked:
        pins = {v: i%2 for i, v in enumerate(stations)}
        pins.update(b=2, z=1)
    witness = paint(h, pins)
    check(all(witness[i] != witness[j] for i in h for j in h[i]), 'proper quotient')

    def restore(q):
        # One prefix per possible last colour suffices for the next step.
        old = {v:q[collapse[v]] for v in g}
        x = [old[v] for v in stations]
        free = set(range(4)) - {old[t] for t in g[c[0]] if t not in stations}
        endings = {j: [j] for j in sorted(free)}
        for s, t in zip(x, x[1:]):
            endings = {a: path+[a] for k, path in endings.items()
                       for a in range(4) if a not in (s, t, k)}
        if not set(endings) - {old[b]}:
            return None
        path = endings[min(set(endings) - {old[b]})]
        result = old | dict(zip(stations, path, strict=True))
        check(all(result[i] != result[j] for i in g for j in g[i]), 'proper source')
        return ''.join(map(str, path))

    if blocked:
        check(restore(witness) is None, 'all restorations of this assignment fail')
        check(witness['t2'] == 0, 'switch starts at zero')
        queue, component = ['t2'], set()
        while queue:
            t = queue.pop()
            if t not in component and witness[t] in (0, 2):
                component.add(t)
                queue.extend(h[t])
        check(len(component) == 3, 'three-vertex exchange')
        check(component.isdisjoint({'a', 'b', 'z'}), 'back triangle fixed')
        witness = {t: j ^ 2 if t in component else j for t, j in witness.items()}
        check(all(witness[i] != witness[j] for i in h for j in h[i]), 'proper switch')
        print('stalled row, switched 0 and 2 at', sorted(component))

    row = restore(witness)
    check(row is not None, 'complete row')
    print(n, 'stations after the five, vertices', len(g), 'to', len(h),
          'darts removed', loss, 'last degree', len(g[b]), 'row', row)


if __name__ == '__main__':
    run(4, (1, 2))
    run(9, (2, 1), straight=True)
    run(5, (1, 1), blocked=True)
