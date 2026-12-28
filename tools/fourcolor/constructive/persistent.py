"""On this particular exterior trace a change of opening is necessary."""

from shared_target import component, outline


def cylinder():
    # Three pentagonal rings. A forward and a backward cap close the cylinder.
    def v(row, i):
        return 1 + 5*row + i % 5

    faces = []
    for i in range(5):
        faces.append((0, v(0, i), v(0, i+1)))
        faces.append((16, v(2, i+1), v(2, i)))
        for j in (0, 1):
            a, b = v(j, i), v(j, i+1)
            c, d = v(j+1, i), v(j+1, i+1)
            faces.extend([(a, c, b), (b, c, d)])
    # Exchange the diagonal of the two faces at 6--7.
    faces.remove((2, 6, 7))
    faces.remove((6, 11, 7))
    faces.extend([(2, 6, 11), (2, 11, 7)])
    directed = [(x, y) for t in faces for x, y in zip(t, t[1:]+t[:1], strict=True)]
    assert len(set(directed)) == len(directed) and all((y, x) in directed for x, y in directed)
    edges = set.union(*(outline(t) for t in faces))
    vertices = set(range(17))
    assert len(vertices) - len(edges) + len(faces) == 2 and component(edges, 0) == vertices
    for i in vertices:
        link = {tuple(sorted(set(t)-{i})) for t in faces if i in t}
        rim = {j for x, j in directed if x == i}
        assert len(rim) >= 5 and component(link, min(rim)) == rim
        assert all(sum(x in e for e in link) == 2 for x in rim)
    return edges


def trace():
    edges = cylinder()
    rim = {y for x, y in edges if x == 0}
    assert rim == set(range(1, 6))
    opened = {e for e in edges if 0 not in e}
    fields = [tuple(map(int, row)) for row in (
        "01230231210030312", "01320221310020213", "02023111020323120",
        "03023111020323120", "23013112020313120")]
    # The punctured hub is ignored until the last field.
    for p in fields:
        assert all(p[x] != p[y] for x, y in opened)
    for p, q, d in zip(fields[:-1], fields[1:], [1, 3, 1, 3], strict=True):
        changed = {i for i in range(1, 17) if p[i] != q[i]}
        assert {p[i] ^ q[i] for i in changed} == {d}
        chains = {e for e in opened if p[e[0]] ^ p[e[1]] == d}
        assert all(component(chains, i) <= changed for i in changed)
    common = set(rim)
    for p, n in zip(fields[:-1], [3, 2, 1, 0], strict=True):
        assert len({p[i] for i in rim}) == 4
        legal = {i for i in rim if all(p[i] != p[j] for j in rim - {i})}
        common &= legal
        assert len(legal) == 3 and len(common) == n
        for i in rim:
            possible = any(all(c != p[j] for j in rim - {i}) for c in range(4))
            assert possible == (i in legal)
    q = fields[-1]
    assert all(q[x] != q[y] for x, y in edges)
    print("17 vertices, degree >= 5, shared positions 3, 2, 1, 0, target proper")


if __name__ == "__main__":
    trace()
