"""Distance layers on the six stored rotations. No colouring search over vertices."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

from hinge_sphere import chart, validate
from paired import check, geometry
from refinement import refine


def distances(rows, seed):
    d = [-1] * len(rows)
    queue = list(seed)
    for u in queue:
        d[u] = 0
    for u in queue:
        for v in rows[u]:
            if d[v] < 0:
                queue.append(v)
                d[v] = d[u] + 1
    check(min(d) == 0)
    return d


def seeds(rows):
    """Emit each shortest path up to reversal. Pairs need not be adjacent."""
    for x in range(len(rows)):
        yield (x,)
    yield from combinations(range(len(rows)), 2)
    for x in range(len(rows)):
        dist = distances(rows, [x])
        work = [(x,)]
        for path in work:
            if len(path) >= 3 and x < path[-1]:
                yield path
            if len(path) < 5:
                work.extend(path + (y,) for y in rows[path[-1]] if dist[y] == len(path))


def mixed(rows, d):
    return not any(d[u] == d[v] == d[r[i-1]]
                   for u, r in enumerate(rows) for i, v in enumerate(r))


def components(rows, d):
    ids, q, odds = [-1] * len(rows), [0] * len(rows), []
    for u in range(len(rows)):
        if ids[u] != -1:
            continue
        queue = [u]
        ids[u] = len(odds)
        for v in queue:
            for w in rows[v]:
                if d[v] == d[w] and ids[w] < 0:
                    ids[w] = ids[v]
                    q[w] = 1 - q[v]
                    queue.append(w)
        odds.append(sum(len(rows[v]) % 2 for v in queue))
    return ids, q, odds


def profile(rows, seed):
    d = distances(rows, seed)
    if not mixed(rows, d):
        return None
    ids, q, odds = components(rows, d)
    balanced = all(n % 2 == 0 for n in odds)
    # Independent check of the geometric test against every horizontal edge.
    check(balanced == all(d[u] != d[v] or q[u] != q[v]
                          for u, row in enumerate(rows) for v in row))
    if balanced:
        return d, ids, q


def verify(rows, word):
    check(len(word) == len(rows) and set(word) <= set(range(4)))
    check(all(word[u] != word[v] for u, r in enumerate(rows) for v in r))


def coarsen(rows):
    """Propagate forced corners through opposite neighbours, then invert all links."""
    validate(rows)
    check(set(map(len, rows)) == {5, 6})
    old = [i for i, r in enumerate(rows) if len(r) == 5]
    for v in old:
        for m in rows[v]:
            check(len(rows[m]) == 6 and m not in old)
            w = rows[m][(rows[m].index(v)+3) % 6]
            if w not in old:
                old.append(w)
    index = {x: j for j, x in enumerate(sorted(old))}
    base = [[index[rows[m][(rows[m].index(v)+3) % 6]] for m in rows[v]] for v in index]
    validate(base)
    check(sum(map(len, base)) < sum(map(len, rows)))
    edges = [(i, j) for i, r in enumerate(base) for j in sorted(r) if i < j]
    pre = list(index)
    for i, j in edges:
        v = pre[i]
        pre.append(rows[v][base[i].index(j)])
    check(sorted(pre) == list(range(len(rows))))
    rebuilt, _ = refine(base, [0]*len(base))
    for u, row in enumerate(rebuilt):
        r = rows[pre[u]]
        k = r.index(pre[row[0]])
        check(r[k:] + r[:k] == [pre[x] for x in row])
    return base, pre


def ear(rows, word, seed):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "classical"))
    from check_five_six_joint_examples import add_ears, flip, native, native_frame
    from check_native_parity_routes import bent_fixture
    child, _ = flip(native(*bent_fixture()), 24, 20)
    check(rows == [child["rings"][i] for i in range(32)])
    parent = add_ears(child, 0, [(28, 24)])
    native_frame(parent, child, 0, 1)
    new = [parent["rings"][i] for i in range(33)]
    validate(new)
    check(set(new[32]) == {0, 28, 24})
    d = distances(rows, seed)
    check([d[v] for v in (0, 28, 24)] == [2, 3, 2])
    check(profile(new, seed)[0] == d + [3])
    apex = word[0] ^ word[28] ^ word[24]
    check(apex == word[28] ^ 1)
    verify(new, word + [apex])

    # The reverse height pattern forces a flat triangle at an unseeded apex.
    faces = list(child["triangles"])
    face = next(f for f in faces if sorted(d[v] for v in f) == [0, 1, 1])
    faces.remove(face)
    faces.extend((face[i], face[(i+1) % 3], 32) for i in range(3))
    from hinge_sphere import links
    bad = links(33, faces)
    check(distances(bad, seed) == d + [1] and not mixed(bad, d + [1]))


def candidates(rows, start, lift):
    d, ids, q = profile(rows, start)
    for flips in product(range(2), repeat=max(ids)+1):
        field = [2*(x % 2) + (y ^ flips[i]) for x, i, y in zip(d, ids, q, strict=True)]
        verify(rows, field)
        if lift:
            _, fine = refine(rows, field)
            yield [fine[i] for i in lift]
        else:
            yield field


def contact(rows):
    """The unique six joining two branches, with the half-turn forced by its link."""
    validate(rows)
    six = {u for u, r in enumerate(rows) if len(r) == 6}
    branch = {u for u in six if len(six.intersection(rows[u])) >= 3}
    pivot, = (u for u in six if len(branch.intersection(rows[u])) >= 2)
    image = {pivot: pivot}
    queue = [(pivot, rows[pivot][0], rows[pivot][3])]
    for u, a, b in queue:
        left, right = rows[u], rows[image[u]]
        check(len(left) == len(right))
        shift = right.index(b) - left.index(a)
        for i, v in enumerate(left):
            w = right[(i + shift) % len(right)]
            if v not in image:
                image[v] = w
                queue.append((v, u, image[u]))
            check(image[v] == w)
    check(len(image) == len(rows))
    check(all(image[w] == u and (w != u or len(rows[u]) % 2 == 0)
              for u, w in image.items()))
    d = distances(rows, [pivot])
    ids, _, odds = components(rows, d)
    check(mixed(rows, d) and len(odds) == len(set(d)))
    check(all(ids[v] == ids[image[v]] for v in image))
    return pivot, [d.count(i) for i in range(max(d)+1)], sorted(odds)


def solve(rows):
    """Geometry first. Return a complete colouring or reject this domain."""
    validate(rows)
    for seed in seeds(rows):
        if profile(rows, seed):
            return next(candidates(rows, seed, None))
    if set(map(len, rows)) != {5, 6}:
        return None
    try:
        base, back = coarsen(rows)
    except ValueError:
        return None
    small = solve(base)
    if small is None:
        return None
    _, lifted = refine(base, small)
    return [lifted[back.index(i)] for i in range(len(rows))]


def measure(entry, seed, sizes, lower):
    rows = entry["rows"]
    validate(rows)
    base, lift = rows, None
    counts = Counter(len(s) for s in seeds(rows) if profile(rows, s))
    if seed is None:
        check(not counts)
        base, back = coarsen(rows)
        lift = [back.index(i) for i in range(len(back))]
        check(sum(map(len, base)) == 240 and sum(map(len, rows)) == 960)
        seed = (12, 38)
    check(seed in seeds(base))
    d, ids, q = profile(base, seed)
    check([d.count(i) for i in range(max(d)+1)] == sizes)
    # Reverse all cyclic orders, change all vertex labels and recover the same domain.
    mirror = [[len(rows)-1-x for x in reversed(r)] for r in reversed(rows)]
    validate(mirror)
    check(chart(rows, mirror))
    for rotation in (rows, mirror):
        verify(rotation, solve(rotation))
    if len(rows) == 19:
        pivot, sizes19, odd = contact(rows)
        check((pivot, sizes19, odd) == (2, [1, 6, 8, 4], [0, 4, 4, 4]))
        check(contact(mirror) == (18-pivot, sizes19, odd))
    reflected = coarsen(mirror)[0] if lift else mirror
    perm, _ = chart(base, reflected)
    moved = tuple(perm[v] for v in seed)
    check(profile(reflected, moved) and (moved in seeds(reflected) or moved[::-1] in seeds(reflected)))
    faces, edges, _ = geometry(rows)
    pairs = [edges[tuple(e)] for e in entry["chosen"]]
    check(len({i for pair in pairs for i in pair}) == 2*len(pairs))
    tips = [tuple(set(faces[i]) ^ set(faces[j])) for i, j in pairs]

    def cost(word):
        verify(rows, word)
        return sum(word[x] != word[y] for x, y in tips)

    word = min(candidates(base, seed, lift), key=cost)
    if len(rows) == 32:
        ear(rows, word, seed)
    check(cost(word) >= lower)
    if len(rows) == 19:
        check(set(tips[2]) == {0, 7} and set(tips[11]) == {10, 18})
        check({(w[0] == w[7], w[10] == w[18]) for w in candidates(rows, seed, None)}
              == {(True, False), (False, True)})
        check(min(map(cost, candidates(rows, (2,), None))) == 8)
    return dict(seeds=dict(sorted(counts.items())), components=max(ids)+1,
                equal_turns=cost(word), unrestricted=lower)


def controls():
    # Odd bipyramid. The two isolated poles each have odd ambient degree.
    rows = [list(range(2, 7)), list(range(6, 1, -1))] + [
        [0, 2+(i-1)%5, 1, 2+(i+1)%5] for i in range(5)]
    validate(rows)
    d = distances(rows, (0, 1))
    check(mixed(rows, d) and components(rows, d)[2] == [1, 1, 0])
    check(not profile(rows, (0, 1)))
    check(not profile(rows, tuple(range(7))))


if __name__ == "__main__":
    controls()
    data = json.loads(Path(__file__).with_name("hinge_packings.json").read_text())
    for name, seed, sizes, lower in (
        ("turn19", (14, 15), [2, 6, 8, 3], 3),
        ("left20_22222222", (1, 5), [2, 8, 8, 2], 2),
        ("left20_33333333", (4, 12), [2, 8, 8, 2], 3),
        ("oneEar", (3, 17, 18, 9, 22), [5, 12, 11, 4], 4),
        ("refine42", (12, 38), [2, 12, 20, 8], 3),
        ("refine162", None, [2, 12, 20, 8], 6),
    ):
        print(name, measure(data[name], seed, sizes, lower))
