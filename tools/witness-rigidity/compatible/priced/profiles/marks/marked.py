"""Direct tests of marked and unmarked three-colour tables, with labelled colours."""

from itertools import combinations, product


def family(n):
    words = list(product(range(3), repeat=n))
    all_words = (1 << len(words)) - 1
    same = [
        [sum(1 << j for j, y in enumerate(words) if y[v] == c) for c in range(3)]
        for v in range(n)
    ]
    edges = list(combinations(range(n), 2))
    valid = [sum(1 << j for j, y in enumerate(words) if y[u] != y[v]) for u, v in edges]
    # The key records the sites with singleton lists.
    blocks = [[] for _ in range(1 << n)]
    for q in product(range(6), repeat=n):
        row = all_words
        key = 0
        for v, a in enumerate(q):
            if a < 3:
                row &= ~same[v][a]
            else:
                key |= 1 << v
                row &= same[v][a - 3]
        blocks[key].append(row)
    marks = [[key for key in range(1 << n) if key & ~a == 0] for a in range(1 << n)]
    return all_words, same, edges, valid, blocks, marks


def components(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    seen = set()
    for i in range(n):
        if i in seen:
            continue
        colour = {i: 0}
        todo = [i]
        bip = True
        while todo:
            u = todo.pop()
            for v in adj[u]:
                if v not in colour:
                    colour[v] = 1 - colour[u]
                    todo.append(v)
                elif colour[v] == colour[u]:
                    bip = False
        seen.update(colour)
        surplus = sum(len(adj[v]) for v in colour) // 2 - len(colour) + 1
        yield sum(1 << v for v in colour), surplus, bip


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def raw(mult, same, live):
    indices = [i for i, d in enumerate(mult) for _ in range(d)]
    out = set()
    for word in product(range(3), repeat=len(indices)):
        row = live
        for v, a in zip(indices, word, strict=True):
            row &= ~same[v][a]
        out.add(row)
    return out


def subsets(n):
    all_words, same, edges, valid, blocks, marks = family(n)
    total = positive = full = maximum = planted = isolated = examples = 0
    for g in range(1 << len(edges)):
        live = all_words
        graph = []
        for i, e in enumerate(edges):
            if g >> i & 1:
                live &= valid[i]
                graph.append(e)
        comp = list(components(n, graph))
        Z = live.bit_count()
        cells = [{v & live for v in b} for b in blocks]
        plain = 0 not in cells[0]
        for a, subs in enumerate(marks):
            m = a.bit_count()
            cap = 3**m * 2 ** (n - m)
            table = set().union(*(cells[b] for b in subs))
            if n <= 3:
                for d in (2, 3):
                    mult = tuple(d if a >> v & 1 else 1 for v in range(n))
                    got = raw(mult, same, live)
                    assert got - {0} == table - {0}
                    assert (0 in got) == (0 in table or 3 in mult)
                    examples += 1
            r = rank(table)
            d = len(table - {0})
            safe = all(
                not (a & t) or (k == 0 and (a & t).bit_count() == 1) for t, k, _ in comp
            )
            rich = safe and all(k <= 1 and bip for _, k, bip in comp)
            forest = safe and all(k == 0 for _, k, _ in comp)
            covered = all(t & a for t, _, _ in comp)
            assert (0 not in table) == (safe and plain)
            assert d <= 3**n * 2**m and (d == 3**n * 2**m) == rich
            assert r <= min(cap, Z) and (r == cap) == forest
            if covered:
                assert sum(row.bit_count() == 1 for row in table) == Z == r
                if forest:
                    assert d == 3**n * 2**m and Z == cap
            total += 1
            positive += 0 not in table
            full += rich
            maximum += forest
            planted += covered
            isolated += (
                sum(row.bit_count() == 1 for row in table) == Z
                and Z > 0
                and not covered
            )
    print(n, total, positive, full, maximum, planted, isolated, examples, flush=True)
    return total, positive, full, maximum, planted, isolated, examples


def uncovered():
    # Complete tripartite graph with two sites of each colour.
    words = list(product(range(3), repeat=6))
    live = [
        w
        for w in words
        if all(w[i] != w[j] for i, j in combinations(range(6), 2) if i // 2 != j // 2)
    ]
    assert len(live) == 6
    for y in live:
        x = tuple((a + 1 + i % 2) % 3 for i, a in enumerate(y))
        assert [z for z in live if all(a != b for a, b in zip(z, x, strict=True))] == [
            y
        ]


if __name__ == "__main__":
    print("sites tables live distinct full_rank covered uncovered_singletons raw")
    totals = [sum(col) for col in zip(*(subsets(n) for n in range(6)), strict=True)]
    print("total", *totals)
    uncovered()
