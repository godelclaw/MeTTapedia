"""Balance two cycle caps, weave their words and verify both triangles of every ring cell."""

from collections import Counter

import networkx as nx

from augment import check
from phase_zigzag import common, shift


def signs(tags, demand, start=0):
    """Suppress consecutive pairs. Each tag occurs evenly often."""
    if not tags:
        check(not any(demand.values()))
        return []
    x, y = tags[:2]
    want = dict(demand)
    rest = tags[2:]
    if x == y:
        a = start // 2
        b = a ^ want[x]
        want[x] = 0
        return [a, b] + signs(rest, want, start + 2 - 2*(a+b))
    want[x] ^= want.pop(y) ^ 1
    t = signs([x if i == y else i for i in rest], want, start)
    a = demand[x] ^ (sum(c for i, c in zip(rest, t, strict=True) if i == x) % 2)
    return [a, a ^ 1] + t


def cap(word, carry):
    """One rim with its wires. The colour numbers here are zero based."""
    k = len(word)
    g = nx.cycle_graph(k)
    end = carry
    for i, x in enumerate(word):
        check(x != carry)
        g.add_edge(i, k+i, colour=x)
        carry ^= x ^ 3
        g[i][(i+1) % k]["colour"] = carry
    check(end == carry)
    return g


def bank(g):
    k = len(g)//2
    for i in range(k):
        check({e["colour"] for e in g[i].values()} == {0, 1, 2})
    return tuple(g[i][k+i]["colour"] for i in range(k))


def level(caps):
    k = len(caps[0])//2
    paths = rounds = 0
    untouched = 2
    while True:
        a, b = [x for x in range(3) if x != untouched]
        pairs, sites, bits = [], {}, {}
        for j, g in enumerate(caps):
            h = nx.Graph((u, v) for u, v, t in g.edges(data="colour") if t in (a, b))
            word = bank(g)
            for s in nx.connected_components(h):
                ends = [(j, x-k) for x in s if x >= k]
                if not ends:
                    continue
                check(len(ends) == 2)
                for e in ends:
                    bits[e] = int(word[e[1]] == b) ^ j
                    sites[e] = len(pairs)
                pairs.append((g, h.subgraph(s).copy(), ends))
        order = sorted(sites, key=lambda p: (p[0], -p[1] if p[0] else p[1]))
        demand = {i: bits[x] ^ bits[y] for i, (_, _, (x, y)) in enumerate(pairs)}
        new = dict(zip(order, signs([sites[i] for i in order], demand), strict=True))
        for g, path, (x, y) in pairs:
            check((bits[x] ^ new[x]) == (bits[y] ^ new[y]))
            if bits[x] != new[x]:
                paths += 1
                for i, j in path.edges:
                    g[i][j]["colour"] ^= a ^ b
        left, right = map(bank, caps)
        check(Counter(left) == Counter(right))
        rounds += 1
        worst = [0]*3
        for word in (left, right):
            for d in range(3):
                score = 0
                for x in word:
                    score += 3*(x == d)-1
                    worst[d] = max(worst[d], abs(score))
        if max(worst) <= 9:
            return left, right, rounds, paths
        check(worst[untouched] > 9)
        untouched = a


def weave(l, r):
    k = len(l)
    cuts = [0]
    while k - cuts[max(0, len(cuts)-2)] > 54:
        cuts.append(cuts[-1]+18)
    cuts.append(k)
    mid, prev = (), Counter()
    for j, i in enumerate(cuts[1:]):
        new = Counter((l, r)[j % 2][:i])
        check(prev <= new)
        mid += tuple(sorted((new-prev).elements()))
        prev = new
    return mid, [[0]+cuts[s:-1:2]+[k] for s in (1, 2)]


def schedule(l, r, cuts):
    tasks = []
    for x, y in zip(cuts, cuts[1:]):
        check(19 <= y-x <= 54 or (x == 0 and y == 18))
        check(Counter(l[x:y]) == Counter(r[x:y]) and len(set(l[x:y])) == 3)
        w, moves = list(l[x:y]), []
        for i, t in enumerate(r[x:y]):
            for j in range(w.index(t, i), i, -1):
                w[j-1], w[j] = w[j], w[j-1]
                moves.append(x+j-1)
        check(tuple(w) == r[x:y])
        tasks.append(moves)
    for group in (tasks[:-1:2], tasks[1:-1:2], tasks[-1:]):
        for j in range(max(map(len, group), default=0)):
            yield [task[j] for task in group if j < len(task)]


def ring(w, carry, v):
    for x, c, y, d in zip(w, carry, v, shift(carry, 1), strict=True):
        t = 3 ^ x ^ c
        check({x, c, t} == {0, 1, 2} == {t, y, d})


def test(n):
    l = (0,)*(4*n+2) + (2,) + (1,)*(4*n) + (2,)
    q = (0, 0, 1, 1)*n
    r = q + (0, 2, 2, 0) + q
    caps = cap(l, 1), cap(r, 2)
    k = len(l)
    check(Counter(l) == Counter(r) and len(r) == k)
    check(l[:4*n].count(0) - r[:4*n].count(0) == 2*n)
    a, b, iterations, paths = level(caps)
    mid, (p, q) = weave(a, b)
    jobs = list(schedule(a, mid, p)) + list(schedule(mid, b, q))
    check(len(jobs) <= 8586)
    # Return the column labelling to the initial origin.
    moves = sum(map(len, jobs))
    active = len(jobs)
    parallel = max(map(len, jobs))
    check(parallel >= 2)
    jobs += [[] for _ in range(-active % k)]
    w = a
    prior = a
    for j, batch in enumerate(jobs):
        new = list(w)
        for i in batch:
            new[i], new[i+1] = new[i+1], new[i]
        v = tuple(new)
        u, c, d = common(w, v)
        back = tuple(3 ^ t ^ x for t, x in zip(d, v, strict=True))
        check(shift(w, j) == prior)
        ring(prior, shift(c, j), shift(u, j))
        prior = shift(v, j+1)
        ring(shift(u, j), shift(back, j), prior)
        w = v
    check(prior == bank(caps[1]) and a == bank(caps[0]))
    print(k, "ports per bank,", iterations, "rounds,", paths, "path exchanges,",
          moves, "swaps,", active, "active batches, peak", parallel,
          "simultaneous,", 2*len(jobs), "rings including padding")


if __name__ == "__main__":
    test(17)
    test(31)
