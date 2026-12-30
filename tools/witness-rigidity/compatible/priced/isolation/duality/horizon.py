"""Test the sparse-pair reduction by enumerating directed cycles and policies."""

from fractions import Fraction
from itertools import permutations, product
from math import gcd


def cycles(n):
    for k in range(2, n+1):
        for nodes in permutations(range(n), k):
            if nodes[0] == min(nodes):
                yield frozenset(zip(nodes, nodes[1:] + nodes[:1]))


def departures(a, b):
    return {i for i, _ in a-b} & {i for i, _ in b-a}


def policies(n):
    count = 0
    for a, b in permutations(cycles(n), 2):
        branches = sorted(departures(a, b))
        if len(branches) < 2:
            continue
        x, y = branches[:2]
        moves = dict(a)
        moves.update(dict(b))
        moves[y] = dict(a)[y]
        assert moves[x] == dict(b)[x]
        seen = []
        u = min(moves)
        while u not in seen:
            seen.append(u)
            u = moves[u]
        e = {(v, moves[v]) for v in seen[seen.index(u):]}
        assert (e | b) < (a | b) and (a | e) < (a | b)
        count += 1
    print(n, "ordered cycle pairs with at least two departures", count)


def analyze(n):
    edges = list(permutations(range(n), 2))
    universe = list(cycles(n))
    tested = singles = mixed = witness = 0
    # All directed graphs on four sites. Four deterministic assignments
    # per graph, with repeated weights and both zeros and large gaps.
    for mask in range(1 << len(edges)):
        allowed = {e for j, e in enumerate(edges) if (mask >> j) & 1}
        valid = [a for a in universe if a <= allowed]
        for h in (1, 2, 5, 11):
            tested += 1
            c = {e: ((mask + 5*j*j + 2*j) % (2*h+1))-h for j, e in enumerate(edges)}
            # A small tilt exposes critical cycles without making the
            # individual tests fail on most graphs.
            p = {e: 100*c[e]+((mask + j*j + 7*j) % 5)-2 for j, e in enumerate(edges)}
            v = {a: sum(c[e] for e in a) for a in valid}
            w = {a: sum(p[e] for e in a) for a in valid}
            if any(v[a] <= 0 < w[a] for a in valid):
                singles += 1
                continue
            faces = []
            for a, b in product(valid, repeat=2):
                if not v[a] > 0 > v[b]:
                    continue
                m, k = -v[b], v[a]
                length = len(a)*m + len(b)*k
                gain = w[a]*m + w[b]*k
                if gain > 0:
                    faces.append((Fraction(gain, length), -len(a | b), a, b))
            if not faces:
                continue
            mixed += 1
            best = max(t[:2] for t in faces)
            for ratio, negsize, a, b in faces:
                if (ratio, negsize) != best:
                    continue
                assert len(departures(a, b)) <= 1
                g = gcd(v[a], -v[b])
                m, k = -v[b] // g, v[a] // g
                assert m*v[a] + k*v[b] == 0 < m*w[a] + k*w[b]
                assert m*len(a) + k*len(b) <= ((n+1)**2 // 2)*h
                witness += 1
    assert tested == 16384 and mixed > 0 and singles > 0
    print(n, "instances, single failures, mixed failures, optimal pairs",
          tested, singles, mixed, witness)


if __name__ == "__main__":
    policies(5)
    analyze(4)
