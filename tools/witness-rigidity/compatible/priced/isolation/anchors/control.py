"""Direct checks of the four-vertex graphs at all markings, with one and two planes."""

from itertools import combinations, product


def feasible(edges, w):
    neigh = 0
    for i, j in edges:
        neigh ^= (w >> i & 1) << j
        neigh ^= (w >> j & 1) << i
    return w & ~neigh == 0


def fixed(edges, w, s):
    if w & ~s:
        return False
    failure = w
    for i, j in edges:
        failure ^= (w >> i & 1) << j
        failure ^= (w >> j & 1) << i
    return failure & s == 0


def cliques(moves, current, more):
    # Enumerate cliques through zero in the full difference graph.
    yield current
    for v in more:
        rest = {w for w in more if w > v and v ^ w in moves}
        yield from cliques(moves, current | {v}, rest)


def check(edges, x):
    words = range(16)
    moves = {w for w in words if not w & ~x and feasible(edges, w)}
    spaces = [{w for w in words if fixed(edges, w, mask)}
              for mask in words if not mask & ~x]
    assert set.union(*spaces) == moves
    largest = max(map(len, spaces))
    cl = list(cliques(moves, {0}, moves - {0}))
    assert largest == max(map(len, cl))
    assert all(any(c <= s for s in spaces) for c in cl)
    active = [(1 << i) | (1 << j) for i, j in edges if x >> i & x >> j & 1]
    cover = min((v for v in words if all(v & e for e in active)), key=int.bit_count)
    assert all(w & cover for w in moves - {0})
    # Two planes. The direct full-word test uses a parity computed on two bits.
    neighbors = [0]*4
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    good = set()
    for u, v in product(words, repeat=2):
        digits = [(u >> i & 1) + 2*(v >> i & 1) for i in range(4)]
        for i, near in enumerate(neighbors):
            parity = 0
            for j in range(4):
                if near >> j & 1:
                    parity ^= digits[j]
            if digits[i] and (not x >> i & 1 or digits[i] & ~parity):
                break
        else:
            good.add((u, v))
    assert good == set(product(moves, repeat=2))
    assert all(u & cover or v & cover for u, v in good - {(0, 0)})
    return len(cl), largest < 1 << cover.bit_count()


def main():
    edges = list(combinations(range(4), 2))
    trials = cliques_seen = slack = 0
    for subset, x in product(range(64), range(16)):
        n, gap = check([e for k, e in enumerate(edges) if subset >> k & 1], x)
        cliques_seen += n
        slack += gap
        trials += 1
    print(trials, "marked graphs,", cliques_seen, "cliques through zero,",
          slack, "strict gaps between the clique and cover bounds")


if __name__ == "__main__":
    main()
