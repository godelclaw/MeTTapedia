"""Compare the two integer certificates on all pairs of one-plane words."""

from cycle import feasible


def rotate(x, i):
    return ((x >> i) | (x << (8-i))) & 255


def character(m, w):
    return (-1)**((m & w).bit_count())


def main():
    edges = [(i, (i+1) % 8) for i in range(8)]
    # Recover the allowed differences directly from the vertex constraints.
    allowed = {w for w in range(256) if feasible(edges, w)}
    primal = [0]*256
    for w in allowed:
        primal[w] = (12 if not w else 3 if w.bit_count() == 2 else
                     1 if rotate(w, 4) == w else 2)
    assert sum(primal) == 56
    dual = [(0, 12)]
    for seed, count, weight in [(21, 8, 3), (5, 8, 2), (51, 2, 2)]:
        dual.extend((rotate(seed, j), weight) for j in range(count))
    assert sum(t for _, t in dual) == 56
    signed = [sum(t * character(m, w) for m, t in dual) for w in range(256)]
    assert signed[0] == 56
    assert all(signed[w] == 0 for w in allowed - {0})
    eigen = [sum(primal[w] * character(m, w) for w in allowed) for m in range(256)]
    assert min(eigen) == 0 and eigen[0] == 56
    assert all(eigen[m] == 0 for m, _ in dual if m)
    # Check the primal/dual pairing without a translation argument.
    total = diag = pairing = 0
    for y in range(256):
        for z in range(256):
            entry = primal[y ^ z]
            total += entry
            diag += entry if y == z else 0
            pairing += entry * sum(t * character(m, y) * character(m, z) for m, t in dual)
    assert 12*total == pairing == 56*diag
    print(len(dual), "frequencies,", total, "entry sum,", diag, "trace,", pairing, "pairing")


if __name__ == "__main__":
    main()
