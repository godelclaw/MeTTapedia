"""Exact local certificate checks and matrix controls for characteristic two."""

from itertools import product


def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t - 1) & s


def subset_sum(values):
    out = values.copy()
    d = 1
    while d < len(out):
        for i in range(len(out)):
            if i & d:
                out[i] ^= out[i - d]
        d *= 2
    return out


def schedule(n, h):
    N, H = 1 << n, 1 << h
    assert h or not n
    mat = [0] * (N * H)
    for s in range(N):
        for a in submasks(s):
            missing = N - 1 - a
            visible = s ^ a
            while missing and not missing & (H - 1):
                missing >>= h
                visible >>= h
            within = visible & (H - 1)
            if visible >= H:
                within |= missing & -missing
            t = H - 1 - within
            mat[s * H + t] |= 1 << a
    # Bit i of each entry represents the result on basis vector i.
    assert subset_sum(mat) == mat
    assert mat[H - 1 :: H] == [1 << s for s in range(N)]
    q = max(1, (N + H - 3) // (H - 1)) if h else 1
    assert max(x.bit_count() for x in mat) == q
    assert sum(x.bit_count() for x in mat) == 3**n
    for s in range(N):
        row = mat[s * H : (s + 1) * H]
        assert sum(row) == sum(1 << a for a in range(N) if a & s == a)
    return mat


def cache_test(mat, n, h):
    H = 1 << h
    masks = list(range(1 << (1 << n)))
    for batch in masks:
        seen = 0
        for s in range(1 << n):
            if batch >> s & 1:
                for t in range(H):
                    seen |= mat[s * H + t]
        required = sum(
            1 << a
            for a in range(1 << n)
            if any(batch >> s & 1 and a & s == a for s in range(1 << n))
        )
        for cache in masks:
            assert seen & ~cache == required & ~cache
    return len(masks) ** 2


def certificates(vec):
    N = len(vec)
    ans = []
    for x, value in enumerate(vec):
        valid = [
            mask
            for mask in range(N)
            if all(vec[y] == value or (x ^ y) & mask for y in range(N))
        ]
        opt = min(mask.bit_count() for mask in valid)
        ans.append(tuple(mask for mask in valid if mask.bit_count() == opt))
    return ans


def arbitrary_outputs(n):
    N = 1 << n
    vectors = [[(f >> i) & 1 for i in range(N)] for f in range(1 << N)]
    certs = [certificates(v) for v in vectors]
    sensitive = [
        [sum(1 << i for i in range(n) if v[x] != v[x ^ (1 << i)]) for x in range(N)]
        for v in vectors
    ]
    detectable = exact = changing = 0
    for a, b in product(range(len(vectors)), repeat=2):
        if any(sensitive[a][x] | sensitive[b][x] != N - 1 for x in range(N)):
            continue
        detectable += 1
        tight = {}
        for x in range(N):
            ca, cb = certs[a][x], certs[b][x]
            cost = ca[0].bit_count() + cb[0].bit_count()
            assert cost >= n
            if cost == n:
                assert len(ca) == len(cb) == 1 and ca[0] ^ cb[0] == N - 1
                tight[x] = (ca[0], cb[0])
        for x, dx in tight.items():
            for y, dy in tight.items():
                if (x ^ y).bit_count() == 1:
                    assert dx == dy
        if len(tight) == N:
            assert len(set(tight.values())) == 1
            exact += 1
        if len(set(tight.values())) > 1:
            changing += 1
    assert exact == 4 * 2**n
    return detectable, exact, changing


def nonlinear():
    # Every extension on one data bit and two auxiliaries, with arbitrary
    # dependence of each output on the two original truth-table bits.
    choices = [[] for _ in range(4)]
    for v in product(range(2), repeat=8):
        if subset_sum(list(v)) == list(v):
            choices[v[3] + 2 * v[7]].append(v)
    count = exact = one = 0
    for section in product(*choices):
        count += 1
        columns = list(zip(*section))
        lists = [certificates(v) for v in columns]
        cost = [sum(c[x][0].bit_count() for c in lists) for x in range(4)]
        assert min(cost) >= 3
        if min(cost) == 3:
            one += 1
        if max(cost) == 3:
            exact += 1
            for v, c in zip(columns, lists):
                assert len(set(c)) == 1 and len(c[0]) == 1
                assert all(
                    v[x] == v[0] ^ ((x & c[0][0]).bit_count() % 2) for x in range(4)
                )
    return count, one, exact


def switching():
    # A nonlinear section that spends 3^n reads on two disconnected
    # regions. The ownership of two entries changes between them.
    mat = schedule(2, 2)
    assert mat[13] == 2 and mat[14] == 4
    outputs = []
    for f in range(16):
        v = [(f & b).bit_count() % 2 for b in mat]
        if f & 6 == 6:
            v[13] ^= 1
            v[14] ^= 1
        assert subset_sum(v) == v
        assert v[3::4] == [(f >> i) & 1 for i in range(4)]
        outputs.append(v)
    c = [certificates(col) for col in zip(*outputs)]
    for f in range(16):
        cost = sum(col[f][0].bit_count() for col in c)
        assert cost == (9 if f & 6 in (0, 6) else 10)
    assert c[13][0] == (2,) and c[13][6] == (4,)


def main():
    switching()
    count = pairs = 0
    for n in range(11):
        for h in range(1 if n else 0, 8):
            mat = schedule(n, h)
            if n <= 3:
                pairs += cache_test(mat, n, h)
            count += 1
    print(count, "schedules,", pairs, "batch/cache pairs")
    print("detected, tight, and changing between separate tight regions")
    for n in range(1, 4):
        print(n, arbitrary_outputs(n))
    print("all sections, tight somewhere, tight everywhere", nonlinear())
    # One marker per missing position, reduced modulo h without rebalancing.
    # At (n,h)=(4,2) nine different nonempty subsets hit both labels.
    assert (2**2 - 1) ** 2 == 9 > 5 == (2**4 - 1) // (2**2 - 1)


if __name__ == "__main__":
    main()
