"""Sharp cube comparison for SU(2) fields constant on parallel cell crossings.

The analytical reduction uses paired opposite corners and the six-face
identity. This file checks all face patterns up to the symmetry of the
unit four-cube. The finite inequalities use integers and rationals.
Floating point proposes vertex and edge weights only.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product

import numpy as np

from averaged_antipode import PI_LOWER, dual


if not __debug__:
    raise RuntimeError("The certificates require Python assertions")


AXES = range(4)
VERTICES = range(16)
PLANES = list(combinations(AXES, 2))
EDGES = [(x, x ^ (1 << i)) for x in VERTICES for i in AXES if not x & (1 << i)]


def square(x, i, j):
    return tuple(sorted([x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)]))


FACES = [square(x, i, j) for x in VERTICES for i, j in PLANES
         if not x & ((1 << i) | (1 << j))]
assert len(set(FACES)) == 24 and len(EDGES) == 32
# Rows of the two incidence matrices index faces and three-cubes, respectively.
EDGE = np.array([[int(set(e).issubset(f)) for e in EDGES] for f in FACES])
CELL = np.array([[int(all((x >> k) % 2 == b for x in f)) for f in FACES]
                 for k in AXES for b in range(2)])
assert (EDGE.sum(0) == 3).all() and (EDGE.sum(1) == 4).all()
assert (CELL.sum(0) == 2).all() and (CELL.sum(1) == 6).all()


def patterns():
    """Cover 2^24 masks by explicit images of representatives."""
    maps = []
    for perm in permutations(AXES):
        for flip in VERTICES:
            a = [flip ^ sum(1 << perm[i] for i in AXES if x & (1 << i))
                 for x in VERTICES]
            maps.append([1 << FACES.index(tuple(sorted(a[x] for x in f))) for f in FACES])

    def table(o):
        t = np.zeros((1, len(maps)), dtype=np.int32)
        for k in range(o, o + 8):
            t = np.vstack((t, t + np.array(maps, dtype=np.int32)[:, k]))
        return t

    low, middle, high = map(table, (0, 8, 16))
    used = np.zeros(2**24, dtype=bool)
    reps = []
    for y in range(len(used)):
        if used[y]:
            continue
        images = low[y % 256] + middle[(y >> 8) % 256] + high[y >> 16]
        used[images] = True
        reps.append(y)
    assert used.all() and len(reps) == 49127
    return ((np.array(reps)[:, None] >> np.arange(24)) & 1).astype(bool)


def angular(mask, flat):
    """Split each edge budget 2 between the incident squares."""
    h = Q(16, 199)  # 1/4 + 4/h = 50
    assert Q(1, 4) + 4/h == 50
    k = {d: (2 - (3-d)*h)/d for d in (1, 2, 3)}
    # Price per marked face, indexed by its four edge degrees.
    price = np.zeros((4,)*4, dtype=np.int64)
    for ds in product(k, repeat=4):
        for t in (Q(48, 100), Q(65, 100), Q(675, 1000), Q(7, 10)):
            if any(t/k[d] > Q(3, 4) for d in ds):
                continue
            v = t*PI_LOWER - sum(k[d]*dual(t/k[d]) for d in ds)
            if not flat:
                v -= 4*dual(t/4)
            price[ds] = max(price[ds], int(10**8 * v // 1))
    incident = np.where(EDGE)[1].reshape(24, 4)
    indices = (mask @ EDGE)[:, incident].transpose(2, 0, 1)
    paid = (price[tuple(indices)] * mask).sum(axis=1)
    return paid >= (111700000 if flat else 106810000)*mask.sum(axis=1)


# Incident edge of vertex x in direction i, and its orientation.
LINK = np.array([[EDGES.index(tuple(sorted((x, x ^ (1 << i))))) for i in AXES]
                 for x in VERTICES])
SIGN = np.array([[1 if (x ^ (1 << i)) > x else -1 for i in AXES]
                 for x in VERTICES])
# Incidence of a face at one of its four corners, in sorted vertex order.
# Positions 0 and 3, 1 and 2 are opposite.
CORNERS = np.array(FACES)
PLANE = np.array([[next(k for k, (i, j) in enumerate(PLANES) if square(x, i, j) == f)
                   for x in f] for f in FACES])
INDEX = np.array(PLANES)[PLANE]
assert all(a ^ b == c ^ d for a, b, c, d in FACES)


def search(mask, flat):
    """Suggest weights. Every returned row is checked independently below."""
    count = mask.sum(axis=1)
    odd = ((mask @ CELL.T) % 2).sum(axis=1)
    z = np.zeros((len(mask), 48))
    z[:, 32:] = 3.4
    sort = np.argsort(LINK.ravel())
    smooth = 256 if flat else 4
    for step in range(301):
        # Gradient of the sum of the vertex and paired-corner costs.
        r = z[:, 32:]
        u = 1 + z[:, :32][:, LINK]*SIGN
        i, j = np.array(PLANES).T
        w = u[:, :, i]*u[:, :, j]/r[:, :, None]
        a = w[:, CORNERS, PLANE]
        b = a[:, :, ::-1]
        ab = a*b
        gap = (a-b)**2
        y = np.maximum(0, ((2*ab/smooth)**2 - gap)/(2*ab))
        norm = np.maximum(abs(a-b), 2*ab/smooth)
        h = abs(a-b) if flat else norm-smooth*y/2
        loss = .5*(r.sum(axis=1) + (u**2/r[:, :, None]).sum(axis=(1, 2)))
        loss += np.where(mask, h.sum(axis=2)/2, a.sum(axis=2)).sum(axis=1)
        slope = np.where(mask, np.minimum(a, b).sum(axis=2)/2, 0).max(axis=1)
        reserve = np.where(mask, 1, (ab/(a+b)).sum(axis=2)/2).min(axis=1)
        bonus = .074*odd*((slope < .75) & (reserve > .214))
        ok = ((64-loss+bonus >= (1.117 if flat else 1.0682)*count)
              & (slope < .82) & (reserve > .022))
        if ok.any():
            yield mask[ok], np.rint(z[ok]*10000).astype(np.int64)
        if ok.all():
            return

        dw = np.zeros_like(w)
        dw[:, CORNERS, PLANE] = np.where(mask[:, :, None], (a-b+y*b)/norm, 1)
        du = u/r[:, :, None]
        grad = du.copy()
        for k, (i, j) in enumerate(PLANES):
            grad[:, :, i] += dw[:, :, k]*du[:, :, j]
            grad[:, :, j] += dw[:, :, k]*du[:, :, i]
        dr = .5 - (.5*(u*du).sum(axis=2)+(dw*w).sum(axis=2))/r
        dp = (grad*SIGN).reshape(len(z), -1)[:, sort].reshape(len(z), 32, 2).sum(axis=2)
        z -= np.hstack((dp/16, dr/2))/np.sqrt(1+step/50)
        z[:, :32] = z[:, :32].clip(-.9, .9)
        z[:, 32:] = z[:, 32:].clip(1.5, 5)
        z = np.round(z[~ok]*10000)/10000
        mask, count, odd = mask[~ok], count[~ok], odd[~ok]
    raise ArithmeticError("No corner certificate found for some patterns")


def verify(mask, rows, flat):
    """Compute upper bounds for losses in units of 10^-8 using exact arithmetic."""
    scale = 10**8
    unit = 10000
    odd = ((mask @ CELL.T) % 2).sum(axis=1)
    cost = mask.sum(axis=1)*(111700000 if flat else 106810000)
    assert (abs(rows[:, :32]) < unit).all() and (rows[:, 32:] > 0).all()
    assert (rows[:, 32:] <= 5*unit).all()
    weights = unit + rows[:, :32][:, LINK]*SIGN
    radii = rows[:, 32:]
    # In these two vectorized lines inputs are integers bounded by 50000.
    assert (weights[:, EDGES_AS_ARRAY[:, 0], DIRECTIONS]
            + weights[:, EDGES_AS_ARRAY[:, 1], DIRECTIONS] == 2*unit).all()
    prod = weights[:, CORNERS, INDEX[:, :, 0]] * weights[:, CORNERS, INDEX[:, :, 1]]
    total_bonus = 0
    for marked, u, r, w, defects, target in zip(mask, weights, radii, prod, odd, cost):
        # Convert to unbounded Python integers before forming fractions.
        val = 64*scale
        for ri, v in zip(r.tolist(), u.tolist()):
            val -= ceil_div(scale*(ri**2 + sum(x*x for x in v)), 2*unit*ri)
        use_bonus = True
        for on, corners, nums in zip(marked, FACES, w.tolist()):
            # a_i = nums[i]/den[i] with opposite corners i and 3-i.
            den = [unit*int(r[x]) for x in corners]
            margin = 0
            for i, j in [(0, 3), (1, 2)]:
                p, q = nums[i], nums[j]
                a, b = p*den[j], q*den[i]
                if not on:
                    val -= ceil_div(scale*(a+b), den[i]*den[j])
                    margin += scale*p*q // (a+b)
                    continue
                margin += ceil_div(scale*min(a, b), den[i]*den[j])
                gap = abs(a-b)
                if flat or p*q <= 2*gap:
                    val -= ceil_div(scale*gap, den[i]*den[j])
                else:
                    val -= ceil_div(scale*((p*q)**2+4*gap**2), 4*p*q*den[i]*den[j])
            if on:
                assert margin <= 82*scale//100
                use_bonus &= margin <= 75*scale//100
            else:
                assert 199*margin >= 4*scale
                use_bonus &= 1000*margin >= 214*scale
        if val < int(target):
            assert use_bonus and defects > 0
            total_bonus += 1
            val += int(defects)*74*scale//1000
        assert val >= int(target)
    return total_bonus


EDGES_AS_ARRAY = np.array(EDGES)
DIRECTIONS = np.array([(a ^ b).bit_length()-1 for a, b in EDGES])


def ceil_div(a, b):
    return -(-a // b)


def check():
    masks = patterns()
    small = masks[(masks.sum(axis=1) > 0) & (masks.sum(axis=1) < 12)]
    assert len(small) == 20700
    assert Q(4*214, 4214) >= Q(20, 100)
    assert Q(7, 100)*PI_LOWER - 5*Q(18, 100)*dual(Q(7, 18)) >= Q(148, 1000)
    for flat in (False, True):
        need = small[~angular(small, flat)]
        n = bonuses = 0
        for batch, rows in search(need, flat):
            n += len(rows)
            bonuses += verify(batch, rows, flat)
        assert n == len(need)
        print(f"Flat = {flat}, angular {len(small)-n}, paired {n}, using parity {bonuses}")


if __name__ == "__main__":
    check()
