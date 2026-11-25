"""Exact Cartan trial for the reverse matched-collar comparison.

The group values are rational unit complex numbers in a fixed SU(2) Cartan
circle. The only square roots are norms of sixteen-path means. All formula
bounds use integer arithmetic, including those norms.
"""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import argparse
import json

F = Fraction
DIR = range(4)
PLANES = tuple(combinations(DIR, 2))
CORNERS = tuple(product(range(2), repeat=4))
ZERO = (F(0), F(0))
ONE = (F(1), F(0))
SCALE = 2**64


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def mul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def conj(a):
    return (a[0], -a[1])


def normsq(a):
    return a[0]**2+a[1]**2


def step(x, d, size):
    return tuple((v+(i == d)) % size for i, v in enumerate(x))


def is_tree(x, d):
    return x[d] % 2 == 0 and all(x[k] % 2 == 0 for k in range(d+1, 4))


def field(size, values, radius):
    links = list(product(tuple(product(range(size), repeat=4)), DIR))
    roots = [(x, d) for x, d in links if not is_tree(x, d)]
    assert len(values) == len(roots)
    out = dict.fromkeys(links, ONE)
    for root, code in zip(roots, values):
        flip = code >= 2*radius
        k = code-3*radius if flip else code
        assert abs(k) <= radius
        norm = radius**2+k*k
        sign = -1 if flip else 1
        q = (F(sign*(radius**2-k*k),norm), F(sign*2*radius*k,norm))
        assert normsq(q) == 1
        out[root] = q
    return out


def plaquette_slots(x, d, e, size):
    return (((x, d), 1), ((step(x, d, size), e), 1),
            ((step(x, e, size), d), -1), ((x, e), -1))


def plaquette(u, x, d, e, size):
    out = ONE
    for edge, sign in plaquette_slots(x, d, e, size):
        out = mul(out, u[edge] if sign == 1 else conj(u[edge]))
    return out


def prefix(u, x, corner, size):
    out = ONE
    for d in DIR:
        if corner[d]:
            out = mul(out, u[x,d])
            x = step(x,d,size)
    return x, out


def block_mean(u, x, d, size):
    x0 = tuple(2*v for v in x)
    far = step(step(x0,d,size),d,size)
    acc = ZERO
    for corner in CORNERS:
        y, c0 = prefix(u,x0,corner,size)
        end, c1 = prefix(u,far,corner,size)
        y1 = step(y,d,size)
        assert end == step(y1,d,size)
        assert c0 == c1 == ONE
        w = mul(mul(c0,u[y,d]),mul(u[y1,d],conj(c1)))
        acc = add(acc,w)
    return (acc[0]/16, acc[1]/16)


def bound(x):
    scaled = x*SCALE
    return (scaled.numerator//scaled.denominator,
            -((-scaled.numerator)//scaled.denominator))


def soft_cost_bounds(u, target, size):
    lo, hi = 0, 0
    for x in product(range(size//2), repeat=4):
        for d in DIR:
            m = block_mean(u,x,d,size)
            n = normsq(m)*SCALE**2
            base = isqrt(n.numerator//n.denominator)
            re_lo,re_hi = bound(mul(conj(target[x,d]),m)[0])
            lo += 4*(base-re_hi)
            hi += 4*(base+1-re_lo)
    return lo,hi



def cell_root_support(x):
    return {edge for d, e in PLANES for edge, _ in plaquette_slots(x, d, e, 2)
            if not is_tree(*edge)}


def make_cell_flat(u, x):
    plaquettes = [plaquette_slots(x, d, e, 2) for d, e in PLANES]
    pivots = [next(edge for edge, _ in terms[1:3] if not is_tree(*edge))
              for terms in plaquettes]
    for pivot, terms in zip(pivots, plaquettes):
        assert all(other == pivot or other not in dict(terms) for other in pivots)
        rest = ONE
        for edge, sign in terms:
            if edge != pivot:
                rest = mul(rest, u[edge] if sign == 1 else conj(u[edge]))
        u[pivot] = conj(rest) if dict(terms)[pivot] == 1 else rest
    assert all(plaquette(u,x,d,e,2) == ONE for d,e in PLANES)


def erase(u, seed):
    out = u.copy()
    for edge in cell_root_support(seed):
        out[edge] = ONE
    return out


def coefficient(f,d,e):
    # Width-four first alias symbol on the sixteen sign frequencies.
    k = sum(f)
    if k == 0:
        return F(1)
    w = [1/(F(1,4)+F(1,8*k*(1+fn))) for fn in f]
    return w[d]*w[e]/sum(4*w[a]*f[a] for a in DIR)


def reference_energy(u):
    lo, hi = 0, 0
    for d,e in PLANES:
        row = {x: add(plaquette(u,x,d,e,2),(-F(1),F(0))) for x in CORNERS}
        for f in CORNERS:
            coeff = coefficient(f,d,e)
            re,im = ZERO
            for x in CORNERS:
                sign = 1 - 2*(sum(a*b for a,b in zip(f,x)) % 2)
                re += sign*row[x][0]
                im += sign*row[x][1]
            a,b = bound(coeff * normsq((re,im))/32)
            lo += a
            hi += b
    return lo,hi


def certify(data):
    radius = data["denominator"]
    assert isinstance(radius,int) and radius>0
    seed = tuple(data["seed"])
    assert seed == (1,0,0,0)
    u = field(2,data["current_roots"],radius)
    old = field(4,data["older_roots"],radius)
    if data["good_cell"] is not None:
        good_cell = tuple(data["good_cell"])
        assert good_cell != seed
        assert cell_root_support(good_cell).isdisjoint(cell_root_support(seed))
        make_cell_flat(u,good_cell)
    seed_chord_sq = max(2-2*plaquette(u,seed,d,e,2)[0] for d,e in PLANES)
    assert seed_chord_sq > F(1,4)
    u0 = erase(u,seed)
    vacuum = {((0,0,0,0),d): ONE for d in DIR}
    wl,wh = 0,0
    for x in product(range(4), repeat=4):
        for d,e in PLANES:
            a,b = bound(1-plaquette(old,x,d,e,4)[0])
            wl,wh = wl+a,wh+b
    a,b = soft_cost_bounds(old,u0,4)
    old_interval = (wl+a,wh+b)
    ref = reference_energy(u)
    ref0 = reference_energy(u0)
    outside = soft_cost_bounds(u,vacuum,2)
    lo = old_interval[0]+ref[0]-ref0[1]+outside[0]
    hi = old_interval[1]+ref[1]-ref0[0]+outside[1]
    margin = F(9,20) if data["good_cell"] is None else F(3,10)
    assert F(hi,SCALE) < -margin
    return dict(good_cell=data["good_cell"], strict_margin=str(margin),
                certified_seed_chord_sq_lower=1/4,dyadic_denominator=SCALE,
                older=old_interval,reference=ref,erased_reference=ref0,
                outgoing=outside,trial=(lo,hi),
                decimal_trial=(float(F(lo,SCALE)),float(F(hi,SCALE))))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('trial',type=Path,nargs='?',default=Path(__file__).with_suffix('.json'))
    args = parser.parse_args()
    data = json.loads(args.trial.read_text())
    print(json.dumps([certify(trial) for trial in data],indent=2))
