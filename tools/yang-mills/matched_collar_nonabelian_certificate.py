"""Enclose a noncommuting periodic Wilson trial and its physical face force.

Rational quaternions specify every unpinned link. Arb encloses norms, the
finite shifted-symbol evaluation of the complete winding reference, and
its first derivative. The shift formula uses all four ordered transports.
This checks one field and makes no assertion about a global minimum.
"""
import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from flint import acb, arb, ctx, fmpq

import matched_collar_reverse_trial as trial

BITS = list(product(range(2), repeat=4))
PLANES = list(combinations(range(4), 2))
ONE = (1, 0, 0, 0)
I = (0, 1, 0, 0)
RESERVE = fmpq(1, 557568)


def qmul(a, b):
    w, x, y, z = a
    s, u, v, t = b
    return (
        w*s - x*u - y*v - z*t,
        w*u + x*s + y*t - z*v,
        w*v - x*t + y*s + z*u,
        w*t + x*v - y*u + z*s,
    )


def bar(q):
    return (q[0], -q[1], -q[2], -q[3])


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def word(q, slots):
    p = ONE
    for edge, sign in slots:
        p = qmul(p, q[edge] if sign == 1 else bar(q[edge]))
    return p


class First:
    """A ball and its first derivative enclosure. None is zero derivative."""
    __slots__ = ('x', 'd')

    def __init__(self, x, d=None):
        self.x = x
        self.d = d

    def __add__(self, other):
        if not isinstance(other, First):
            return First(self.x + other, self.d)
        if self.d is None:
            return First(self.x + other.x, other.d)
        if other.d is None:
            return First(self.x + other.x, self.d)
        return First(self.x + other.x, self.d + other.d)

    __radd__ = __add__

    def __neg__(self):
        return First(-self.x, None if self.d is None else -self.d)

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, First):
            return First(self.x * other, None if self.d is None else self.d * other)
        if self.d is None:
            d = None if other.d is None else self.x * other.d
        elif other.d is None:
            d = self.d * other.x
        else:
            d = self.d * other.x + self.x * other.d
        return First(self.x * other.x, d)

    __rmul__ = __mul__

    def reciprocal(self):
        r = 1 / self.x
        return First(r, None if self.d is None else -self.d * r * r)

    def __truediv__(self, other):
        if isinstance(other, First):
            return self * other.reciprocal()
        return First(self.x / other, None if self.d is None else self.d / other)

    def sqrt(self):
        assert self.x > 0
        r = self.x.sqrt()
        return First(r, None if self.d is None else self.d / (2*r))

    def re(self):
        return First(self.x.real, None if self.d is None else self.d.real)

    def im(self):
        return First(self.x.imag, None if self.d is None else self.d.imag)


def root(encoded, scale):
    sign, x, y, z = encoded
    assert sign in (-1,1)
    sq = x*x+y*y+z*z
    d = scale*scale+sq
    q = (fmpq(sign*(scale*scale-sq),d), fmpq(sign*2*scale*x,d),
         fmpq(sign*2*scale*y,d), fmpq(sign*2*scale*z,d))
    assert dot(q,q) == 1
    return q


def roots(trial, n, pins=()):
    return [(site,d) for site,d in product(product(range(n), repeat=4), range(4))
            if not trial.is_tree(site,d) and (site,d) not in pins]


def open_chart(trial, data):
    current = dict.fromkeys(product(BITS, range(4)), ONE)
    older = dict.fromkeys(product(product(range(4),repeat=4), range(4)), ONE)
    good, plane = tuple(data['good_cell']), tuple(data['face'])
    assert (tuple(data['seed']), good, plane) == ((1,0,0,0), (0,0,1,1), (0,2))
    faces = [trial.plaquette_slots(good,*pair,2) for pair in PLANES]
    pivots = [next(e for e,s in w[1:3] if not trial.is_tree(*e)) for w in faces]
    assert len(set(pivots)) == len(pivots)
    assert all(sum(e in pivots for e,s in w) == 1 for w in faces)
    for q, n, name, used in ((current,2,'current_free',pivots),(older,4,'older_roots',())):
        free = roots(trial,n,used)
        assert len(free) == len(data[name])
        for edge, code in zip(free, data[name]):
            q[edge] = root(code,data['denominator'])
    direction = {}
    for pair, slots, pi in zip(PLANES, faces, pivots):
        k = [e for e,s in slots].index(pi)
        a, b = word(current,slots[:k]), word(current,slots[k+1:])
        orientation = slots[k][1]
        solution = qmul(bar(a),bar(b))
        current[pi] = solution if orientation == 1 else bar(solution)
        if pair == plane:
            t = qmul(qmul(bar(a),I),bar(b))
            direction[pi] = t if orientation == 1 else bar(t)
    assert all(word(current,w)==ONE for w in faces)
    assert all(dot(q,q)==1 for q in current.values())
    return current, older, direction


def short_cost(trial, u, y, u0, lam):
    def mean(q, n, x, d):
        base = tuple(2*t for t in x)
        cols = [0,0,0,0]
        end = trial.step(trial.step(base,d,n),d,n)
        for r in BITS:
            site, hi = base, end
            for k,b in enumerate(r):
                if b:
                    assert q[site,k]==ONE or tuple(h.x for h in q[site,k])==ONE
                    assert q[hi,k]==ONE or tuple(h.x for h in q[hi,k])==ONE
                    site, hi = trial.step(site,k,n),trial.step(hi,k,n)
            assert hi == trial.step(trial.step(site,d,n),d,n)
            row = qmul(q[site,d],q[trial.step(site,d,n),d])
            cols = [a+b for a,b in zip(cols,row)]
        return tuple(a/16 for a in cols)

    incoming = 0
    for x,d in product(BITS,range(4)):
        m = mean(y,4,x,d)
        r = dot(m,m).sqrt()
        assert r.x > arb(9)/10
        incoming += 4*(r-(1-lam)*dot(u[x,d],m)-lam*dot(u0[x,d],m))
    outgoing = 0
    for d in range(4):
        m = mean(u,2,(0,0,0,0),d)
        r = dot(m,m).sqrt()
        assert r.x > arb(7)/10
        outgoing += 4*(r-m[0])
    sw = 0
    for x,p in product(product(range(4),repeat=4),PLANES):
        sw += 1-word(y,trial.plaquette_slots(x,*p,4))[0]
    return sw + incoming + outgoing


def cross_matrix(v):
    x,y,z = v
    return ((0,-z,y),(z,0,-x),(-y,x,0))


def matvec(a, b):
    return tuple(dot(row,b) for row in a)


def matmul(a,b):
    cols = list(zip(*b))
    return tuple(tuple(dot(row,col) for col in cols) for row in a)


def rotation(q):
    unit = (0,0,0,0)
    basis = [tuple(1 if i==j else z for i,z in enumerate(unit)) for j in range(1,4)]
    return tuple(zip(*(qmul(qmul(q,b),bar(q))[1:] for b in basis)))


def projectors(q, axis):
    a = q[0]
    n2 = dot(q[1:],q[1:])
    if n2.x == 0:
        assert n2.d is None
        assert all(v.d is None or v.d==0 for v in q[1:])
        # A central cycle has no winding phase. Its odd step still transports.
        action = rotation(axis) if axis is not None else tuple(
            tuple(First(arb(int(i == j))) for j in range(3)) for i in range(3))
        return ((0, action),)
    n = n2.sqrt()
    u = tuple(v/n for v in q[1:])
    neutral = tuple(tuple(v*w for w in u) for v in u)
    cross = cross_matrix(u)
    if axis is None:
        return ((0,neutral),)+tuple((sign,tuple(tuple(
            (int(i==j)-neutral[i][j]-acb(0,sign)*cross[i][j])/2
            for j in range(3)) for i in range(3))) for sign in (-1,1))
    odd = rotation(axis)
    phase = {0: 1, 1:a-acb(0,1)*n, -1:a+acb(0,1)*n}
    return tuple((sign,tuple(tuple(v*phase[sign] for v in row) for row in matmul(p,odd)))
                 for sign,p in projectors(q,None))


def sample_factor(s):
    """The width-four first alias with its common soft pole cancelled."""
    total = sum(s)
    if total.x == 0:
        assert total.d is None or total.d == 0
        return (First((arb(1)-RESERVE).sqrt()),) * 6
    d = [total/4] * 4
    for b in BITS:
        sb = [1-v if flag else v for flag,v in zip(b,s)]
        c = [1-x for x in sb]
        prefactor = total/(16*sum(sb))
        for x in c:
            prefactor *= x
        d = [x+prefactor*y for x,y in zip(d,c)]
    w = [x.reciprocal() for x in d]
    denom = sum(16*(a/total)*(1-a)*b for a,b in zip(s,w))
    return tuple((w[mu]*w[nu]/denom-RESERVE).sqrt() for mu,nu in PLANES)


def complete_reference(trial, q):
    """Finite shifted-symbol sum, including all long axis windings."""
    loops, matrices = {}, {}
    half = First(arb(1)/2)
    zero = First(arb(0))
    for x, mu in product(BITS, range(4)):
        a = q[x,mu]
        b = q[trial.step(x,mu,2),mu]
        g = qmul(a,b)
        key = (tuple(0 if i==mu else a for i,a in enumerate(x)),mu)
        matrices[x,mu,0] = projectors(g,None)
        matrices[x,mu,1] = projectors(g,a)
        if key not in loops and len(matrices[x,mu,0])>1:
            loops[key] = ((1-((1+g[0])/2).sqrt())/2,
                          (1-((1-g[0])/2).sqrt())/2)

    @lru_cache(None)
    def shifted_samples(keys):
        return tuple(sample_factor(tuple((zero,half)[f] if k is None else loops[k][f]
                                         for k,f in zip(keys,b))) for b in BITS)

    @lru_cache(None)
    def alias(keys,r):
        acc = [0] * 6
        for f, factor in zip(BITS, shifted_samples(keys)):
            sign = (-1)**sum(i*j for i,j in zip(r,f))
            for z in range(6):
                acc[z] += sign * factor[z]
        return tuple(v/16 for v in acc)

    plaquettes = {x:[word(q,trial.plaquette_slots(x,*plane,2)) for plane in PLANES] for x in BITS}
    energy = RESERVE * sum(1-u[0] for row in plaquettes.values() for u in row)
    for x in BITS:
        row = [[0,0,0,0] for _ in PLANES]
        for r in BITS:
            at, keys, matrices_here = x, [], []
            for mu,bit in enumerate(r):
                matrices_here.append(matrices[at,mu,bit])
                keys.append((tuple(0 if i==mu else a for i,a in enumerate(at)),mu))
                if bit:
                    at = trial.step(at,mu,2)
            base = plaquettes[at]
            for a,p in enumerate(alias((None,)*4,r)):
                row[a][0] += p*(base[a][0]-1)

            def vectors(mu, ps, vs):
                if mu < 0:
                    weight = alias(ps,r)
                    for plane, v in enumerate(vs):
                        for j in range(3):
                            row[plane][j+1] += weight[plane]*v[j]
                    return
                for sign,matrix in matrices_here[mu]:
                    name = keys[mu] if sign else None
                    vectors(mu-1,(name, *ps),[matvec(matrix,v) for v in vs])

            vectors(3,(),[v[1:] for v in base])
        for r in row:
            for v in r:
                re, im = v.re(), v.im()
                energy += (re*re + im*im)/2
    return energy


def check(trial, data, bits):
    ctx.prec = bits
    ur, yr, dr = open_chart(trial,data)
    seed = tuple(data['seed'])
    assert any(2-2*word(ur,trial.plaquette_slots(seed,*plane,2))[0]>fmpq(1,3) for plane in PLANES)
    erased = set(trial.cell_root_support(seed))
    assert set(dr).isdisjoint(erased)
    commutator = max(dot(diff,diff) for x in BITS for a,b in combinations(PLANES,2)
                     for p,q in [(word(ur,trial.plaquette_slots(x,*a,2)),
                                  word(ur,trial.plaquette_slots(x,*b,2)))]
                     for diff in [tuple(t-s for t,s in zip(qmul(p,q),qmul(q,p)))])
    assert commutator > fmpq(1,100)
    lam = fmpq(data['lambda_num'],data['lambda_den'])
    u = {edge:tuple(First(arb(a),arb(b) if b else None)
                    for a,b in zip(v,dr.get(edge,(0,0,0,0)))) for edge,v in ur.items()}
    y = {edge:tuple(First(arb(a)) for a in v) for edge,v in yr.items()}
    u0 = u.copy()
    for edge in erased:
        u0[edge] = tuple(First(arb(a)) for a in ONE)
    cost = short_cost(trial,u,y,u0,lam)
    old = complete_reference(trial,u)
    new = complete_reference(trial,u0)
    actual = cost+lam*(old-new)
    assert arb(-1)/5 < actual.x < arb(-19)/100, actual.x
    assert arb(21)/100 < actual.d < arb(23)/100, actual.d
    return {
        'precision_bits': bits,
        'energy': str(actual.x),
        'face_force': str(actual.d),
        'short_cost': str(cost.x),
        'completed_reference': str(old.x),
        'completed_reference_erased': str(new.x),
        'based_commutator_sq': str(arb(commutator)),
        'strict_energy_interval': ['-1/5', '-19/100'],
        'strict_face_force_interval': ['21/100', '23/100'],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path, nargs='?',
                        default=Path(__file__).with_name('matched_collar_nonabelian_trial.json'))
    parser.add_argument('--bits',type=int,default=128)
    args = parser.parse_args()
    data = json.loads(args.data.read_text())
    result = check(trial,data,args.bits)
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
