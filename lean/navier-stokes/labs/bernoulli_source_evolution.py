#!/usr/bin/env python3
"""Complete source evolution of the signed relative Bernoulli return.

Exact rational Fourier checks and formal A,B,C,nu laws retain every
generated mode. Uniform local PDE transfer is analytic, not a Lean PDE
certificate or an all-horizon original-data payment.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import bernoulli_history_transfer as br

f, rc, r, sp = br.f, br.rc, br.r, br.sp
require = br.require


def return_gradient(w):
    a, N = br.gradient(w), rc.bilinear(w, w)
    aP = rc.project(a)
    transpose = [f.add(*(f.mul(f.diff(w[j], i), aP[j])
                         for j in range(3))) for i in range(3)]
    return br.vector_add(br.gradient_variation(w, N),
        br.vector_add([f.adv(w, v) for v in aP],
                      br.vector_scale(-1, transpose)))


def rate(w):
    return br.rational(br.inner(br.gradient(w), rc.bilinear(w, w)))


def physical_checks():
    U = r.original(Q(3, 2), 0, Q(-2, 3))
    U[2] = f.add(U[2], br.sp.mode((1, 1, 0), Q(2, 5), True))
    cases = [(U, f.fixture(), Q(2, 7)),
             (r.original(3, 0, 1), r.original(0, 1, 0), Q(1, 500)),
             (U, br.vector_add(f.fixture(), r.original(0, 2, 0)), Q(3, 7))]
    records = []
    # Exact derivatives of a quintic polynomial at zero, using six values.
    first = [Q(-137, 60), 5, -5, Q(10, 3), Q(-5, 4), Q(1, 5)]
    second = [Q(15, 4), Q(-77, 6), Q(107, 6), -13, Q(61, 12), Q(-5, 6)]
    for U, w, nu in cases:
        for v in (U, w):
            f.equal(rc.divergence(v), {}, 'Complete reference and relative fields are solenoidal')
        N, L = rc.bilinear(w, w), rc.linear(U, w)
        H = [f.scale(nu, f.lap(v)) for v in w]
        full = br.vector_add(H, br.vector_add(N, L))
        rc.equal_vectors(full, br.vector_add(r.rhs(br.vector_add(U, w), nu),
                         br.vector_scale(-1, r.rhs(U, nu))),
                         'The complete relative tangent reconstructs actual unforced NS')
        G = return_gradient(w)
        sources = [br.rational(br.inner(G, e)) for e in (H, N, L)]
        for e, source in zip((H, N, L, full), sources+[sum(sources)]):
            values = [rate(br.vector_add(w, br.vector_scale(k, e))) for k in range(6)]
            require(sum(c*v for c, v in zip(first, values)) == source,
                    'Independent full quintic interpolation agrees with each physical source')
        curvature = Q(0)
        for j in range(3):
            e = [f.diff(v, j) for v in w]
            values = [rate(br.vector_add(w, br.vector_scale(k, e))) for k in range(6)]
            curvature += sum(c*v for c, v in zip(second, values))
        require(sources[0] == -nu*curvature,
                'Translation invariance identifies full viscous work with signed spatial curvature')
        records.append(dict(nu=str(nu), intrinsic_return=str(rate(w)),
            heat_source=str(sources[0]), intrinsic_source=str(sources[1]),
            complete_parent_source=str(sources[2]), full_source=str(sum(sources)),
            full_spatial_curvature=str(curvature),
            full_tangent_modes=len(set().union(*full))))
    return records


class Series:
    """Complete Fourier coefficient products, truncated only in time degree."""
    def __init__(self, order):
        self.order = order

    @staticmethod
    def vsum(*v):
        return [f.add(*(q[j] for q in v)) for j in range(3)]

    @staticmethod
    def vscale(c, v):
        return [f.scale(c, q) for q in v]

    def dot(self, a, b):
        return [f.add(*(f.dot(a[i], b[n-i]) for i in range(n+1)))
                for n in range(self.order+1)]

    def pressure(self, a, b):
        return [f.tensor_pressure([[f.add(*(f.mul(a[z][i], b[n-z][j])
                 for z in range(n+1))) for j in range(3)] for i in range(3)])
                for n in range(self.order+1)]

    @staticmethod
    def scale(c, a):
        return [f.scale(c, x) for x in a]

    def bilinear(self, a, b):
        return [self.vsum(*(rc.bilinear(a[i], b[n-i]) for i in range(n+1)))
                for n in range(self.order+1)]

    def add(self, a, b):
        return [self.vsum(x, y) for x, y in zip(a, b)]

    def pair(self, a, b):
        return [sum((sp.pair(a[i], b[n-i]) for i in range(n+1)), f.ZERO)
                for n in range(self.order+1)]

    def combine(self, *terms):
        return [sum((c*a[n] for c, a in terms), f.ZERO)
                for n in range(self.order+1)]

    def variation(self, w, e):
        p, s = self.pressure(w, w), self.dot(w, w)
        dp, ds = self.scale(2, self.pressure(w, e)), self.scale(2, self.dot(w, e))
        return self.combine((2, self.pair(s, ds)), (3, self.pair(s, dp)),
                            (3, self.pair(p, ds)), (6, self.pair(p, dp)))

    def hessian(self, w, e, h):
        p, s = self.pressure(w, w), self.dot(w, w)
        pe, se = self.scale(2, self.pressure(w, e)), self.scale(2, self.dot(w, e))
        ph, sh = self.scale(2, self.pressure(w, h)), self.scale(2, self.dot(w, h))
        peh, seh = self.scale(2, self.pressure(e, h)), self.scale(2, self.dot(e, h))
        return self.combine((2, self.pair(se, sh)), (2, self.pair(s, seh)),
            (3, self.pair(s, peh)), (3, self.pair(se, ph)), (3, self.pair(pe, sh)),
            (3, self.pair(p, seh)), (6, self.pair(pe, ph)), (6, self.pair(p, peh)))

    def derivative(self, w, N, e):
        dn = self.add(self.bilinear(w, e), self.bilinear(e, w))
        return self.combine((1, self.hessian(w, N, e)), (1, self.variation(w, dn)))


def family_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    ser = Series(6)
    u0 = ser.vsum(ser.vscale(A, r.original(1, 0, 0)),
                   ser.vscale(B, r.original(0, 1, 0)), ser.vscale(C, r.original(0, 0, 1)))
    U0 = ser.vsum(ser.vscale(A, r.original(1, 0, 0)), ser.vscale(C, r.original(0, 0, 1)))
    u, U = r.coefficient_jets(u0, nu, 7), r.coefficient_jets(U0, nu, 7)
    w = [ser.vsum(a, ser.vscale(-1, b)) for a, b in zip(u, U)]
    N = ser.bilinear(w, w)
    L = ser.add(ser.bilinear(U, w), ser.bilinear(w, U))
    H = [ser.vscale(nu, [f.lap(q) for q in row]) for row in w[:7]]
    convert = lambda x: sym.factor(ring.to_sympy(ring.convert(x)))
    source = {name: list(map(convert, ser.derivative(w, N, e)))
              for name, e in [('heat', H), ('intrinsic', N), ('parent', L)]}
    sa, sb, sc, snu = [ring.to_sympy(x) for x in ring.gens]
    factor = sa**2*sb**6*sc**2
    gamma = sym.Rational(607, 5645376)
    expected = {
        'heat': [0]*5+[sym.Rational(1655, 313632)*snu*factor,
                          -sym.Rational(119269, 1881792)*snu**2*factor],
        'intrinsic': [0]*4+[-3*gamma*factor, sym.Rational(3035, 940896)*snu*factor,
            factor*(5285254857146*sa**2+444193115625*sb**2-6751223380000*sc**2
                    -357763675500000*snu**2)/22182432370560000],
        'parent': [0]*4+[-2*gamma*factor, sym.Rational(125, 29403)*snu*factor,
            factor*(4211532830384*sa**2+453603217725*sb**2+8024315950475*sc**2
                    -282191727787200*snu**2)/8872972948224000]}
    for name, row in source.items():
        require(all(sym.expand(a-b) == 0 for a, b in zip(row, expected[name])),
                'Formal independent amplitudes and viscosity satisfy the complete '+name+' law')
    full = list(map(convert, ser.derivative(w, N, ser.add(H, ser.add(N, L)))))
    *_, reached = sp.reached(w, lambda x: ring.to_sympy(ring.convert(x)))
    require(all(sym.expand(v-(n+1)*reached[n+1]) == 0 for n, v in enumerate(full)),
            'Full source agrees with the independent reached-return time recurrence')
    require(all(sym.expand(full[n]-sum(source[k][n] for k in source)) == 0 for n in range(7)),
            'Viscosity, intrinsic motion and both complete parent legs compose exactly')
    return dict(sources={k:list(map(str, v)) for k, v in source.items()},
                full_source=list(map(str, full)),
                relative_modes=[len(set().union(*v)) for v in w],
                scope='Universal formal parameter laws; uniform actual local remainder bounds are analytic')


def main(args):
    report = dict(physical_fixtures=physical_checks(), formal_family=family_checks(),
        scope='Complete physical source identities and local family laws; no full-history payment or new Lean PDE theorem')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete Bernoulli source-evolution checks passed',
                         physical_fixtures=len(report['physical_fixtures']),
                         independent_parameters=['A', 'B', 'C', 'nu'],
                         source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path,
                        default=Path(__file__).with_name('bernoulli_source_evolution_results.json'))
    main(parser.parse_args())
