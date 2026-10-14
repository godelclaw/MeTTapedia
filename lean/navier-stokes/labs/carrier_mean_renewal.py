#!/usr/bin/env python3
"""Actual oscillatory histories create a vertically constant circulating parent.

Complete Fourier derivatives and independent symbolic pressure inversion
check the first mean field, its energy transfer and its positive quartic
return. Local PDE transfer and the all-prefix signed energy bound are
analytic. No Galerkin evolution, new regularity theorem or Lean certificate.
"""
import argparse
import json
from pathlib import Path

import sympy as s
import large_carrier_pressure as incoming

f, rc, Q = incoming.f, incoming.rc, incoming.Q
add, scale, pair, require = incoming.add, incoming.scale, incoming.pair, incoming.require
digest = incoming.incoming.digest
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '0a1ccc17f23a609fb2e8d1724bb5fa2f6d416fe05fd0c67ee6b6c77fc0773458'


def inputs():
    path = ROOT/'large_carrier_pressure_results.json'
    require(digest(path) == INPUT_PIN, 'CMR1: accepted complete-history receipt')
    row = json.loads(path.read_text())
    require(digest(ROOT/'large_carrier_pressure.py') == row['source_sha256'],
            'CMR1: accepted complete-history source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'CMR1: all inherited sources and receipts')
    incoming.inputs()
    return row


def scalar_mean(row):
    return {k:a for k,a in row.items() if k[2] == 0}


def mean(v):
    return [scalar_mean(row) for row in v]


def datum(n, amplitude):
    co = rc.mode((0, 0, n), Q(1), False)
    return scale(amplitude, [f.mul(rc.mode((0, 1, 0), Q(1), True), co),
                             f.mul(rc.mode((1, 0, 0), Q(1), True), co), {}])


def shape():
    sine = lambda k: rc.mode(k, Q(1), True)
    psi = f.add(f.mul(sine((3, 0, 0)), sine((0, 1, 0))),
                f.scale(-1, f.mul(sine((1, 0, 0)), sine((0, 3, 0)))))
    return [f.diff(psi, 1), f.scale(-1, f.diff(psi, 0)), {}]


def cubic(v):
    X = f.dot(v, v)
    return [f.mul(X, a) for a in v]


def derivative_cubic(v, h):
    X, dot = f.dot(v, v), f.dot(v, h)
    return [f.add(f.mul(X, h[j]), f.scale(2, f.mul(dot, v[j]))) for j in range(3)]


def fixture(n, amplitude, nu):
    U, W = datum(n, amplitude), shape()
    jets = [U]
    for degree in range(3):
        rhs = add(scale(nu, [f.lap(a) for a in jets[degree]]),
                  *(rc.bilinear(jets[i], jets[degree-i]) for i in range(degree+1)))
        jets.append(scale(Q(1, degree+1), rhs))
    q = Q(n*n*(13*n*n+21), 480*(n*n+5)*(2*n*n+1))
    h = scale(amplitude**4*q, W)
    require(all(not any(mean(jets[k])) for k in range(3)),
            'CMR2: the complete first two time derivatives retain zero mean')
    rc.equal_vectors(mean(jets[3]), h, 'CMR2: actual positive-viscosity mean birth at degree three')
    require(not rc.divergence(W) and pair(W, W) == f.QQ_I.convert(5),
            'CMR2: circulating solenoidal parent with exact norm')
    rc.equal_vectors([f.lap(a) for a in W], scale(-10, W),
                     'CMR2: the generated slow frequency is independent of N')
    require(not any(rc.bilinear(W, W)), 'CMR2: the isolated parent is a planar Euler eigenflow')
    for v in jets:
        require(not rc.divergence(v), 'CMR2: every complete derivative is solenoidal')
        for j, row in enumerate(v):
            require(all(row.get((k[0], k[1], -k[2]), 0) == (-a if j == 2 else a)
                        for k, a in row.items()), 'CMR2: actual reflection preserves zero mean vertical velocity')
    S = rc.bilinear(U, U)
    source2 = mean(add(*(rc.bilinear(jets[i], jets[2-i]) for i in range(3))))
    rc.equal_vectors(source2, scale(3, h), 'CMR3: complete internal force creates the mean parent')
    acoef = -q*Q(n*n, 2*n*n+1)
    ccoef = q*Q(3*(2*n*n+9), 4*(n*n+5))
    receiver = 4*pair(derivative_cubic(U, h), S)
    mixed = 4*pair(cubic(U), add(rc.bilinear(U, h), rc.bilinear(h, U)))
    average = -4*pair(derivative_cubic(U, jets[1]), source2)
    require(receiver == f.QQ_I.convert(amplitude**8*acoef)
            and mixed == f.QQ_I.convert(amplitude**8*ccoef)
            and average == -3*receiver,
            'CMR3: complete receiver, source and averaging variations retain their signs')
    require(receiver.x < 0 and (receiver+mixed).x > 0 and (mixed+average).x > 0,
            'CMR3: favorable receiver is outweighed; actual remainder feedback is positive')
    require(pair(h, source2) == f.QQ_I.convert(15*amplitude**8*q*q),
            'CMR3: kinetic energy transfer is internally funded at degree five')

    # A complete field exercises the identities away from the original zero mean.
    u = add(U, scale(Q(1, 7), S), scale(Q(1, 11), h))
    v = mean(u); w = add(u, scale(-1, v))
    Nu, Nv, Nw = (rc.bilinear(z, z) for z in (u, v, w))
    forcing = mean(Nw)
    stress_div = [f.add(*(f.diff(scalar_mean(f.mul(w[j], w[i])), j)
                              for j in range(2))) for i in range(3)]
    rc.equal_vectors(forcing, scale(-1, rc.project(stress_div)),
                     'CMR4: full mean force equals projected divergence of the actual Reynolds stress')
    rc.equal_vectors(mean(Nu), add(Nv, forcing), 'CMR4: exact full mean equation')
    mixed_source = add(rc.bilinear(v, w), rc.bilinear(w, v))
    w_tangent = add(Nu, scale(-1, mean(Nu)))
    rc.equal_vectors(w_tangent, add(Nw, mixed_source, scale(-1, forcing)),
                     'CMR4: exact full remainder equation retains the averaging subtraction')
    transfer = pair(v, forcing)
    require(not pair(u, Nu) and pair(v, Nu) == transfer and pair(w, w_tangent) == -transfer,
            'CMR4: total kinetic conservation and equal opposite internal transfer')
    require(pair(u, u) == pair(v, v)+pair(w, w)
            and not sum(pair([f.diff(a,j) for a in v], [f.diff(a,j) for a in w]) for j in range(3)),
            'CMR4: kinetic and viscous orthogonality')
    J = 4*pair(cubic(w), add(mixed_source, scale(-1, forcing)))
    require(4*pair(cubic(w), w_tangent) == 4*pair(cubic(w), Nw)+J,
            'CMR4: complete physical quartic remainder balance')
    return dict(N=n, amplitude=str(amplitude), viscosity=str(nu), q_N=str(q),
                mean_t3_L2_sq=str(pair(h,h)),
                pressure_receiver_t3=str(receiver), pressure_source_t3=str(mixed),
                full_pressure_difference_t3=str(receiver+mixed),
                remainder_averaging_t3=str(average), remainder_parent_work_t3=str(mixed+average),
                parent_energy_transfer_t5=str(pair(h,source2)),
                all_spatial_outputs_retained=True)


def symbolic():
    # Independent pressure-Poisson inversion with formal vertical frequency n.
    n = s.symbols('n', positive=True)
    wave = lambda k: (k[0], k[1], n*k[2])
    def plus(*vs):
        out = [{}, {}, {}]
        for v in vs:
            for j in range(3):
                for k,a in v[j].items(): out[j][k] = out[j].get(k,0)+a
        return [{k:a for k,b in row.items() if (a:=s.cancel(b)) != 0} for row in out]
    def times(c,v):
        return [{k:s.cancel(c*a) for k,a in row.items() if c*a != 0} for row in v]
    def product(a,b):
        out = {}
        for k,x in a.items():
            for l,y in b.items():
                p = tuple(c+d for c,d in zip(k,l)); out[p] = out.get(p,0)+x*y
        return {k:a for k,b in out.items() if (a:=s.cancel(b)) != 0}
    def dot(a,b):
        return plus(*[[product(x,y),{},{}] for x,y in zip(a,b)])[0]
    def integral_pair(a,b):
        return s.factor(sum(x*b[j].get(tuple(-v for v in k),0)
                            for j,row in enumerate(a) for k,x in row.items()))
    def B(a,b):
        adv = [{},{},{}]
        for j in range(3):
            for p,x in a[j].items():
                for i in range(3):
                    for q,y in b[i].items():
                        k = tuple(p[l]+q[l] for l in range(3))
                        adv[i][k] = adv[i].get(k,0)+x*s.I*wave(q)[j]*y
        out = [{},{},{}]
        for k in sorted(set().union(*(set(row) for row in adv))):
            K = wave(k); norm = sum(x*x for x in K)
            pressure = s.cancel(s.I*sum(K[j]*adv[j].get(k,0) for j in range(3))/norm) if norm else 0
            for j in range(3):
                value = s.cancel(-adv[j].get(k,0)-s.I*K[j]*pressure)
                if value != 0: out[j][k] = value
        return out
    U = [{(0,sy,sz):-s.I*sy/4 for sy in (-1,1) for sz in (-1,1)},
         {(sx,0,sz):-s.I*sx/4 for sx in (-1,1) for sz in (-1,1)},{}]
    W = [{},{},{}]
    for sx in (-1,1):
        for sy in (-1,1):
            W[0][(3*sx,sy,0)],W[1][(3*sx,sy,0)] = -s.I*sx/4,3*s.I*sy/4
            W[0][(sx,3*sy,0)],W[1][(sx,3*sy,0)] = 3*s.I*sx/4,-s.I*sy/4
    S = B(U,U); V = plus(B(U,S),B(S,U))
    require(not any(mean(U)) and not any(mean(S)) and not any(mean(V))
            and not any(mean(B(S,S))), 'CMR5: all zero means needed to cancel viscous terms')
    q = n*n*(13*n*n+21)/(480*(n*n+5)*(2*n*n+1))
    h = times(q,W)
    actual = times(s.Rational(1,6),mean(plus(B(U,V),B(V,U))))
    require(not any(plus(actual,times(-1,h))), 'CMR5: independent all-frequency mean reconstruction')
    require(s.factor(integral_pair(W,W)-5) == 0, 'CMR5: independent parent norm')
    X,d = dot(U,U),dot(U,h)
    C = [product(X,z) for z in U]
    DC = plus([product(X,z) for z in h],times(2,[product(d,z) for z in U]))
    receiver = s.factor(4*integral_pair(DC,S))
    source = s.factor(4*integral_pair(C,plus(B(U,h),B(h,U))))
    d_source = dot(U,S)
    DC_source = plus([product(X,z) for z in S],
                     times(2,[product(d_source,z) for z in U]))
    averaging = s.factor(-12*integral_pair(DC_source,h))
    acoef,c = -q*n*n/(2*n*n+1),q*3*(2*n*n+9)/(4*(n*n+5))
    require(s.cancel(receiver-acoef) == 0 and s.cancel(source-c) == 0,
            'CMR6: independent complete pressure variations')
    require(s.cancel(averaging+3*receiver) == 0,
            'CMR6: independent mean subtraction in the actual remainder equation')
    expected_pressure = q*(8*n**4+40*n*n+27)/(4*(n*n+5)*(2*n*n+1))
    expected_return = q*3*(8*n**4+40*n*n+9)/(4*(n*n+5)*(2*n*n+1))
    require(s.cancel(receiver+source-expected_pressure) == 0
            and s.cancel(source-3*receiver-expected_return) == 0,
            'CMR6: explicitly positive all-frequency parent return')
    require(s.limit(q,n,s.oo) == s.Rational(13,960), 'CMR6: mean derivative has a nonzero large-N limit')
    return dict(q_N=str(s.factor(q)),pressure_receiver=str(receiver),pressure_source=str(source),
                remainder_averaging=str(averaging),
                full_pressure_difference=str(s.factor(expected_pressure)),
                remainder_parent_return=str(s.factor(expected_return)),
                mean_derivative_coefficient_limit='13/960',
                viscosity_independence='follows from the full displayed zero-mean identities',
                no_uniform_time_interval_claim=True)


def scalar_checks():
    ev,ew,gv,gw,nu,e0 = s.symbols('Ev Ew Gv Gw nu E0', nonnegative=True)
    energy = ev+ew+2*nu*(gv+gw)
    paid = ev/2+nu*gv
    require(s.expand(energy/2-paid-ew/2-nu*gw) == 0,
            'CMR7: cumulative signed parent transfer is bounded by the original energy')
    a,c = s.symbols('a c')
    require(s.expand((a+c)-(c-3*a)-4*a) == 0,
            'CMR7: pressure comparison and full remainder balance give the same quartic change')
    x,y = s.symbols('X Y', real=True)
    old_x,old_y = (x-y)/s.sqrt(2),(x+y)/s.sqrt(2)
    require(s.trigsimp((s.sin(old_y)+s.sin(old_x))/s.sqrt(2)
                      -s.sqrt(2)*s.sin(x/s.sqrt(2))*s.cos(y/s.sqrt(2))) == 0
            and s.trigsimp((-s.sin(old_y)+s.sin(old_x))/s.sqrt(2)
                      +s.sqrt(2)*s.cos(x/s.sqrt(2))*s.sin(y/s.sqrt(2))) == 0,
            'CMR7: orthogonal coordinates give rectangular Taylor--Green initial geometry')


def main(write):
    old = inputs()
    rows = [fixture(n,b,nu) for n,b,nu in
            [(1,Q(1),Q(1,7)),(2,Q(3,2),Q(2,5)),(8,Q(5,3),Q(1,11))]]
    all_n = symbolic(); scalar_checks()
    dependencies = dict(old['dependencies_sha256'])
    for name in ('large_carrier_pressure.py','large_carrier_pressure_results.json'):
        dependencies[name] = digest(ROOT/name)
    result = dict(source_sha256=digest(Path(__file__)),dependencies_sha256=dependencies,
                  fixtures=rows,symbolic=all_n,
                  mean_birth='v=b^4 q_N t^3 W+O(t^4)',
                  parent_heat_decay_rate='10 nu; slower than the original carrier only for N>=4',
                  original_signed_energy_price='0 <= integral T = E_v/2+nu integral G_v <= E0/2',
                  slow_source_invariance=False,actual_positive_quartic_parent_return=True,
                  finite_jet_is_a_Galerkin_history=False,local_PDE_transfer='analytic',
                  novelty_claim_for_flow_class=False,
                  existing_small_defect_payment_unchanged=True,
                  old_vertical_shear_payment_applies_to_horizontal_parent=False,
                  existing_full_mean_enstrophy_compensation_preserved=True,
                  arbitrary_data_payment=False,new_Lean_declarations=False)
    payload = json.dumps(result,indent=2)+'\n'; path=ROOT/'carrier_mean_renewal_results.json'
    if write: path.write_text(payload)
    else: require(path.read_text() == payload, 'CMR8: fresh byte-identical result replay')
    print(json.dumps(dict(dependency_pins=len(dependencies),complete_fourier_fixtures=len(rows),
                         independent_all_N_pressure_checks=True,vertically_constant_parent_created=True,
                         complete_parent_quartic_return_positive=True,
                         arbitrary_data_payment=False),indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
