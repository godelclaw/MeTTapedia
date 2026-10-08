#!/usr/bin/env python3
"""Independent full-field and continuous-polynomial payment checks.

The Fourier fixtures are complete NS tangents of declared smooth initial
data. Generated fixtures are separate data, not asserted reached states.
The cosine tests have independent exact integrals; they verify the moment
enclosure rather than assuming a Navier--Stokes trajectory.
"""
from fractions import Fraction as Q
import argparse
import hashlib
import json
from math import comb
from pathlib import Path

import numpy as np
import convex_joint_receiver as cj
import direct_joint_pressure_payment as pay
from pressure_operator_enclosure import Ball, OperatorEnclosure


def physical(amplitudes, viscosity, generated, opposite=False, beta=Q(2, 7)):
    u = cj.w.j.fb.fp.ag.cc.initial(amplitudes, sine=False)
    if generated:
        u = cj.c.addv(u, cj.c.scale(cj.sc(Q(1, 5)), cj.c.nonlinear(u)))
    if opposite:
        u = cj.c.scale(-1, u)
    data = cj.w.j.state(u)
    tangent = cj.c.addv(data['N'], cj.c.scale(cj.sc(viscosity), cj.m.lap(u)))
    pressure = cj.f.tensor_pressure(cj.f.tensor(u, u))
    square = cj.f.dot(u, u)
    rate = 4*cj.pm.pair(cj.w.j.fg.times(square, u), tangent)
    receivers = [cj.receiver(u, tangent, pressure, sign) for sign in (1, -1)]
    mix = {k:sum(row[k] for row in receivers)/2 for k in receivers[0]}
    G = data['M']-data['D']/4
    direct = rate+beta*mix['rate']
    source = 4*(data['P']+beta*mix['P'])-viscosity*(3*data['D']+4*G+3*beta*mix['D'])
    cj.require(G >= 0 and mix['D'] >= 0, 'Complete whole-field and shared-receiver diffusion are nonnegative')
    cj.require(direct == source, 'Independent actual NS tangent identifies the entire direct joint pressure rate')
    return dict(amplitudes=list(map(str, amplitudes)), viscosity=str(viscosity),
                generated_fixture=generated, opposite_phase=opposite,
                full_F=str(data['F']), full_P=str(data['P']), mixed_P=str(mix['P']),
                beta=str(beta), full_stock_rate=str(direct),
                kinetic_energy_rate=str(-2*viscosity*data['Z']),
                scope='Exact full initial field, pressure and viscous tangent; local PDE identification is analytic')


def polynomial(vector):
    enc = OperatorEnclosure(4)
    shape = (enc.fft.n,)*3+(3 if vector else 1,)
    field = np.zeros(shape, dtype=float)
    angles = np.arange(enc.fft.n)*2*np.pi/enc.fft.n
    cosine = np.cos(angles)[:, None, None]
    if vector:
        field[..., 1], field[..., 2] = 2*cosine, -cosine
    else:
        field[..., 0] = cosine
    fields = [Ball(field, 1e-14, True), Ball(field/2, 1e-14, True)]
    squared = pay.vector_square(fields) if vector else pay.scalar_square(fields)
    F = pay.square_polynomial(squared, enc)
    D = pay.square_polynomial([enc.spectral(v, quadratic=True) for v in squared], enc, spectral=True)
    factor = 25 if vector else 1
    for i in range(5):
        exact_F = factor*Q(3, 8)*comb(4, i)*Q(1, 2)**i
        exact_D = factor*Q(1, 2)*comb(4, i)*Q(1, 2)**i
        cj.require(F[i][0] <= exact_F <= F[i][1] and D[i][0] <= exact_D <= D[i][1],
                   'Independent cosine integrals identify all centered quartic and derivative coefficients')
    integral = pay.integrate(F, Q(1))
    cj.require(integral[0] <= factor*Q(363, 640) <= integral[1],
               'Exact whole-interval integral with the centered physical clock')
    return dict(vector_fixture=vector, exact_quartic_factor=str(factor*Q(3, 8)),
                exact_radial_diffusion_factor=str(factor*Q(1, 2)),
                amplitude_polynomial='1+s/2', exact_time_average=str(factor*Q(363, 640)),
                status='All five independent exact coefficients and the continuous integral enclosed')


def checks():
    original = cj.w.j.fb.fp.ag.cc.initial((1, 1, 1), sine=False)
    cosy = cj.w.j.fb.fp.ag.cc.initial((1, 0, 0), sine=False)[0]
    expected = [{}, {}, cj.f.scale(-1, cj.f.mul(cj.f.diff(original[2], 0), cosy))]
    cj.w.j.fb.hr.same(cj.c.nonlinear(original), expected,
                     'The full initial NS nonlinearity is exactly (0,0,sin x cos y)')
    fields = [physical((3, 1, 1), Q(1, 5000), False),
              physical((1, 1, 1), Q(2, 7), True),
              physical((1, 1, 1), Q(2, 7), True, True),
              physical((Q(1, 4), 2, 3), Q(3, 5), True),
              physical((1, 0, 2), Q(1, 3), False),
              physical((1, 1, 1), Q(1, 5000), True, True, Q(1))]
    cj.require(Q(fields[-1]['full_stock_rate']) > 0
               and Q(fields[-1]['kinetic_energy_rate']) < 0,
               'Actual local stock renewal is compatible with decreasing original kinetic energy')
    return dict(status='Independent complete-field, continuous-polynomial and scalar checks passed',
                scalar=pay.scalar_checks(), physical=fields,
                polynomials=[polynomial(False), polynomial(True)],
                consumer_sha256=hashlib.sha256(Path(pay.__file__).read_bytes()).hexdigest(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                dependencies_sha256=cj.dependencies(),
                scope='Exact finite fields and explicit arithmetic checks; physical history transfer is analytic, not Lean')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--out')
    a = p.parse_args()
    result = checks()
    if a.out:
        Path(a.out).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
