#!/usr/bin/env python3
"""A physical Bellman reserve and a complete reciprocal-history payment.

The general pressure estimate, stochastic identification and NS comparison
are analytic. Exact algebra checks the reserve defect and forced/unforced
cellular controls. Saved scalar replay does not regenerate Fourier premises.
The complete physical reference is reproduced by the existing certificate.
No result here is a Lean certificate or an arbitrary-data regularity proof.
"""

from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import sympy as sy

import pressure_history_source as f
import pressure_memory_diffusion as pm
from joint_pressure_return import seed
from pressure_history_certificate import (fixed_tail, initial_controls, pressure_upper,
                                         propagate, rational_upper, root4)
from pressure_prefix_control import require
from reciprocal_pattern_cycles import mode


def exact_reserve():
    nu, delta, D, g, forcing, pressure = sy.symbols(
        'nu delta D g forcing pressure', real=True)
    rate = 2*g-2*nu*D+2*forcing
    factor = 120/(delta*nu)
    defect = factor*rate+pressure
    source = 240/(delta*nu)*(g-(1-delta/2)*nu*D+forcing)
    require(sy.simplify(source-defect-(120*D-pressure)) == 0,
            'Exact Bellman defect retains signed stretching and forcing work')
    require(Q(120)/(Q(1,4)*Q(7,10))*Q(1,64)**2 == Q(75,448),
            'Existing pressure-tail price is the gradient Bellman reserve')
    theta = 2*Q(27)*(26*Q(22,7))**2/(32*Q(1,4)**3)*Q(1,64)**4/Q(1,4)
    require(theta < Q(3,10), 'The small-gradient region is invariant by the physical energy bound')
    z = sy.symbols('z', nonnegative=True)
    require(sy.expand(7*z**8-8*z**7+1
                      -(z-1)**2*sum((j+1)*z**j for j in range(7))) == 0,
            'Exact Young certificate for the L4-to-enstrophy continuation estimate')
    return dict(
        domain='normalized period-2pi torus, mean-zero smooth solenoidal flow; any displayed force is solenoidal, with canonical velocity pressure',
        pressure_bound='||grad p||_4 <= 12 C_A ||grad u||_2^(1/2) ||Delta u||_2^(3/2) <= 120 D',
        storage='R_delta=120 Z/(delta nu), Z=||grad u||_2^2, D=||Delta u||_2^2',
        physical_defect='R_delta_prime+||grad p||_4 <= 240/(delta nu) [g-(1-delta/2)nu D+<grad u,grad force>]',
        invariant_tail='nu=1/4, ||grad u||_2<=1/64, delta=7/10',
        tail_price='75/448',
        same_history='Phi(t)^(1/4)+R_delta(u(t)) <= Phi(s)^(1/4)+R_delta(u(s)) in the invariant unforced region',
        scope='analytic physical inequalities; exact coefficient algebra, not a proof of arbitrary-flow depletion')


def cellular_controls():
    amplitude, nu = Q(1,128), Q(1,4)
    sx, cx = mode((1,0,0), 1, True), mode((1,0,0), 1)
    sy0, cy = mode((0,1,0), 1, True), mode((0,1,0), 1)
    u = [f.scale(f.QQ_I(amplitude), f.mul(sx,cy)),
         f.scale(-f.QQ_I(amplitude), f.mul(cx,sy0)), {}]
    B = f.jac(u)
    p = f.tensor_pressure(f.tensor(u,u))
    pressure = f.grad(p)
    for j in range(3):
        f.equal(f.add(f.adv(u,u[j]),pressure[j]), {}, 'Exact cellular Euler balance')
        f.equal(f.lap(u[j]), f.scale(-2,u[j]), 'Exact cellular viscous eigenvalue')
    Z = Q(str(pm.mean(pm.pair(B,B))))
    D = Q(str(pm.mean(f.dot([f.lap(v) for v in u],[f.lap(v) for v in u]))))
    p4 = Q(str(pm.mean(f.mul(f.dot(pressure,pressure),f.dot(pressure,pressure)))))
    require(Z == amplitude**2 and D == 2*amplitude**2,
            'Complete gradient and dissipation of the physical controls')
    require(p4 == Q(5,64)*amplitude**8 > 0, 'Strictly positive actual pressure L4 cost')
    force = [f.scale(2*f.QQ_I(nu),v) for v in u]
    for j in range(3):
        f.equal(f.add(f.scale(f.QQ_I(nu),f.lap(u[j])),force[j]), {},
                'Diagnostic force maintains the exact steady cellular flow')
    forcing = Q(str(pm.mean(pm.pair(B,f.jac(force)))))
    require(forcing == 2*nu*Z and 2*forcing == 2*nu*D,
            'The force replaces the lost gradient resource')
    initial = seed(f.QQ_I(1))
    norm4 = Q(str(pm.mean(f.mul(f.dot(initial,initial),f.dot(initial,initial)))))
    initial_Z = Q(str(pm.mean(pm.pair(f.jac(initial),f.jac(initial)))))
    omega = f.curl(initial)
    initial_g = Q(str(pm.mean(f.dot(omega,f.matvec(f.jac(initial),omega)))))
    require(norm4 == Q(23,4) and initial_Z == 2 and initial_g == 0,
            'Exact full original resources of the reciprocal benchmark')
    return dict(
        amplitude=str(amplitude), viscosity=str(nu), gradient_energy=str(Z),
        pressure_L4_fourth_power=str(p4), gradient_force_work=str(forcing),
        unforced='u(t)=exp(-2 nu t)u0, p(t)=exp(-4 nu t)p0; the physical reserve pays the full pressure cost',
        forced='u(t)=u0, force=2 nu u0: R_prime=0 while ||grad p||_4>0, so the force-free decrease fails',
        conclusion='The explicit forcing leg is necessary even inside the small-gradient region',
        reciprocal_original=dict(gradient_energy=str(initial_Z), L4_fourth_power=str(norm4), stretching=str(initial_g)))


def complete_benchmark():
    filename = Path(__file__).with_name('pressure_history_certificate_result.json')
    saved = json.loads(filename.read_text())
    rows = saved['intervals']
    require(saved['parameters']['datum'] == '(sin y+sin z,sin x,sin x)'
            and saved['parameters']['nu'] == .25 and len(rows) == 266,
            'The exact original reciprocal datum and complete interval count')
    control, maximum, previous = initial_controls(), 0., None
    reference_dissipation = Q(0)
    gradient_max = Q(2)
    for j, row in enumerate(rows):
        require(row['status'] == 'interval accepted' and Q(row['time']) == Q(j+1,16),
                'All physical intervals are consecutive')
        require(previous is None or previous == row['initial_endpoint_sha256'],
                'Saved endpoint receipts agree; raw endpoint equality was checked in the full run')
        previous = row['final_endpoint_sha256']
        control = propagate(control,row['row'],1/16,1/4)
        require(control == row['control'], 'Every saved scalar control replays exactly')
        upper = pressure_upper(row['row']['reference_phi_upper'],control)
        maximum = max(maximum,upper)
        require(upper == row['actual_phi_upper'] and maximum == row['maximum_actual_phi_upper'],
                'Whole-interval pressure observations retain inherited history')
        final_gradient = rational_upper(Q(row['row']['final_H1'])+Q(control['Y']))
        require(final_gradient == row['actual_final_H1_upper'], 'Exact endpoint gradient replay')
        reference_dissipation += Q(1,16)*Q(row['row']['V2'])**2
        gradient_max = max(gradient_max,(Q(row['row']['reference_H1'])+Q(control['Ymax']))**2)
    require(rows[-1]['tail'] == fixed_tail(final_gradient,maximum), 'Complete physical future handoff')
    require(gradient_max < 3, 'One original-data gradient bound controls every prefix')
    tail = Q(120)/(Q(1,4)*Q(7,10))*Q(final_gradient)**2
    root_stock = root4(Q(maximum))+tail
    fourth_stock = root_stock**4
    require(fourth_stock < Q(327,100) < Q(757,120), 'Sharpened full-lifetime original pressure price')
    require(Q(23,4) < Q(8,5)**4 and fourth_stock < Q(7,5)**4,
            'Conditional transport gives the finite original-data L4 ceiling three')
    dissipation = 2*reference_dissipation+2*Q(control['energy_rhs'])/Q(1,4)+Q(5,3584)
    renewal = 1+Q(1,4)*dissipation
    require(dissipation < Q(66417,100) and renewal < 168,
            'The complete history supplies one signed stretching allowance over every horizon')
    return dict(
        original_datum='(sin y+sin z,sin x,sin x)', viscosity='1/4',
        intervals=len(rows), seam_time='133/8',
        gradient_energy_ceiling='3', total_dissipation_ceiling='66417/100',
        whole_lifetime_pressure_fourth_moment_ceiling='327/100',
        velocity_L4_ceiling='3', ordinary_signed_renewal_allowance='168',
        budget='2 integral_0^t [g(u(s))-g(u0)] ds <= nu integral_0^t D(u(s)) ds+168 on every available same-datum smooth prefix',
        price_derivation='Original finite reference comparison plus R_delta at the certified seam; no reset or unknown-future norm',
        complete_record_sha256=hashlib.sha256(filename.read_bytes()).hexdigest(),
        scope='this periodic datum; NS scaling gives a fixed-ratio family, not all initial amplitudes or arbitrary data',
        trust='analytic/computational with the complete Fourier premises from the original certificate; scalar replay alone does not regenerate them')


if __name__ == '__main__':
    result = dict(reserve=exact_reserve(), physical_controls=cellular_controls(),
                  complete_benchmark=complete_benchmark(),
                  certification='analytic physical estimates and exact algebra; no new Lean declarations or axioms',
                  OPEN='arbitrary-history depletion/payment, and the separate full coupled-caloric higher return',
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(result,indent=2,sort_keys=True))
