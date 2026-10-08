#!/usr/bin/env python3
"""Exact intrinsic pressure-covariance feedback in actual unforced NS.

Checks a complete solenoidal periodic datum, its canonical pressure and
independent full functional derivatives. A higher periodic sublattice keeps
every retained parent absent in the actual local evolution. Positive-viscosity
covariance growth refutes permanent intrinsic damping, while signed quartic
pressure work depletes and ordinary enstrophy grows. A separate all-time
cellular calibration prices its positive observer source from original data.

The local PDE and sublattice-invariance arguments are analytic in README.md,
not new Lean certificates. Reachability from the initially empty-tail coupled
family, a singularity and failure of a finite original-data payment are not
asserted.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import finer_pressure_geometry as fg

fp, f, c, m, hr, pm = fg.fp, fg.f, fg.c, fg.m, fg.hr, fg.pm
sc, require, mat = fg.sc, fg.require, fg.mat


def data(r):
    pi = fg.pressure(r)
    square = f.dot(r, r)
    energy = pm.energy(r)
    require(energy > 0, 'The optimizing mean is used only at positive energy')
    mu = fg.mean(f.mul(square, pi))/energy
    q = f.add(pi, {f.ORIGIN: sc(-mu)})
    z = fg.times(q, r)
    B, Dz = pm.energy(z), pm.gradient_pair(z, z)
    require(pm.pair(z, r) == 0, 'The optimizing mean is retained exactly')
    return pi, square, energy, mu, q, z, B, Dz


def derivative(r, tangent, state):
    pi, square, energy, mu, q, z, B, Dz = state
    pit = f.tensor_pressure(mat.symmetric_product(r, tangent))
    energy_prime = 2*pm.pair(r, tangent)
    mu_prime = (fg.mean(f.add(f.scale(2, f.mul(f.dot(r, tangent), pi)),
                             f.mul(square, pit)))-mu*energy_prime)/energy
    zt = c.addv(fg.times(q, tangent),
                fg.times(f.add(pit, {f.ORIGIN: sc(-mu_prime)}), r))
    rate = 2*pm.pair(z, zt)
    direct = 2*fg.mean(f.add(f.mul(f.dot(r, tangent), f.mul(q, q)),
                             f.mul(square, f.mul(q, pit))))
    require(rate == direct,
            'Independent entire covariance derivatives; mean term cancels correctly')
    return rate, mu_prime


def dilated(r, n):
    return [{tuple(n*i for i in k): v for k, v in row.items()} for row in r]


def curl(r):
    gradient = [pm.derivative(r, j) for j in range(3)]
    return [f.add(gradient[(i+1) % 3][(i+2) % 3],
                  f.scale(-1, gradient[(i+2) % 3][(i+1) % 3]))
            for i in range(3)]


def cellular_source(finer):
    u = c.scale(sc(Q(1, 2)), c.addv(
        fp.gp.ap.wave((2, 2, 0), (1, -1, 0), sine=True),
        fp.gp.ap.wave((2, -2, 0), (1, 1, 0), sine=True)))
    hr.same(finer(u), u, 'The calibration has no retained parent')
    hr.same(c.nonlinear(u), [{}, {}, {}], 'The complete projected nonlinear term vanishes')
    hr.same(m.lap(u), c.scale(-8, u), 'The entire cell has its exact heat decay')
    state = data(u)
    B, Dz = state[-2:]
    heat = derivative(u, m.lap(u), state)[0]
    require(B == Q(1, 64) and Dz == 40*B and heat == -48*B,
            'Complete actual pressure-covariance and joint diffusion rates')
    require(fp.pressure(u) == 0, 'Signed quartic pressure work vanishes throughout')
    source = heat+2*Dz
    require(source == 32*B > 0 and heat+Dz == -8*B < 0,
            'Positive full observer source is distinct from failed half-diffusion damping')
    require(Q(2, 3)*heat+source == 0,
            'One original covariance stock pays the complete net observer source')
    return dict(
        velocity='A exp(-2 nu n^2 t)(sin(nx)cos(ny),-cos(nx)sin(ny),0), integer n>=2',
        pressure='A^2 exp(-4 nu n^2 t)(cos(2nx)+cos(2ny))/4',
        variance='B=A^6 exp(-12 nu n^2 t)/64',
        joint_diffusion='||grad z||2^2=10 n^2 B',
        complete_source='Bprime+2nu||grad z||2^2=8nu n^2 B>0 for A!=0',
        half_diffusion_gap='Bprime+nu||grad z||2^2=-2nu n^2 B<=0',
        signed_pressure_work='0 throughout the entire actual history',
        net_source_reserve='R_S=2B/3; R_Sprime+8nu n^2 B=0',
        variance_bill_reserve='R_B=4B/(15nu^2 n^2); R_Bprime+(16/(5nu))wB<=0',
        initial_variance_bill='A^6/(240nu^2 n^2)',
        exact_n2_unit=dict(B=str(B), Dz=str(Dz), heat_rate=str(heat), source=str(source)),
        scope='Exact all-amplitude cellular calibration and analytic scaling; not a coupled-family payment theorem.')


def feedback_example(finer, legs):
    seed = fp.evaluate_vector(legs, (3, 1, 1, Q(1, 18), Q(1, 12), Q(1, 12)))
    tail = m.symmetrize(fp.gp.ap.wave((3, 2, 1), (2, -3, 0), sine=True))
    psi = c.addv(seed, tail)
    f.equal(f.add(*(pm.derivative(psi, j)[j] for j in range(3))), {},
            'Exact incompressibility of the whole physical datum')
    for row in psi:
        require(f.ORIGIN not in row, 'Exact mean-zero datum')
        for k, z in row.items():
            other = row.get(tuple(-i for i in k), sc(0))
            require(other.x == z.x and other.y == -z.y, 'Exact reality of every Fourier mode')
    hr.same(finer(psi), psi, 'The unit datum has no retained parent')
    state = data(psi)
    intrinsic = derivative(psi, c.nonlinear(psi), state)[0]
    heat = derivative(psi, m.lap(psi), state)[0]
    if intrinsic < 0:
        psi = c.scale(-1, psi)
        state = data(psi)
        intrinsic = -intrinsic
    require(intrinsic > 0, 'Complete intrinsic nonlinear covariance production survives')
    nu, n = Q(1, 5000), 3
    B, Dz = state[-2:]
    threshold = nu*n*max(abs(heat+Dz), abs(heat))/intrinsic
    amplitude = threshold.numerator//threshold.denominator+2
    rate = amplitude**6*(nu*n*n*heat+amplitude*n*intrinsic)
    gap = amplitude**6*(nu*n*n*(heat+Dz)+amplitude*n*intrinsic)
    require(amplitude == 7 and rate > 0 and gap > 0,
            'Explicit finite-amplitude positive-viscosity intrinsic failure')
    trial = c.scale(amplitude, dilated(psi, n))
    hr.same(finer(trial), trial, 'Every dilated mode avoids the entire retained parent')
    nonlinearity = c.nonlinear(trial)
    hr.same(finer(nonlinearity), nonlinearity,
            'Every nonlinear output also avoids the retained parent')
    actual = data(trial)
    require(actual[-2] == amplitude**6*B and actual[-1] == amplitude**6*n*n*Dz,
            'Independent complete covariance and diffusion scaling')
    tangent = c.addv(c.scale(sc(nu), m.lap(trial)), nonlinearity)
    require(derivative(trial, tangent, actual)[0] == rate,
            'Complete actual physical derivative independently matches the scaling law')
    work = fp.pressure(trial)
    F = fg.mean(f.mul(actual[1], actual[1]))
    Fprime = 4*pm.pair(m.cubic_velocity(trial), tangent)
    D = pm.energy(f.grad(actual[1]))
    M = sum(pm.pair(fg.times(actual[1], pm.derivative(trial, j)),
                    pm.derivative(trial, j)) for j in range(3))
    require(Fprime == 4*work-4*nu*M-2*nu*D,
            'The complete actual signed-pressure/quartic balance is retained')
    require(work < 0 and Fprime < 0 and rate > 0,
            'Covariance grows while signed pressure and quartic growth deplete')
    require(5*(1+F)*rate-3*actual[-2]*Fprime > 0,
            'The weighted covariance bill also initially grows')
    physical = fg.field_check(trial, nu, 'actual_parent_free_datum', finer)
    require(Q(physical['Bprime']) == rate and
            Q(physical['Bprime_terms']['local_parent']) == 0,
            'Independent complete material source agrees and has no retained parent')
    Z = pm.gradient_pair(trial, trial)
    g = pm.pair(c.scale(-1, m.lap(trial)), nonlinearity)
    visc = nu*pm.energy(m.lap(trial))
    omega, omega_prime = curl(trial), curl(tangent)
    stretching = fg.mean(f.add(*(f.mul(f.mul(omega[i], omega[j]),
                                      pm.derivative(trial, j)[i])
                                for i in range(3) for j in range(3))))
    require(pm.energy(omega) == Z and stretching == g,
            'Independent complete vorticity energy and stretching identification')
    require(2*pm.pair(omega, omega_prime) == 2*(g-visc) > 0,
            'Actual enstrophy initially increases despite quartic pressure depletion')
    require(2*pm.pair(trial, tangent) == -2*nu*Z < 0,
            'The same actual unforced flow loses total kinetic energy')
    opposite = c.scale(-1, trial)
    hr.same(c.nonlinear(opposite), nonlinearity,
            'Opposite initial velocity has the same complete quadratic nonlinearity')
    negative_state = data(opposite)
    f.equal(negative_state[0], actual[0], 'Opposite phase retains the whole canonical pressure')
    require(negative_state[3] == actual[3] and negative_state[-2:] == actual[-2:],
            'Weighted mean, covariance and joint diffusion do not distinguish the phases')
    opposite_tangent = c.addv(c.scale(sc(nu), m.lap(opposite)), nonlinearity)
    opposite_rate = derivative(opposite, opposite_tangent, negative_state)[0]
    require(opposite_rate == amplitude**6*(nu*n*n*heat-amplitude*n*intrinsic) < 0,
            'Independent opposite-phase covariance derivative retains all responses')
    opposite_work = fp.pressure(opposite)
    opposite_Fprime = 4*pm.pair(m.cubic_velocity(opposite), opposite_tangent)
    require(opposite_work == -work > 0 and opposite_Fprime == -4*work-4*nu*M-2*nu*D > 0,
            'Opposite phase increases the fourth moment while covariance decreases')
    opposite_omega_prime = curl(opposite_tangent)
    require(2*pm.pair(c.scale(-1, omega), opposite_omega_prime) == 2*(-g-visc) < 0,
            'Opposite phase depletes actual enstrophy while quartic pressure work grows')
    return dict(
        complete_material_source=physical,
        nonlinear_rate=str(intrinsic), unit_heat_rate=str(heat),
        unit_B=str(B), unit_Dz=str(Dz),
        amplitude=amplitude, dilation=n, nu=str(nu),
        Bprime=str(rate), half_diffusion_gap=str(gap),
        initial_energy=str(pm.energy(trial)), actual_B=str(actual[-2]), actual_Dz=str(actual[-1]),
        signed_pressure_work=str(work), fourth_moment=str(F), fourth_moment_prime=str(Fprime),
        vorticity_energy=str(Z), vorticity_stretching=str(g),
        vorticity_dissipation=str(visc), vorticity_energy_prime=str(2*(g-visc)),
        kinetic_energy_prime=str(-2*nu*Z), weighted_variance_prime_positive=True,
        opposite_phase=dict(Bprime=str(opposite_rate), signed_pressure_work=str(opposite_work),
                            fourth_moment_prime=str(opposite_Fprime),
                            vorticity_energy_prime=str(2*(-g-visc)),
                            kinetic_energy_prime=str(-2*nu*Z),
                            interpretation='The same initial pressure, covariance, diffusion and unsigned direction densities have opposite signed quartic and vorticity work.'),
        unit_field=[{','.join(map(str, k)): [str(z.x), str(z.y)] for k, z in row.items()}
                    for row in psi],
        scope='Complete exact field; actual short-time PDE transfer and sublattice invariance are analytic. Special coupled-family reachability and a singularity are not asserted.')


if __name__ == '__main__':
    finer, legs, shapes = fp.geometry()
    result = dict(feedback=feedback_example(finer, legs), calibration=cellular_source(finer),
                  scope='Permanent intrinsic covariance damping fails; finite original-data signed-history payment remains open. No new Lean declarations.')
    root = Path(__file__).resolve().parent
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    dependencies = {}
    for module in tuple(sys.modules.values()):
        name = getattr(module, '__file__', None)
        if not name:
            continue
        path = Path(name).resolve()
        if path.parent == root and path != Path(__file__).resolve():
            dependencies[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    result['dependencies_sha256'] = dict(sorted(dependencies.items()))
    print(json.dumps(result, indent=2))
