"""A fixed-energy actual NS family separates two cutoff-history costs.

The heat shears are exact smooth unforced solutions. Finite identities
check their physical equations and spectral geometry; the time-integral
and Littlewood--Paley arguments are analytic in README.md, not Lean.
This rejects a uniform energy/mean-cutoff upgrade, not a full-datum price.
"""
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

import sympy as s
import passive_projection_return as p

f, Q = p.f, p.Q
PINS = {
    'passive_projection_return.py': '5dcd7988b9b111dbe05b2baf1ab7d5c6a0d1eac7716960f8d4cdc9cde3ba6f8e',
    'pressure_history_source.py': 'd3310b3afa4bdf02edf9eee8f523edfea9b04f51d1e5f27c01e41c01634a6e42',
}


def datum(K, amplitude, heat_q):
    p.need(K >= 4 and K & (K-1) == 0, 'the packet lies in an integer dyadic block')
    m = K//4
    scalar = {}
    for r in range(K, K+m):
        for z in range(1, m+1):
            k = (0, r, z)
            coefficient = Q(amplitude)*Q(heat_q)**(r*r+z*z)/(2*m)
            scalar[k] = coefficient
            scalar[tuple(-x for x in k)] = coefficient
    return [scalar, {}, {}]


def physical_fixture(K, nu, c0):
    amplitude = 16*c0*nu
    u0 = datum(K, amplitude, F(1))
    E0 = p.inner(u0, u0)
    p.need(E0 == Q(128*c0*c0*nu*nu), 'initial kinetic energy is independent of K')
    p.need(sum(u0[0].values(), f.ZERO) == Q(amplitude*K/4),
           'the positive coefficients attain the exact global velocity maximum at zero')
    initial_gradient = -p.inner(u0, p.lap(u0))
    E0q, Z0q = F(str(E0.x)), F(str(initial_gradient.x))
    p.need(K*K*E0q <= Z0q <= F(13, 8)*K*K*E0q,
           'higher initial resources grow despite fixed energy')
    for heat_q in (F(1), F(1, 2)):
        u = datum(K, amplitude, heat_q)
        p.physical(u)
        p.need(not any(p.adv(u, u)), 'the complete nonlinear convection vanishes')
        pressure = f.tensor_pressure(f.tensor(u, u))
        p.need(not pressure and not any(p.source(u)), 'the complete canonical pressure and projected source vanish')
        p.need(not any(p.adv(f.curl(u), u)), 'the actual vorticity stretching is identically zero')
        tangent = [{k:-Q(nu)*sum(x*x for x in k)*a for k,a in row.items()} for row in u]
        p.equal(tangent, p.scale(Q(nu), p.lap(u)), 'every physical heat coefficient solves the full NS equation')
        p.equal(p.project(u), u, 'the shared actual passive field H=u remains solenoidal')
        p.equal(p.vsum(tangent, p.adv(u, u)), p.scale(Q(nu), p.lap(u)),
                'the SAME explicit field solves the original passive equation from H0=u0')
        p.need(p.inner(u, tangent) == Q(nu)*p.inner(u, p.lap(u)),
               'the physical kinetic identity retains viscosity')
        p.need(all(a.x > 0 and not a.y for a in u[0].values()),
               'the maximum remains the sum of all positive coefficients at every tested age')
    for k in u0[0]:
        r2 = sum(x*x for x in k)
        p.need(K*K <= r2 <= F(13, 8)*K*K < F(9, 4)*K*K,
               'every mode lies in the SAME smooth LP plateau, away from cutoff ambiguity')
    return dict(K=K, nu=str(nu), cutoff_constant=str(c0), energy=str(E0.x),
                initial_gradient_energy=str(initial_gradient.x),
                initial_peak=str(amplitude*K/4), active_block_ratio=4,
                convection=0, pressure=0, stretching=0,
                actual_passive_H_equals_u=True, generated_Z=0,
                generated_self_pressure_cost=0)


def scalar_history():
    K, nu, c0 = s.symbols('K nu c0', positive=True)
    logarithm = s.log(4)
    lower = 8*logarithm/(13*nu*K*K)
    upper = logarithm/(nu*K*K)
    for residual in (4*c0*nu*K*s.exp(-s.Rational(13,8)*nu*K*K*lower)-c0*nu*K,
                     4*c0*nu*K*s.exp(-nu*K*K*upper)-c0*nu*K):
        p.need(s.simplify(residual) == 0, 'the two exact exponential envelopes give the stated exit times')
    t, H, T = s.symbols('t H T', positive=True)
    for power in (s.Integer(1), s.Rational(5,2)):
        exact = s.integrate(K**power,(t,0,T))+s.integrate(1,(t,T,H))
        p.need(s.expand(exact-H-(K**power-1)*T) == 0,
               'the complete history includes its unit baseline after the active block cools')
    rows = []
    for root in (2,4,8,16,32):
        k = root*root
        # nu=H=1. Elementary 1<log(4)<2 gives rational bounds.
        excess_mean_upper = F(2*(k-1),k*k)
        excess_regular_lower = F(8,13)*(F(root)-F(1,k*k))
        p.need(excess_mean_upper <= F(2,k), 'the mean excess tends to zero')
        p.need(excess_regular_lower >= F(4*root,13), 'the stronger cost grows at least as sqrt(K)')
        rows.append(dict(K=k, mean_excess_upper=str(excess_mean_upper),
                         stronger_excess_lower=str(excess_regular_lower)))
    return dict(exit_lower='8 log(4)/(13 nu K^2)',exit_upper='log(4)/(nu K^2)',
                exact_cost='int_0^H Lambda^p=H+(K^p-1)T_K when T_K<=H',
                mean_excess='O(K^-1)',stronger_excess='Theta(K^(1/2))',
                rational_bounds=rows)


def main():
    root = Path(__file__).resolve().parent
    for name, pin in PINS.items():
        p.need(hashlib.sha256((root/name).read_bytes()).hexdigest() == pin,
               'the reused full-source checker has its recorded content')
    rows = [physical_fixture(K, nu, c0) for K in (4,8,16)
            for nu,c0 in ((F(1),F(1)),(F(2,7),F(1,8)))]
    print(json.dumps(dict(fixtures=rows,history=scalar_history(),dependency_sha256=PINS,
                         source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                         scope='exact NS heat shears; analytic LP/history comparison, no new Lean theorem',
                         new_amplification_record=False,arbitrary_data_regular=False),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
