"""Exact passive fourth-moment defect caused by Fourier truncation.

The positive-rate example is a coupled Galerkin ODE, not an actual
Navier--Stokes/passive PDE history. The genuine passive equation has
the opposite initial fourth-moment rate for the same initial data.
"""
from pathlib import Path
import hashlib
import json

import passive_projection_return as p

f, Q = p.f, p.Q


def need(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def cutoff(v):
    return [{k: a for k, a in component.items() if max(abs(q) for q in k) <= 1}
            for component in v]


def main():
    U = p.vsum(p.sine((0, 1, 0), (1, 0, 0)),
               p.sine((0, 0, 1), (0, 1, 0)),
               p.sine((1, 0, 0), (0, 0, 1)))
    V = p.vsum(U, p.scale(Q(1)/4, p.source(U)))
    p.physical(V)
    p.equal(cutoff(V), V, 'the complete initial field is inside the retained cube')
    adv = p.adv(V, V)
    retained = cutoff(adv)
    residual = p.vsum(adv, p.scale(Q(-1), retained))
    w = [f.mul(f.dot(V, V), v) for v in V]
    need(p.inner(w, adv) == f.ZERO, 'genuine passive transport cancels exactly')
    production = -4*p.inner(w, retained)
    need(production == Q(207)/1024,
         'truncation introduces the stated positive quartic advection defect')
    need(4*p.inner(w, residual) == production,
         'the omitted high outputs supply the entire false passive production')
    diffusion = p.quartic_diffusion(V)
    need(diffusion == Q(23847)/2048, 'complete positive quartic diffusion is retained')
    need(p.inner(V, V) == Q(99)/64, 'the initial energy is explicit')
    ens = -p.inner(V, p.lap(V))
    need(ens == Q(51)/32, 'the initial enstrophy is explicit')
    need(p.inner(V, retained) == p.inner(V, adv) == f.ZERO,
         'both finite and full passive systems retain the L2 cancellation')
    need(p.inner(residual, residual) == Q(51)/4096,
         'the complete omitted passive residual has its exact nonzero norm')
    for nu in (Q(1), Q(2)/7):
        A = 128*nu
        u = p.scale(A, V)
        true_u_rate = p.vsum(p.source(u), p.scale(nu, p.lap(u)))
        true_H_rate = p.vsum(p.scale(Q(-1), p.adv(u, u)), p.scale(nu, p.lap(u)))
        p.equal(p.vsum(true_u_rate, p.scale(Q(-1), p.project(true_H_rate))),
                [{}, {}, {}], 'the actual generated field has zero initial derivative')
        u_rate, H_rate = cutoff(true_u_rate), cutoff(true_H_rate)
        p.equal(p.vsum(u_rate, p.scale(Q(-1), p.project(H_rate))),
                [{}, {}, {}], 'the truncated generated field also passes that initial test')
        scalar = [f.mul(f.dot(u, u), v) for v in u]
        correct, truncated = 4*p.inner(scalar, true_H_rate), 4*p.inner(scalar, H_rate)
        need(correct == -nu*A**4*diffusion,
             'the genuine passive fourth moment decreases at positive viscosity')
        need(truncated == nu*A**4*Q(29145)/2048 and truncated.x > 0,
             'the finite passive fourth moment increases at positive viscosity')
        need(2*p.inner(u, H_rate) == -2*nu*A*A*ens,
             'the same finite passive history still dissipates L2 energy')
    result = {
        'initial_velocity_and_passive': 'A V, V=U+N(U)/4, U=(sin y,sin z,sin x)',
        'truncation': '|k_j|<=1 in each coordinate',
        'positive_viscosity_amplitude': 'A=128 nu for every nu>0',
        'actual_passive_fourth_rate': '-nu A^4 (23847/2048)',
        'Galerkin_passive_fourth_rate': '+nu A^4 (29145/2048)',
        'advective_projection_defect': 'A^5 (207/1024)',
        'L2_rate_both': '-2nu A^2 (51/32)',
        'initial_generated_derivative_both': 0,
        'omitted_passive_residual_norm_squared_before_amplitude': '51/4096',
        'conclusion': 'energy and shared initial-jet checks do not certify a passive PDE history',
        'scope': 'exact Fourier algebra; local PDE/finite-ODE comparison is analytic, not Lean-certified',
        'not_refuted': ['actual passive contraction', 'PPC5', 'full-original-data allowances',
                        'Navier--Stokes regularity'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependency_sha256': {Path(q).name: hashlib.sha256(Path(q).read_bytes()).hexdigest()
                              for q in (p.__file__, f.__file__)},
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
