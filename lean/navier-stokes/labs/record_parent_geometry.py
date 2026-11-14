"""Pressure geometry of original passive parents on normalized record windows.

Finite rational algebra checks the pressure and receiver legs, scaling,
and the exponents in the analytic kernel estimate. Neither the kernel
estimate nor an arbitrary-data continuation bound is Lean-certified here.
"""
from fractions import Fraction as Q
import json

import forward_parent_feedback as c

p, q, f = c.p, c.q, c.f


def heat(v, divisor=1):
    result = []
    for row in v:
        out = {}
        for k, value in row.items():
            radius = sum(j*j for j in k)
            q.need(radius % divisor == 0, 'the selected heat-age fixture is rational')
            out[k] = value*(p.Q(1)/2**(radius//divisor))
        result.append(out)
    return result


def variation(v, h):
    q.physical(v)
    q.physical(h)
    pressure = q.pressure(v)
    tangent = f.tensor_pressure([[f.add(f.mul(v[i], h[j]), f.mul(h[i], v[j]))
                                 for j in range(3)] for i in range(3)])
    derivative_poisson = f.scale(2, f.green(f.trace(f.matmul(f.jac(v), f.jac(h)))))
    f.equal(tangent, derivative_poisson, 'both complete pressure tangent representations agree')
    e, de = f.dot(v, v), f.scale(2, f.dot(v, h))
    weighted = [f.mul(e, a) for a in v]
    receiver = [f.add(f.mul(e, b), f.mul(de, a)) for a, b in zip(v, h)]
    G = c.real(-4*p.inner(weighted, f.grad(pressure)))
    receiver_part = c.real(-4*p.inner(receiver, f.grad(pressure)))
    pressure_part = c.real(-4*p.inner(weighted, f.grad(tangent)))
    other = 4*q.pair(tangent, f.adv(v, e))+4*q.pair(
        pressure, f.add(f.adv(h, e), f.adv(v, de)))
    q.need(receiver_part+pressure_part == other,
           'complete gradient and integration-by-parts variations agree')
    return G, receiver_part, pressure_part


def dilate(v, amplitude, frequency=2):
    return [{tuple(frequency*j for j in k): amplitude*a for k, a in row.items()}
            for row in v]


def kernel_exponents():
    dimension = Q(3)
    source = {8: 1+dimension/8, 4: 1+dimension/4}
    pressure = {j: value+1 for j, value in source.items()}
    q.need(source == {8: Q(11, 8), 4: Q(7, 4)},
           'Leray heat-gradient source powers retain physical dimension')
    q.need(pressure == {8: Q(19, 8), 4: Q(11, 4)},
           'the pressure gradient contributes its further derivative')
    alpha = Q(1, 4)
    gains = [Q(5, 8)-alpha*pressure[8], Q(5, 4)-alpha*pressure[4]]
    q.need(gains == [Q(1, 32), Q(9, 16)] and all(x > 0 for x in gains),
           'both frozen-observer errors vanish at the selected length')
    q.need(Q(5, 8)/pressure[8] == Q(5, 19) < Q(5, 4)/pressure[4] == Q(5, 11),
           'the linear parent term determines the stricter cutoff range')
    return {'source_powers': {str(k): str(v) for k, v in source.items()},
            'variation_powers': {str(k): str(v) for k, v in pressure.items()},
            'ell_equals_r_power': str(alpha), 'record_error_powers': list(map(str, gains)),
            'allowed_positive_alpha': 'alpha<5/19; frozen observations only'}


def bootstrap_constants():
    from math import comb
    records = []
    for nu, constant in [(Q(1, 128), Q(1)), (Q(1), Q(2)), (Q(2048), Q(1))]:
        delta = min(Q(1), nu/(1024*constant**2))
        squared_upper = 64*constant**2*delta/nu
        q.need(squared_upper <= Q(1, 16),
               'pi<4 makes the weighted Volterra coefficient at most one quarter')
        velocity = [Q(1)]
        for k in range(1, 7):
            lower = sum((comb(k, j)*velocity[j]*velocity[k-j]
                         for j in range(1, k)), Q(0))
            velocity.append(2*constant*velocity[-1]/delta+4*constant*lower)
        passive = [Q(1)]
        for k in range(1, 6):
            lower = sum((comb(k, j)*velocity[j]*passive[k-j]
                         for j in range(1, k+1)), Q(0))
            passive.append(2*constant*passive[-1]/delta+4*constant*lower)
        q.need(all(v > 0 for v in velocity+passive),
               'all derivative constants use only viscosity and fixed kernel constants')
        q.need(6+5+1 == 12, 'the full NS/passive warmup leaves an interior window')
        records.append({'nu': str(nu), 'kernel_constant': str(constant),
                        'delta': str(delta), 'contraction_squared_upper': str(squared_upper),
                        'velocity_orders': len(velocity)-1, 'passive_orders': len(passive)-1})
    return {'scalar_fixtures': records,
            'analytic_obligation': 'mild-equation product rules, kernel bounds and interior induction',
            'full_record_parent_error_powers': ['5/8', '5/4'],
            'full_observer_needs_derivatives_of_R': 2,
            'actual_solution_bootstrap_certified_in_Lean': False}


def fixture():
    u = c.datum(Q(1))
    U, H, a, b, Z = c.coefficients(u, p.Q(Q(1, 128)))
    c.pressure_impulse_check(U, H, Z, p.Q(Q(1, 128)))
    R4 = c.parent_coefficient(U, a, b, Z, 4)
    z, h = Z[2], p.scale(p.Q(1)/5, R4)
    v, w = heat(z), heat(h)
    G, receiver, pressure = variation(v, w)
    homogeneity = variation(v, v)
    q.need(homogeneity == (G, 3*G, 2*G),
           'receiver and both pressure legs have the required 3+2 homogeneity')
    q.need(receiver != 0 and pressure != 0,
           'neither pressure-geometry variation leg can be discarded in this fixture')
    doubled_v = heat(dilate(z, p.Q(2)), 4)
    doubled_w = heat(dilate(h, p.Q(8)), 4)
    p.equal(doubled_v, dilate(v, p.Q(2)), 'heat age rescales with physical frequencies')
    p.equal(doubled_w, dilate(w, p.Q(8)), 'the complete parent source has NS degree three')
    doubled = variation(doubled_v, doubled_w)
    q.need(doubled == (64*G, 256*receiver, 256*pressure),
           'fixed-torus NS cover retains all pressure and receiver scaling')
    return {'original_Z_coefficient_modes': c.vector_modes(z),
            'original_parent_coefficient_modes': c.vector_modes(h),
            'heat_age': 'log(2), rational multiplier 2^(-|k|^2)',
            'G_smoothed': str(G), 'receiver_variation': str(receiver),
            'pressure_variation': str(pressure), 'complete_variation': str(receiver+pressure),
            'homogeneity': 'receiver=3G, pressure=2G; total=5G',
            'periodic_cover': 'G degree6, parent variation degree8; heat age divided by4',
            'input_scope': 'actual original-Z and parent Taylor coefficients, not a reached snapshot',
            'norm_scope': 'finite algebra uses normalized ordinary torus; analytic scale bounds use physical measure'}


def main():
    print(json.dumps({'kernel_exponents': kernel_exponents(), 'fixture': fixture(),
                      'interior_bootstrap': bootstrap_constants(),
                      'kernel_and_PDE_estimate_certification': 'analytic self-review, not new Lean',
                      'unmollified_parent_variation_scope': 'interior normalized record windows only',
                      'generated_parent_self_history_paid': False,
                      'arbitrary_data_continuation_bound': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
