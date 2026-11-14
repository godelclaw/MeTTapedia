"""First self-feedback of the original NS passive remainder, with its parents.

Complete rational time coefficients retain all Fourier outputs. A separate
pressure-impulse recurrence checks the reconstructed remainder. The local
PDE transfer is analytic; no later-time sign, cascade or history payment is
certified by this finite calculation.
"""
from fractions import Fraction as Q
import json

import passive_projection_return as p
import passive_pressure_heat_return as h
import pressure_return_signs as r
import quartic_pressure_class as q

f = p.f


def datum(eps):
    left, right = (-1, 1, -1), (1, 1, 1)
    base = [f.add(q.mode((1, 1, 0), Q(left[j]), False),
                  q.mode((1, -1, 0), Q(right[j]), False)) for j in range(3)]
    perturbation = [q.mode((0, 1, 0), Q(1), True),
                    q.mode((0, 0, 1), Q(1), True),
                    q.mode((1, 0, 0), Q(1), False)]
    return q.vector_add(base, q.vector_scale(eps, perturbation))


def vector_modes(v):
    return len(set().union(*v))


def real(value):
    q.need(not value.y, 'the complete scalar coefficient is real')
    return Q(str(value.x))


def coefficients(u, nu):
    """Coefficients of t^j, rather than unnormalized time derivatives."""
    U, H = [u], [u]
    for n in range(5):
        convection = p.vsum(*(p.adv(U[j], U[n-j]) for j in range(n+1)))
        transport = p.vsum(*(p.adv(U[j], H[n-j]) for j in range(n+1)))
        U.append(p.scale(p.Q(1)/(n+1), p.vsum(
            p.scale(nu, p.lap(U[n])), p.scale(-p.Q(1), p.project(convection)))))
        H.append(p.scale(p.Q(1)/(n+1), p.vsum(
            p.scale(nu, p.lap(H[n])), p.scale(-p.Q(1), transport))))
        p.physical(U[-1])
    a = [p.project(v) for v in H]
    b = [p.vsum(v, p.scale(-p.Q(1), w)) for v, w in zip(H, a)]
    Z = [p.vsum(v, p.scale(-p.Q(1), w)) for v, w in zip(U, a)]
    for v in Z:
        p.physical(v)
    return U, H, a, b, Z


def pressure_impulse_check(U, H, Z, nu):
    """Solve D(H-u)=grad p directly, independently of the H recurrence."""
    discrepancy = [[{}, {}, {}]]
    for n in range(5):
        stress = [[f.add(*(f.mul(U[j][i], U[n-j][k]) for j in range(n+1)))
                   for k in range(3)] for i in range(3)]
        pressure = f.tensor_pressure(stress)
        transport = p.vsum(*(p.adv(U[j], discrepancy[n-j]) for j in range(n+1)))
        discrepancy.append(p.scale(p.Q(1)/(n+1), p.vsum(
            f.grad(pressure), p.scale(nu, p.lap(discrepancy[n])),
            p.scale(-p.Q(1), transport))))
        p.equal(discrepancy[-1], p.vsum(H[n+1], p.scale(-p.Q(1), U[n+1])),
                'the entire pressure impulse agrees before projection')
        p.equal(p.scale(-p.Q(1), p.project(discrepancy[-1])), Z[n+1],
                'pressure impulse reconstructs every original-Z coefficient')


def parent_coefficient(U, a, b, Z, n):
    transported = [p.adv(a[j], Z[n-j]) for j in range(n+1)]
    gradient_returns = [[f.add(*(f.mul(f.diff(U[j][i], k), b[n-j][i])
                               for i in range(3))) for k in range(3)]
                        for j in range(n+1)]
    return p.scale(-p.Q(1), p.project(p.vsum(*transported, *gradient_returns)))


def scalar_coefficients(z):
    """All pressure and speed legs through degree three are retained."""
    pressure, speed = [], []
    for n in range(4):
        speed.append(f.add(*(f.dot(z[j], z[n-j]) for j in range(n+1))))
        stress = [[f.add(*(f.mul(z[j][i], z[n-j][k]) for j in range(n+1)))
                   for k in range(3)] for i in range(3)]
        pressure.append(f.tensor_pressure(stress))
    transport = {(j, k): f.adv(z[j], speed[k])
                 for j in range(4) for k in range(4-j)}
    G = [sum((4*q.pair(pressure[j], transport[k, n-j-k])
              for j in range(n+1) for k in range(n+1-j)), Q(0)) for n in range(4)]
    F = [sum((q.pair(speed[j], speed[n-j]) for j in range(n+1)), Q(0))
         for n in range(4)]
    return G, F


def fixture(eps, nu):
    u = datum(eps)
    q.physical(u)
    U, H, a, b, Z = coefficients(u, p.Q(nu))
    pressure_impulse_check(U, H, Z, p.Q(nu))
    K = r.generated_coefficient(u)
    p.equal(Z[0], [{}, {}, {}], 'the original remainder has no prepared component')
    p.equal(Z[1], [{}, {}, {}], 'the first original-remainder coefficient is zero')
    p.equal(Z[2], p.scale(-p.Q(1)/2, K), 'the second coefficient is minus K/2')
    low = r.physical_jets(u, p.Q(nu))
    for n, factorial in [(1, 1), (2, 2), (3, 6)]:
        p.equal(p.scale(p.Q(factorial), Z[n]), low[n-1],
                'the independent lower actual-derivative recurrence agrees')
    for n in range(5):
        self_source = p.scale(-p.Q(1), p.project(p.vsum(
            *(p.adv(Z[j], Z[n-j]) for j in range(n+1)))))
        parent = parent_coefficient(U, a, b, Z, n)
        diffusion = p.scale(p.Q(nu), p.lap(Z[n]))
        p.equal(p.scale(p.Q(n+1), Z[n+1]), p.vsum(self_source, parent, diffusion),
                'every complete remainder coefficient retains the parent source')
        if n < 4:
            p.equal(self_source, [{}, {}, {}], 'quadratic self-feedback has not started')
    self_source = p.source(Z[2])
    parent = parent_coefficient(U, a, b, Z, 4)
    diffusion = p.scale(p.Q(nu), p.lap(Z[4]))
    G, F = scalar_coefficients(Z[2:6])
    base, derivative = h.direct(Z[2], Z[5])
    q.need(real(base) == G[0], 'direct and polynomial pressure work agree')
    q.need(real(h.direct(Z[2], Z[3])[1]) == G[1],
           'the full first pressure variation is independently recovered')
    channels = {name: real(h.direct(Z[2], p.scale(p.Q(1)/5, v))[1])
                for name, v in [('self', self_source), ('parent', parent),
                                ('diffusion', diffusion)]}
    q.need(sum(channels.values(), Q(0)) == real(derivative),
           'all differentiated pressure channels sum exactly')
    q.need(channels['self'] == real(h.direct(K, p.source(K))[1])/320,
           'the first autonomous self-feedback has its exact universal factor')
    mixed = G[3]-real(derivative)
    q.need(G[3] == sum(channels.values(), Q(0))+mixed,
           'lower-history mixed pressure terms are retained as well')
    if eps == 1:
        bounds = {'self': (-50536, -50535), 'parent': (307875, 307876),
                  'diffusion': (575, 576), 'mixed': (195983, 195984),
                  'total': (453898, 453899)}
        values = {**channels, 'mixed': mixed, 'total': G[3]}
        for name, (lo, hi) in bounds.items():
            q.need(Q(lo, 1000) < values[name] < Q(hi, 1000),
                   'the stated first-feedback channel enclosure is exact')
        q.need(all(v < 0 for v in G[:3]) and G[3] > 0,
               'early depletion and the opposed higher coefficient are distinguished')
    else:
        q.need(eps == 0 and G[0] == 0 and G[1] < 0 < G[3],
               'the two-dimensional base is a calibration, not the 3D claim')
    return {'eps': str(eps), 'normalized_viscosity': str(nu),
            'G_Z_t10_through_t13': list(map(str, G)),
            'F_Z_t8_through_t11': list(map(str, F)),
            'G_t13_sources': {k: str(v) for k, v in channels.items()},
            'G_t13_mixed_lower_history': str(mixed),
            'Z_modes': [vector_modes(v) for v in Z],
            'pressure_impulse_all_five_orders': 'PASS',
            'complete_original_parent_all_five_orders': 'PASS'}


def main():
    fixtures = [fixture(eps, Q(1, 128)) for eps in (Q(0), Q(1))]
    print(json.dumps({'fixtures': fixtures,
                      'general_first_self_coefficient': 'DG(K)[N(K)]/320 at t^13',
                      'continuum_transfer': 'analytic local NS, not new Lean',
                      'later_sign_reversal_proved': False,
                      'repeated_cascade_constructed': False,
                      'original_data_payment_refuted': False,
                      'arbitrary_data_payment': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
