"""Actual fourth-order velocity increments and their surviving pressure work.

Exact Fourier identities check the full physical tangent and both joint
pressure legs. The fixed-kernel class test and local NS transfer are
analytic in README.md, not new Lean certificates or a renewal payment.
"""
import itertools
import json
from fractions import Fraction as Q
from functools import lru_cache

import sympy as s
import quartic_pressure_class as q

f = q.f
ONE = {f.ORIGIN: f.ZERO+1}


def corr(a, b):
    """Integral a(x+r)b(x) dx, retaining its complete separation spectrum."""
    return {k: c*b[tuple(-j for j in k)] for k, c in a.items()
            if tuple(-j for j in k) in b}


def structure(v):
    e = f.dot(v, v)
    z = [f.mul(e, a) for a in v]
    M = f.tensor(v, v)
    return f.add(f.scale(2*q.pair(e, e), ONE),
                 f.scale(2, corr(e, e)),
                 *(f.scale(4, corr(a, a)) for row in M for a in row),
                 *(f.scale(-4, f.add(corr(a, b), corr(b, a)))
                   for a, b in zip(z, v)))


def variation(v, w):
    e, et = f.dot(v, v), f.scale(2, f.dot(v, w))
    z = [f.mul(e, a) for a in v]
    zt = [f.add(f.mul(et, a), f.mul(e, b)) for a, b in zip(v, w)]
    M = f.tensor(v, v)
    Mt = [[f.add(f.mul(w[i], v[j]), f.mul(v[i], w[j]))
           for j in range(3)] for i in range(3)]
    return f.add(f.scale(4*q.pair(e, et), ONE),
                 f.scale(2, f.add(corr(et, e), corr(e, et))),
                 *(f.scale(4, f.add(corr(Mt[i][j], M[i][j]),
                                     corr(M[i][j], Mt[i][j])))
                   for i in range(3) for j in range(3)),
                 *(f.scale(-4, f.add(corr(zt[i], v[i]), corr(z[i], w[i]),
                                      corr(w[i], z[i]), corr(v[i], zt[i])))
                   for i in range(3)))


class Increments:
    """Expand products of actual increments through spatial correlations."""
    def __init__(self, fields):
        self.fields = fields

    @lru_cache(None)
    def product(self, indices):
        if not indices:
            return ONE
        return f.mul(self.fields[indices[0]], self.product(indices[1:]))

    def value(self, indices):
        m = len(indices)
        terms = []
        for mask in range(2**m):
            first = tuple(sorted(indices[j] for j in range(m) if mask & (1 << j)))
            second = tuple(sorted(indices[j] for j in range(m) if not mask & (1 << j)))
            terms.append(f.scale(-1 if len(second) % 2 else 1,
                                  corr(self.product(first), self.product(second))))
        return f.add(*terms)

    def weighted_integral(self, indices, weight_x):
        result = Q(0)
        for mask in range(2**len(indices)):
            first = tuple(sorted(indices[j] for j in range(len(indices)) if mask & (1 << j)))
            second = tuple(sorted(indices[j] for j in range(len(indices)) if not mask & (1 << j)))
            result += (-1 if len(second) % 2 else 1)*q.pair(
                weight_x, self.product(first))*q.mean(self.product(second))
        return result


def seed():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    N = q.source(U, q.pressure(U))
    # The sign-reversed cyclic fixture from quartic_pressure_class.
    return q.vector_scale(-1, q.vector_add(U, q.vector_scale(Q(1, 4), N)))


def matrix_pair(A, B):
    return sum(A[i][j]*B[i][j] for i in range(3) for j in range(3))


def fejer(order, shift):
    out = {}
    for k in itertools.product(range(-order, order+1), repeat=3):
        c = Q(1)
        for j in k:
            c *= 1-Q(abs(j), order+1)
        if sum(a*b for a, b in zip(k, shift)) % 2:
            c = -c
        out[k] = f.ZERO+c
    return f.add(ONE, out)


def fold(a, N, amplitude=1):
    return {tuple(N*j for j in k): amplitude*c for k, c in a.items()}


def value_at_half_period(a, shift):
    result = sum((c*(-1 if sum(j*r for j, r in zip(k, shift)) % 2 else 1)
                  for k, c in a.items()), f.ZERO)
    q.need(result.y == 0, 'the complete physical separation observation is real')
    return Q(str(result.x))


def diagonal_fejer_pair(a, order):
    """Pair 1+the diagonal Fejer approximate identity with a finite field.

    Only the field's support contributes; the kernel is not truncated.
    """
    result = q.mean(a)
    for k, c in a.items():
        weight = Q(1)
        for j in k:
            weight *= max(Q(0), 1-Q(abs(j), order+1))
        q.need(c.y == 0, 'the separation field has real Fourier coefficients')
        result += Q(str(c.x))*weight
    return result


def check():
    v = seed()
    q.physical(v)
    p = q.pressure(v)
    N = q.source(v, p)
    lap = list(map(f.lap, v))
    adv = [f.scale(-1, f.adv(v, row)) for row in v]
    force_p = [f.scale(-1, row) for row in f.grad(p)]
    e = f.dot(v, v)
    S4 = structure(v)
    hN, hH, hp, ht = (variation(v, w) for w in (N, lap, force_p, adv))
    f.equal(hN, f.add(hp, ht), 'the full pair production retains pressure and transport')
    gradients = [[f.diff(a, j) for j in range(3)] for a in v]
    fields = v+[p]+[a for row in gradients for a in row]
    inc = Increments(fields)
    S4_direct = f.add(*(inc.value((i, i, j, j))
                        for i in range(3) for j in range(3)))
    f.equal(S4, S4_direct, 'direct increment expansion agrees with the moment correlations')
    S5 = [f.add(*(inc.value((i, i, j, j, ell))
                 for i in range(3) for j in range(3))) for ell in range(3)]
    f.equal(ht, f.scale(-1, q.divergence(S5)),
            'the complete separation transport is the divergence of the fifth increment')
    hp_direct = f.scale(8, f.add(*(inc.value((3, i, j, 4+3*i+j))
                                  for i in range(3) for j in range(3))))
    f.equal(hp, hp_direct,
            'pressure survives as eight times the joint pressure-strain increment')
    joint = Increments(fields+list(f.grad(p)))
    joint_records = []
    for weight_x in [f.add(f.scale(2, ONE), q.mode((1, 1, 0), Q(1)),
                           q.mode((1, 0, 0), Q(1, 3), True)),
                     f.add(f.scale(2, ONE), q.mode((2, 0, 0), Q(1)))]:
        direct_pressure = -4*sum(joint.weighted_integral((i, i, j, 13+j), weight_x)
                                 for i in range(3) for j in range(3))
        strain_pressure = 8*sum(joint.weighted_integral((3, i, j, 4+3*i+j), weight_x)
                                for i in range(3) for j in range(3))
        weight_pressure = 4*sum(joint.weighted_integral((3, i, i, j), f.diff(weight_x, j))
                                for i in range(3) for j in range(3))
        q.need(direct_pressure == strain_pressure+weight_pressure,
               'a general joint weight retains its common-gradient pressure term')
        joint_records.append({'direct': str(direct_pressure), 'strain': str(strain_pressure),
                              'weight_gradient': str(weight_pressure)})
    q.need(any(row['weight_gradient'] != '0' for row in joint_records),
           'the joint pressure-weight complement is genuinely nonzero')
    D4 = f.add(*(f.scale(4, inc.value((ell, ell, 4+3*i+j, 4+3*i+j)))
                 for ell in range(3) for i in range(3) for j in range(3)),
               *(f.scale(8, inc.value((i, ell, 4+3*i+j, 4+3*ell+j)))
                 for i in range(3) for ell in range(3) for j in range(3)))
    f.equal(hH, f.scale(-1, D4),
            'synchronous physical viscosity is the complete nonnegative quartic cost')
    # Quadratic pressure cancellation does not extend to the quartic trace.
    pressure2 = f.add(f.scale(4*sum(q.pair(a, b) for a, b in zip(v, force_p)), ONE),
                      *(f.scale(-2, f.add(corr(a, b), corr(b, a)))
                        for a, b in zip(v, force_p)))
    f.equal(pressure2, {}, 'the full quadratic pressure pairing vanishes at every separation')
    E, F = q.mean(e), q.pair(e, e)
    M = [[q.pair(a, b) for b in v] for a in v]
    MN = [[q.pair(N[i], v[j])+q.pair(v[i], N[j]) for j in range(3)]
          for i in range(3)]
    MH = [[q.pair(lap[i], v[j])+q.pair(v[i], lap[j]) for j in range(3)]
          for i in range(3)]
    q.need(M == [[Q(33, 64) if i == j else Q(0) for j in range(3)]
                 for i in range(3)] and not any(x for row in MN for x in row),
           'global covariance is isotropic and its complete Euler derivative vanishes')
    q.need(q.mean(S4) == 2*F+2*E*E+4*matrix_pair(M, M) == Q(111459, 8192),
           'the independent-pair formula retains the full global covariance')
    G4 = 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, N))
    Eheat = 2*sum(q.pair(a, b) for a, b in zip(v, lap))
    heat4 = 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, lap))
    q.need((E, F, G4, -heat4) ==
           (Q(99, 64), Q(46119, 16384), Q(1, 64), Q(23847, 2048)) and
           2048*G4+heat4 > 0 > Eheat,
           'the same actual positive-viscosity datum gains L4 while losing kinetic energy')
    q.need(q.mean(hN) == 2*G4 == Q(1, 32) and
           q.mean(hH) == 2*heat4+4*E*Eheat+8*matrix_pair(M, MH) == -Q(57507, 1024),
           'both full NS moment derivatives match the pair calculation')
    q.need(q.independent_variation(v)[0] == s.Rational(G4),
           'an independent Fourier engine verifies the canonical quartic pressure work')
    # For any nu>0, actual initial u=2048 nu v has pair derivative
    # nu*(2048 nu)^4*h. The heat and Euler terms both remain.
    h = f.add(f.scale(2048, hN), hH)
    c = q.mean(h)
    q.need(c == Q(8029, 1024) > 0,
           'the entire positive-viscosity constant-kernel pair derivative is positive')
    q.need(all(a.y == 0 for a in h.values()), 'the pair derivative has real even coefficients')
    C = sum((abs(Q(str(a.x))) for k, a in h.items() if any(k)), Q(0))
    q.need(C > 0, 'the finite coefficient bound is strictly positive')
    corners = []
    for shift in itertools.product((0, 1), repeat=3):
        if not any(shift):
            continue
        corners.append({'half_period_shift': list(shift),
                        'Euler_rate': str(value_at_half_period(hN, shift)),
                        'heat_rate': str(value_at_half_period(hH, shift)),
                        'physical_normalized_rate': str(value_at_half_period(h, shift))})
    K = fejer(1, (1, 0, 0))
    q.need(q.mean(K) == 2 and q.pair(K, h) < 0,
           'a smooth positive kernel with floor one gives a favorable actual initial rate')
    pressure_K, transport_K, heat_K = (q.pair(K, a) for a in (hp, ht, hH))
    q.need((pressure_K, transport_K, heat_K) ==
           (Q(281, 3072), -Q(963, 512), -Q(98307, 1024)),
           'the favorable static observer retains positive pressure and negative transport')
    carried_rate = 2048*pressure_K+heat_K
    kernel_rate_work = -2048*transport_K
    direct_kernel_work = -2048*sum(q.pair(f.diff(K, j), S5[j]) for j in range(3))
    q.need(carried_rate == Q(280567, 3072) > 0 and
           carried_rate == q.pair(K, h)+kernel_rate_work and
           kernel_rate_work == direct_kernel_work,
           'carrying the actual joint kernel reverses the sign without changing the fluid')
    lift = lambda row, side: {(k+(0,)*3 if side == 0 else (0,)*3+k): a
                              for k, a in row.items()}
    K6 = {k+tuple(-j for j in k): a for k, a in K.items()}
    for j in range(3):
        f.equal(f.add(f.diff(K6, j), f.diff(K6, j+3)), {},
                'the initial synchronous noise acts trivially on the separation kernel')
    Kdot6 = f.scale(-1, f.add(
        *(f.mul(lift(v[j], 0), f.diff(K6, j)) for j in range(3)),
        *(f.mul(lift(v[j], 1), f.diff(K6, j+3)) for j in range(3))))
    q.need(bool(Kdot6) and not any(not any(k[3:]) for k in Kdot6) and
           not any(not any(k[:3]) for k in Kdot6),
           'the carried joint law retains both uniform marginal derivatives')
    q.need(q.pair(K, S4) > q.mean(S4),
           'choosing the favorable derivative requires retaining its larger stock value')
    diagonal_value = diagonal_fejer_pair(S4, 1024)
    diagonal_rate = diagonal_fejer_pair(h, 1024)
    q.need(q.mean(S4) < diagonal_value < q.pair(K, S4) and diagonal_rate > 0,
           'a cheaper near-diagonal observer has the unfavorable actual initial derivative')
    covers = []
    for scale in (2, 8):
        vn = [fold(row, scale, scale) for row in v]
        pn = q.pressure(vn)
        f.equal(pn, fold(p, scale, scale**2), 'all pressure outputs obey actual NS covering')
        source_n = q.vector_add(q.source(vn, pn),
                                q.vector_scale(Q(1, 2048), list(map(f.lap, vn))))
        source = q.vector_add(N, q.vector_scale(Q(1, 2048), lap))
        for a, b in zip(source_n, source):
            f.equal(a, fold(b, scale, scale**3),
                    'the complete positive-viscosity NS tangent is retained under covering')
        hn = fold(h, scale, scale**6)
        q.need(q.pair(K, hn) == scale**6*2*c > 0,
               'the fixed kernel misses the favorable fine separations')
        q.need(q.pair(fold(K, scale), hn) == scale**6*q.pair(K, h) < 0,
               'the matched positive kernel restores the favorable sign on the same fluid')
        covers.append({'scale': scale, 'fixed_rate_over_N6': str(2*c),
                       'matched_rate_over_N6': str(q.pair(K, h))})
    return {'constant_pair_moment': str(q.mean(S4)), 'global_covariance': '33 I /64',
            'Euler_covariance_derivative': '0', 'pair_Euler_mean': str(q.mean(hN)),
            'pair_heat_mean': str(q.mean(hH)), 'physical_normalized_mean': str(c),
            'full_quartic_rate_over_nu_A4': str(2048*G4+heat4),
            'kinetic_rate_over_nu_A2': str(Eheat),
            'nonzero_coefficient_sum': str(C), 'gradient_charge_coefficient': str(c/C),
            'corner_rates': corners,
            'positive_kernel': {'formula': '1+(1-cos r1)(1+cos r2)(1+cos r3)',
                                'floor': 1, 'mass': 2, 'moment': str(q.pair(K, S4)),
                                'normalized_initial_rate': str(q.pair(K, h)),
                                'Euler_pressure_work': str(pressure_K),
                                'Euler_transport_work': str(transport_K),
                                'heat_work': str(heat_K),
                                'carried_normalized_initial_rate': str(carried_rate),
                                'kernel_rate_work': str(kernel_rate_work)},
            'near_diagonal_kernel': {'order': 1024, 'moment': str(diagonal_value),
                                     'normalized_initial_rate': str(diagonal_rate)},
            'nontranslation_weight_pressure': joint_records,
            'actual_NS_cover_checks': covers,
            'scope': 'exact identities; fixed-kernel class obstruction and local actual histories analytic',
            'not_claimed': 'a history price for adaptive kernels, PPC5 failure, high-record Z, or regularity'}


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
