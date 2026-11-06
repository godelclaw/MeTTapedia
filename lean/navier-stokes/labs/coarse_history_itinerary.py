"""Exact signed-parent histories and one original coarse-variation budget.

The full multi-carrier layer is retained. Actual NS approximation,
all-time continuation and the interpolation-family argument are analytic
in README.md, not consequences of finite samples or new Lean proofs.
"""
import json

import sympy as s
import carrier_source_synthesis as c
import mixed_parent_action as independent
from reciprocal_pattern_cycles import mode

p, f, Q = c.p, c.f, c.Q


def envelope(coefficient, nu):
    return [f.scale(-4*nu*coefficient, mode((0, 1, 0), 1)),
            mode((1, 0, 1), 1), {}]


def symbolic_source():
    nu, coefficient = s.symbols('nu coefficient', real=True)
    m = independent
    first = m.harmonic((0, 1, 0), (-1, 0, 0))
    second = m.harmonic((1, 0, 1), (0, 1, 0))
    base = m.vadd(first, second)
    field = m.vadd(m.vscale(4*nu*coefficient, first), second)
    source, pressure = m.source(field)
    W, base_pressure = m.source(base)
    m.exact(source, m.vscale(4*nu*coefficient, W),
            'the full source law holds for every real initial coefficient and viscosity')
    for k in set(pressure) | set(base_pressure):
        m.zero(pressure.get(k, 0)-4*nu*coefficient*base_pressure.get(k, 0),
               'the symbolic law retains the whole canonical pressure')
    m.zero(m.energy(field)-(1+16*nu**2*coefficient**2)/2,
           'the original parent energy law holds at every parameter')
    return {'source_law': 'N(B_c)=4nu c W',
            'parent_energy': '(1+16nu^2 c^2)/2',
            'certification': 'symbolic full Fourier identity; no finite-parameter extrapolation'}


def scalar_history():
    x = s.symbols('x', positive=True)
    nu, a = s.symbols('nu a', positive=True)
    coefficients = (-9, 25, -16)
    amplitude = sum(coef*(1-x**(ell*ell))
                    for ell, coef in enumerate(coefficients, 1))
    p.need(s.expand(amplitude-(9*x-25*x**4+16*x**9)) == 0,
           'the whole mean waveform follows from the original signed parents')
    p.need(sum(coefficients) == 0 and amplitude.subs(x, 1) == 0,
           'both initial and terminal mean amplitudes vanish')
    p.need(amplitude.subs(x, s.Rational(7, 8)) == -s.Rational(16517305, 8388608),
           'the first actual-history observation targets a negative amplitude')
    p.need(amplitude.subs(x, s.Rational(1, 2)) == s.Rational(95, 32),
           'the later observation targets a positive amplitude')
    remaining = sum(abs(coef)*x**(ell*ell)
                    for ell, coef in enumerate(coefficients, 1))
    source_majorant = sum(2*nu*ell*ell*abs(coef)*x**(ell*ell)
                         for ell, coef in enumerate(coefficients, 1))
    p.need(s.expand(-2*nu*x*s.diff(remaining, x)+source_majorant) == 0,
           'one decreasing nonnegative stock pays the entire mean variation')
    p.need(remaining.subs(x, 1) == 50,
           'the initial stock is assigned once, not at every visible excursion')
    p.need(s.expand(1+(4*nu*a)**2-8*nu*a-(4*nu*a-1)**2) == 0,
           'the original energy controls absolute signed source coefficients')
    sample_fixtures = []
    for count in range(1, 5):
        nodes = [s.Rational(count+1-j, count+2) for j in range(count)]
        targets = s.Matrix([(-1)**j for j in range(count)]+[0])
        matrix = s.Matrix([[1-node**(ell*ell) for ell in range(1, count+2)]
                           for node in nodes]+[[1]*(count+1)])
        p.need(matrix.det() != 0, 'each exact finite interpolation fixture is nonsingular')
        weights = matrix.inv()*targets
        p.need(matrix*weights == targets and sum(weights) == 0,
               'all prescribed samples and the zero final mean use the same coefficients')
        sample_fixtures.append({'samples': count, 'carriers': count+1,
                                'zero_final_mean': True,
                                'maximum_coefficient_bits': max(
                                    max(abs(z.p).bit_length(), z.q.bit_length()) for z in weights)})
    return {'waveform': str(s.expand(amplitude)), 'initial_variation_stock': '50',
            'negative_sample_at_x_7_8': str(amplitude.subs(x, s.Rational(7, 8))),
            'positive_sample_at_x_1_2': str(amplitude.subs(x, s.Rational(1, 2))),
            'interpolation_fixtures': sample_fixtures,
            'unbounded_family_proof': 'sparse monomial zero count by Rolle; analytic, not finite interpolation samples'}


def full_layer(nu):
    n = (0, 0, 1)
    coefficients = (-9, 25, -16)
    base = [f.scale(-Q(1), mode((0, 1, 0), 1)), mode((1, 0, 1), 1), {}]
    W = p.source(base)
    p.physical(base)
    p.physical(W)
    a_cos, a_sin = mode((1, 0, 1), 1), mode((1, 0, 1), 1, True)
    y_cos, y_sin = mode((0, 1, 0), 1), mode((0, 1, 0), 1, True)
    p.equal(W, [f.scale(-Q(1)/3, f.mul(a_cos, y_sin)),
                f.scale(-Q(1)/3, f.mul(a_sin, y_cos)),
                f.scale(Q(2)/3, f.mul(a_cos, y_sin))],
            'the entire mean includes both pressure-generated output harmonics')
    f.equal(f.tensor_pressure(f.tensor(base, base)),
            f.scale(-Q(2)/3, f.mul(a_sin, y_sin)),
            'the closed mean formula retains the full canonical pressure')
    p.need(p.inner(W, W) == Q(1)/6 and bool(W[2]),
           'the complete mean pattern includes a nonzero longitudinal parent')
    envelopes, carriers, H = [], [], [{}, {}, {}]
    for ell, coefficient in enumerate(coefficients, 1):
        V = envelope(Q(coefficient), nu)
        p.physical(V)
        p.equal(p.source(V), p.scale(4*nu*Q(coefficient), W),
                'all source outputs have the assigned sign, not an independent force')
        p.need(p.inner(V, V) == (1+(4*nu*Q(coefficient))**2)/2,
               'the complete original parent energy is retained')
        envelopes.append(V)
        single = [{}, {}, {}]
        for i, row in enumerate(V):
            for k, z in row.items():
                for harmonic in (-ell, ell):
                    c.put(single[i], (ell*ell, 0, *k, harmonic), Q(ell)*z/2)
        single = c.clean(single)
        carriers.append(single)
        H = p.vsum(H, single)
    H = c.clean(H)
    raw = c.adv(H, H)
    source = p.scale(-Q(1), c.projection(raw, n))
    R0 = c.integral(source, nu)
    M = c.mean(R0)
    diagonal = p.vsum(*(p.scale(-Q(1), c.projection(c.adv(v, v), n)) for v in carriers))
    cross_source = p.vsum(source, p.scale(-Q(1), diagonal))
    p.need(any(cross_source) and not any(c.mean(cross_source)),
           'cross-carrier modes remain even though their leading mean vanishes')
    returned = p.scale(-Q(1), [f.mul(M[2], row) for row in c.derivative(H, 3)])
    p.need(any(returned), 'the generated mean returns into the original fast carriers')
    R = p.vsum(R0, c.integral(returned, nu))
    p.equal(c.heat_operator(R, nu), p.vsum(source, returned),
            'the complete coupled layer equation holds at every encoded time')
    fast = [{k: z for k, z in row.items() if k[5]} for row in R]
    p.need(not fast[2], 'the entire leading fast correction remains n-transverse')
    wanted = [{}, {}, {}]
    for ell, coefficient in enumerate(coefficients, 1):
        for i, row in enumerate(W):
            for k, z in row.items():
                c.put(wanted[i], (0, 0, *k, 0), Q(coefficient)*z)
                c.put(wanted[i], (2*ell*ell, 0, *k, 0), -Q(coefficient)*z)
    p.equal(M, c.clean(wanted), 'the entire mean history, not just its endpoint, is reconstructed')
    p.need(all(k[0] > 0 for row in R for k in row),
           'the zero final mean removes every persistent correction term')
    at_zero = [{}, {}, {}]
    for i, row in enumerate(R):
        for k, z in row.items():
            if not k[1]:
                c.put(at_zero[i], k[2:], z)
    p.need(not any(c.clean(at_zero)), 'no prepared slow mode or initial correction is imported')
    leading_force = p.vsum(p.scale(-Q(1), raw), returned)
    energies = []
    for N in (8, 11):
        p.equal(c.projection(c.projection(leading_force, n), n, N),
                c.projection(leading_force, n, N),
                'the complete leading source survives the physical pressure projection')
        original = [{}, {}, {}]
        for ell, V in enumerate(envelopes, 1):
            carrier = mode((0, 0, N*ell), N*ell)
            original = p.vsum(original, [f.mul(carrier, row) for row in V])
        p.physical(original)
        p.need(all(sum(a*a for a in k) > 4 for k in set().union(*original)),
               'all original modes are outside the fixed observed band')
        expected_energy = Q(N*N)*(Q(7)/2+19540*nu*nu)
        p.need(p.inner(original, original) == expected_energy,
               'the single original energy includes all carrier amplitudes')
        actual_source = p.source(original)
        low = [{k: z for k, z in row.items() if sum(a*a for a in k) <= 4}
               for row in actual_source]
        p.equal(low, p.scale(-106*nu*Q(N*N), W),
                'the actual initial coarse rate equals the signed history derivative')
        p.need(any(p.vsum(actual_source, p.scale(-Q(1), low))),
               'the unobserved generated modes are not discarded from the physical equation')
        energies.append({'N': N, 'original_energy': str(expected_energy)})
    return {'nu': str(nu), 'heat_terms': sum(map(len, H)),
            'full_source_terms': sum(map(len, source)), 'return_terms': sum(map(len, returned)),
            'profile_terms': sum(map(len, R)), 'mean_pattern_energy': '1/6',
            'original_energy_over_N_squared': str(Q(7)/2+19540*nu*nu),
            'physical_original_fields': energies, 'zero_initial_correction': True,
            'zero_final_correction': True, 'all_time_profile_identity': True}


if __name__ == '__main__':
    print(json.dumps({'symbolic_source': symbolic_source(),
                      'scalar_history': scalar_history(),
                      'complete_layers': [full_layer(Q(1)), full_layer(Q(1)/4)],
                      'scope': 'analytic actual NS coarse histories; not a new Lean certificate',
                      'OPEN': 'arbitrary-data renewal, full-state control, or any prescribed forced singular evolution'},
                     indent=2, sort_keys=True))
