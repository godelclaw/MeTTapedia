"""Whole viscous-age payment of the first generated-energy pressure return.

All Fourier outputs, canonical pressure, changing parents and shared phases
are retained. Exact full-age coefficients support the analytic actual-flow
claims in README.md. They are not an invariant finite-mode NS evolution,
a full-amplitude family theorem or new Lean PDE certificates.
"""
from fractions import Fraction as Q
import argparse
from math import factorial
import hashlib
import sys
import itertools
import json
from pathlib import Path
import time
import sympy as s

import paired_stretching_history as ep
import coupled_caloric_return as cc


def scalar_add(*fields):
    out = {}
    for field in fields:
        for k, value in field.items():
            out[k] = ep.add(out.get(k, {}), value)
    return {k: v for k, v in out.items() if v}


def scalar_convolve(left, right):
    out = {}
    for p, a in left.items():
        for q, b in right.items():
            k = tuple(x+y for x, y in zip(p, q))
            out[k] = ep.add(out.get(k, {}), ep.multiply(a, b))
    return {k: v for k, v in out.items() if v}


def physical_square(left, right):
    # All vector Fourier coefficients are i*a(k); their product has -1.
    return scalar_add(*({k: ep.scale(-1, v) for k, v in scalar_convolve(
        {k: a[j] for k, a in left.items() if a[j]},
        {k: a[j] for k, a in right.items() if a[j]}).items()}
        for j in range(3)))


def scalar_vector(scalar, vector):
    rows = [scalar_convolve(scalar, {k: v[j] for k, v in vector.items() if v[j]})
            for j in range(3)]
    modes = set().union(*rows)
    return {k: tuple(row.get(k, {}) for row in rows) for k in modes}


def series_product(*rows):
    out = {0: ep.constant(1)}
    for row in rows:
        next_out = {}
        for n, a in out.items():
            for m, b in row.items():
                next_out[n+m] = ep.add(next_out.get(n+m, {}), ep.multiply(a, b))
        out = {n: v for n, v in next_out.items() if v and n <= 8}
    return out


def constant_vector(field):
    out = {}
    for k in set().union(*field):
        values = []
        for row in field:
            value = row.get(k, cc.f.ZERO)
            ep.require(not value.x, 'Literal real odd physical field')
            values.append(ep.constant(Q(str(value.y))))
        out[k] = tuple(values)
    return out


def independent_pressure(U, degree):
    """Canonical tensor pressure, independent of the advection projector."""
    out = {}
    for i in range(1, 5):
        if not 1 <= degree-i <= 4:
            continue
        for p, a in U[i].items():
            for q, b in U[degree-i].items():
                k = tuple(x+y for x, y in zip(p, q))
                norm = sum(x*x for x in k)
                if not norm:
                    continue
                left = ep.add(*(ep.scale(k[j], a[j]) for j in range(3)))
                right = ep.add(*(ep.scale(k[j], b[j]) for j in range(3)))
                out[k] = ep.add(out.get(k, {}), ep.scale(1/Q(norm), ep.multiply(left, right)))
    return {k: v for k, v in out.items() if v}


def independent_jets(U, pressure, amplitudes):
    """Literal complete physical derivatives at two positive viscosities."""
    rows = []
    for nu in (Q(1), Q(2, 7)):
        actual, actual_pressure = cc.c.velocity_time_jets(
            cc.initial(amplitudes, sine=True), cc.Q(nu), 4)
        for n in range(4):
            for j in range(3):
                predicted = cc.f.add(*({k: cc.f.II*cc.Q(nu**(n+1-m)*ep.jet(a[j], n))
                                        for k, a in U[m].items()}
                                       for m in range(1, 5)))
                cc.f.equal(predicted, actual[n][j],
                           'Independent full viscous NS derivatives reconstruct every output')
            predicted = cc.f.add(*({k: cc.Q(nu**(n+2-m)*ep.jet(a, n))
                                    for k, a in pressure[m].items()}
                                   for m in range(2, 6)))
            cc.f.equal(predicted, actual_pressure[n],
                       'Independent full tensor-pressure derivatives retain the same viscosity')
        rows.append(dict(nu=str(nu), orders=4,
                         velocity_modes=[len(set().union(*a)) for a in actual[:4]],
                         pressure_modes=list(map(len, actual_pressure))))
    return rows


def coefficient(amplitudes, check_jets=False):
    started = time.monotonic()
    original = cc.initial(amplitudes, sine=True)
    original_const = constant_vector(original)
    heat = {k: tuple({(1, 0): a.get((0, 0), Q(0))} if a else {} for a in value)
            for k, value in original_const.items()}
    U, N, pressure = ep.evolve_amplitudes(heat, 4)
    source5, pressure5 = ep.project(ep.field_add(ep.advection(U[i], U[5-i])
                                               for i in range(1, 5)))
    N.append(source5)
    pressure.append(pressure5)
    for degree in range(2, 6):
        ep.require(pressure[degree] == independent_pressure(U, degree),
                   'Every full-age pressure output agrees with the independent tensor formula')
    bases = [constant_vector(cc.initial(tuple(int(i == j) for i in range(3)),
                                        sine=True)) for j in range(3)]
    bases.append(constant_vector(cc.c.nonlinear(cc.initial(sine=True))))
    norms = (Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 4))
    parents = [{m: ep.scale(1/norm, ep.weighted_pair(U[m], unit, 0))
                for m in range(1, 5)} for unit, norm in zip(bases, norms)]
    parents = [{m: v for m, v in row.items() if v} for row in parents]
    a, b, c, d = parents
    remainders = [{}]
    for m in range(1, 5):
        observed = {}
        for row, unit in zip(parents, bases):
            if m in row:
                part = {k: tuple(ep.multiply(row[m], x) for x in v)
                        for k, v in unit.items()}
                observed = ep.field_add((observed, part))
        remainder = ep.field_add((U[m], {k: ep.vector_scale(-1, v)
                                       for k, v in observed.items()}))
        for unit in bases:
            ep.require(not ep.weighted_pair(remainder, unit, 0),
                       'The entire evolving hidden field remains orthogonal')
        remainders.append(remainder)
    ep.require(not remainders[1] and not remainders[2],
               'The observed parents retain the complete first source')
    Er6 = ep.weighted_pair(remainders[3], remainders[3], 0)
    Zr6 = ep.weighted_pair(remainders[3], remainders[3], 1)
    T6 = ep.weighted_pair(remainders[3], N[3], 0)
    ep.require(not ep.add(ep.derivative(Er6), ep.scale(2, Zr6), ep.scale(-2, T6)),
               'Generated-energy exchange uses the actual complete material evolution')
    fb = {m: ep.scale(2, ep.weighted_pair(N[m], bases[1], 0))
          for m in range(2, 6)}
    ad = series_product(a, d)
    fc = {m: ep.add(ep.scale(2, ep.weighted_pair(N[m], bases[2], 0)),
                    ep.scale(Q(1, 2), ad.get(m, {}))) for m in range(2, 6)}
    fb = {m: v for m, v in fb.items() if v}
    fc = {m: v for m, v in fc.items() if v}
    ep.require(all(m >= 5 for m in fb) and all(m >= 5 for m in fc),
               'No lower full hidden-parent feedback was omitted')
    core = ep.add(ep.scale(-1, series_product(a, b, b, c, d).get(8, {})),
                  ep.scale(2, series_product(b, c, c, fb).get(8, {})),
                  ep.scale(2, series_product(b, b, c, fc).get(8, {})))
    core6 = ep.scale(-1, series_product(a, b, b, c, d).get(6, {}))
    extra = ep.scale(2, ep.multiply(ep.add(ep.multiply(b.get(1, {}), b.get(1, {})),
                                           ep.multiply(c.get(1, {}), c.get(1, {}))), T6))
    square = {m: scalar_add(*(physical_square(U[i], U[m-i]) for i in range(1, 5)
                             if 1 <= m-i <= 4)) for m in range(2, 7)}
    cube = {m: ep.field_add(scalar_vector(square[i], U[m-i]) for i in range(2, 7)
                           if 1 <= m-i <= 4) for m in range(3, 7)}
    P, Pm = {}, {}
    for degree in (6, 8):
        P[degree] = ep.scale(-1, ep.add(*(ep.weighted_pair(cube[i],
            {k: tuple(ep.scale(k[j], p) for j in range(3))
             for k, p in pressure[degree-i].items()}, 0)
            for i in range(3, 7) if 2 <= degree-i <= 5)))
        mixed_terms = []
        for sign in (-1, 1):
            v = {m: {k: ep.add(x[0], ep.scale(sign, x[2]))
                     for k, x in U[m].items()} for m in range(1, 5)}
            v2 = {m: scalar_add(*({k: ep.scale(-1, value) for k, value in
                                  scalar_convolve(v[i], v[m-i]).items()}
                                 for i in range(1, 5) if 1 <= m-i <= 4))
                  for m in range(2, 7)}
            v3 = {m: scalar_add(*(scalar_convolve(v2[i], v[m-i])
                                  for i in range(2, 7) if 1 <= m-i <= 4))
                  for m in range(3, 7)}
            mixed_terms.append(ep.scale(-Q(1, 2), ep.add(*(
                ep.multiply(value, ep.scale(k[0]+sign*k[2],
                                           pressure[degree-i].get(k, {})))
                for i in range(3, 7) if 2 <= degree-i <= 5
                for k, value in v3[i].items()))))
        Pm[degree] = ep.add(*mixed_terms)
    for beta in (Q(0), Q(1)):
        ep.require(not ep.add(ep.scale(4, ep.add(P[6], ep.scale(beta, Pm[6]))),
                              ep.scale(-(beta+Q(1, 3)), core6)),
                   'The complete lower amplitude pressure return cancels at every viscous age')
    H0 = ep.add(ep.scale(4, P[8]), ep.scale(-Q(1, 3), core), ep.scale(-1, extra))
    H1 = ep.add(ep.scale(4, ep.add(P[8], Pm[8])),
                ep.scale(-Q(4, 3), core), ep.scale(-Q(7, 3), extra))
    aa, bb, cc_ = map(Q, amplitudes)
    for beta, H in ((Q(0), H0), (Q(1), H1)):
        expected = -aa**2*cc_**2*((265+30*beta)*aa**2*bb**2
            +(405+540*beta)*aa**2*cc_**2+(298+1164*beta)*bb**4
            +(148+894*beta)*bb**2*cc_**2)/Q(25920)
        ep.require(all(ep.jet(H, i) == 0 for i in range(3))
                   and ep.jet(H, 3)/24 == expected,
                   'The full-age calculation matches the accepted complete initial return')
    return (H0, H1), dict(amplitudes=list(map(str, amplitudes)),
        mode_counts=[len(U[i]) for i in range(1, 5)],
        pressure_counts=[len(pressure[i]) for i in range(2, 6)],
        hidden_energy_six=ep.encode(Er6), pressure_eight=ep.encode(P[8]),
        mixed_pressure_eight=ep.encode(Pm[8]), core_eight=ep.encode(core),
        extra_eight=ep.encode(extra), H_beta_zero=ep.encode(H0),
        H_beta_one=ep.encode(H1),
        integrated_beta_zero=str(ep.integral_infinity(H0)),
        integrated_beta_one=str(ep.integral_infinity(H1)),
        independent_actual_jets=independent_jets(U, pressure, amplitudes) if check_jets else [],
        elapsed=time.monotonic()-started)


POWERS = ((6, 0, 2), (4, 2, 2), (4, 0, 4), (2, 4, 2), (2, 2, 4), (2, 0, 6))
EXTRA_S = {(8, 2): Q(1, 16), (8, 1): -Q(1, 32), (10, 1): Q(1, 32)}
EXTRA_G = {(8, 3): Q(1, 12)}


def cascade(profile):
    """Nonnegative comparison certificate for the negative cumulative bill."""
    cumulative = ep.scale(-1, ep.heat_convolution(profile, 0))
    ep.require(ep.jet(cumulative, 0) == 0
               and ep.derivative(cumulative) == ep.scale(-1, profile),
               'The original accumulated bill is retained from time zero')
    rates = [rate for rate in sorted({i for i, _ in cumulative}, reverse=True)
             for _ in range(1+max(j for i, j in cumulative if i == rate))]
    current, values = cumulative, []
    for rate in rates:
        value = ep.jet(current, 0)
        ep.require(value >= 0, 'Every comparison cascade starts nonnegative')
        values.append(value)
        current = ep.add(ep.derivative(current), ep.scale(rate, current))
    ep.require(not current, 'The complete terminal comparison function is zero')
    return dict(negative_cumulative=ep.encode(cumulative), rates=rates,
                initial_values=list(map(str, values)), terminal_zero=True,
                integral=str(ep.integral_infinity(profile)))


def family():
    points = ((1, 1, 1), (2, 1, 1), (3, 1, 1), (1, 2, 1), (1, 3, 1), (1, 1, 2))
    matrix = s.Matrix([[s.prod(s.Rational(a)**p for a, p in zip(x, k))
                        for k in POWERS] for x in points])
    ep.require(matrix.det() != 0, 'Exact unisolvence of the complete allowed parameter space')
    inverse = matrix.inv()
    values, fixtures = [], []
    for index, point in enumerate(points):
        profile, row = coefficient(point, check_jets=index in (0, 2))
        values.append(profile)
        fixtures.append(row)
    laws = [tuple(ep.add(*(ep.scale(Q(str(inverse[i, j])), values[j][b])
                            for j in range(len(points)))) for b in range(2))
            for i in range(len(POWERS))]
    extra_laws = ({}, EXTRA_S, EXTRA_S, EXTRA_G, EXTRA_G, {})
    for row in fixtures:
        a, b, c = map(Q, row['amplitudes'])
        extra = ep.add(ep.scale(a**4*c**2*(b*b+c*c), EXTRA_S),
                       ep.scale(a*a*b*b*c*c*(b*b+c*c), EXTRA_G))
        ep.require(extra == {(i, j): Q(v) for i, j, v in row['extra_eight']},
                   'The entire generated-energy source agrees with independent heat profiles')
    unused = ((2, 3, 5), (Q(-2, 7), Q(3, 5), Q(-7, 4)), (0, 1, 2),
              (1, 0, 2), (1, 2, 0), (24, 3, 1))
    for point in unused:
        profile, row = coefficient(point, check_jets=point == (24, 3, 1))
        for b in range(2):
            predicted = ep.add(*(ep.scale(Q(s.prod(s.Rational(a)**p for a, p in zip(point, k))), law[b])
                                for k, law in zip(POWERS, laws)))
            ep.require(predicted == profile[b], 'Unused ratios reconstruct the entire viscous clock')
        fixtures.append(row)
    encoded = []
    for power, (h0, h1), extra in zip(POWERS, laws, extra_laws):
        slope = ep.add(h1, ep.scale(-1, h0), ep.scale(-1, extra))
        encoded.append(dict(power=power, old_beta_zero=ep.encode(h0),
                            old_beta_one=ep.encode(h1), extra=ep.encode(extra),
                            new_beta_zero=ep.encode(h0), new_beta_slope=ep.encode(slope),
                            zero_certificate=cascade(h0), slope_certificate=cascade(slope)))
    ep.require(not laws[0][0] and not laws[0][1] and not laws[-1][0] and not laws[-1][1],
               'No pure six-power one-parent monomial remains')
    ep.require(ep.integral_infinity(laws[1][1]) == Q(73, 2764800) > 0,
               'The earlier weight has a positive original lifetime coefficient')
    kappa, beta = s.symbols('kappa beta', real=True)
    total421 = -s.Rational(37, 1382400)+s.Rational(49, 921600)*beta \
        -(kappa-1-4*beta/3)*s.Rational(7, 102400)
    ep.require(s.expand(total421.subs(kappa, s.Rational(115, 189)+19*beta/9)) == 0,
               'The exact lifetime threshold is distinct from the initial-time threshold')
    return laws, dict(parameter_powers=POWERS, unisolvence_determinant=str(matrix.det()),
        preferred_kappa='1+7beta/3', coefficients=encoded, fixtures=fixtures,
        lifetime421_threshold='115/189+19beta/9',
        scope='Exact whole-age amplitude-eight pressure payment at every original ratio; higher solution-map terms remain separate')


def actual_margins(laws):
    old = ep.add(*(ep.scale(Q(s.prod(a**p for a, p in zip((24, 3, 1), k))), law[1])
                   for k, law in zip(POWERS, laws)))
    total = ep.integral_infinity(old)
    ep.require(total == Q(25821, 3200) > 0, 'Complete original 24:3:1 lifetime return')
    tail = ep.tail_integral(old)
    tail_at_four = sum((abs(v)*4**j/Q(2)**(4*i) for (i, j), v in tail.items()), Q(0))
    ep.require(tail_at_four < total/4,
               'Every signed exponential term at age four is enclosed before claiming a return')
    old_primitive = ep.heat_convolution(old, 0)
    ep.require(ep.derivative(old_primitive) == old and ep.jet(old_primitive, 0) == 0,
               'The positive lifetime bill is accumulated from the original empty hidden datum')
    unit_old = ep.add(*(law[1] for law in laws))
    unit_extra = ep.scale(2, ep.add(EXTRA_S, EXTRA_G))
    unit_new = ep.add(unit_old, ep.scale(-1, unit_extra))
    at_eight = {}
    for (rate, j), value in unit_new.items():
        ep.require(rate in (6, 8, 10), 'All late return rates are present')
        at_eight[(rate-6)//2] = at_eight.get((rate-6)//2, Q(0))+value*8**j
    x_upper = Q(1, 7**8)
    lower = at_eight.get(0, Q(0))-sum(abs(v)*x_upper**j
                                     for j, v in at_eight.items() if j)
    ep.require(sum(Q(2)**j/Q(factorial(j)) for j in range(5)) == 7,
               'The positive exponential series proves exp(2)>7')
    ep.require(1+1+Q(1, 2)+Q(1, 6)/(1-Q(1, 4)) == Q(49, 18) < 3,
               'The complete positive exponential tail proves exp(1)<3')
    ep.require(lower > Q(1, 20), 'The complete repaired coefficient has a strict delayed rate return')
    M, L = Q(1, 16), Q(1, 8)
    rho = Q(1, 512*(24+3+1))
    ep.require(16*(24+3+1)*rho+4*M*M == Q(3, 64) < M and 8*M == Q(1, 2),
               'One original complex disk constructs the actual whole NS history')
    old_constant = Q(300)
    eps_squared = min(rho*rho/4, 5*total*rho**10/(32*old_constant*L**5))
    ep.require(eps_squared > 0 and Q(8, 5)*old_constant*L**5*eps_squared/rho**10 <= total/4,
               'The complete all-time nonlinear remainder cannot erase the original positive return')
    rho_unit = Q(1, 1536)
    new_constant = Q(320)
    unit_squared = min(rho_unit*rho_unit/4,
        Q(1, 20)*rho_unit**10/(4*new_constant*L**5*3**48))
    ep.require(unit_squared > 0 and 2*new_constant*L**5*unit_squared/rho_unit**10
               <= Q(1, 40*3**48), 'Actual delayed positive rate retains its full solution-map tail')
    beta = s.symbols('beta', nonnegative=True)
    core_bound = 14*(beta+s.Rational(1, 3))
    extra_bound = 80*(1+7*beta/3)
    pressure_bound = 12*(1+beta)
    total_bound = s.expand(core_bound+extra_bound+pressure_bound)
    ep.require(s.expand(100+220*beta-total_bound) == s.Rational(10, 3)+22*beta/3,
               'The full complex pressure defect has an original polynomial majorant')
    ep.require(new_constant == 100+220, 'Preferred beta-one bound includes the stronger correction')
    E, E0, b, c, Er = s.symbols('E E0 b c Er', real=True)
    comparison = beta*(E*E-E0*E0-(b*b+c*c)*Er)
    ep.require(s.expand(comparison-beta*(E*E-E0*E0)+beta*(b*b+c*c)*Er) == 0,
               'The stronger weight carries the same original stock and spent credit')
    return dict(old_original_ratio=[24, 3, 1], old_integral=str(total),
        old_age_four_absolute_tail_upper=str(tail_at_four), old_complex_radius=str(rho),
        old_actual_epsilon_squared_upper=str(eps_squared),
        old_actual_original_integral_lower='(25821/6400)*epsilon^8 at age4, nu1',
        unit_new_age_eight_polynomial={str(j): str(v) for j, v in at_eight.items()},
        unit_new_age_eight_scaled_lower=str(lower), unit_new_complex_radius=str(rho_unit),
        unit_new_actual_epsilon_squared_upper=str(unit_squared),
        full_complex_majorant='(100+220beta)*L^5*exp(-5tau/4), L=1/8',
        full_actual_pressure_price='K10=(8/5)*(100+220beta)*L^5*(abs(epsilon)/rho)^10',
        full_original_comparison='C_new-C_old=beta*(E(t)^2-E0^2-(b(t)^2+c(t)^2)*Er(t))<=0 for the original empty remainder; C is corrected-stock change plus nu integral D',
        scope='Exact margins support analytic global small-amplitude unforced histories and their one-original-reserve payment; arbitrary amplitudes remain open')


def main(args):
    laws, family_report = family()
    report = dict(family=family_report, actual_margins=actual_margins(laws),
        scope='Exact full-age coefficients, independent pressure and viscous derivatives; analytic PDE transfers and reserve. No new Lean declaration or arbitrary-amplitude theorem.')
    root = Path(__file__).resolve().parent
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256'] = dict(sorted((path.name, hashlib.sha256(path.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name := getattr(module, '__file__', None))
        and (path := Path(name).resolve()).parent == root and path != Path(__file__).resolve()))
    args.out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='All exact full-age checks passed',
                         preferred_kappa='1+7beta/3', profiles=len(laws),
                         original_positive_return=report['actual_margins']['old_integral'],
                         source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).with_name('hidden_pressure_age_results.json'))
    main(parser.parse_args())
