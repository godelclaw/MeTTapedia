#!/usr/bin/env python3
"""Complete nonlinear renewal after a depleting higher-fluid return.

Exact full solution-map coefficients retain every pressure and velocity
output. The next complete correction has three amplifying parent channels
and a finite original-data price. Scalar receipts support an analytic
comparison with actual small-data histories, explained in README.md.
Neither the analytic PDE comparison nor its arbitrary-amplitude remainder
is a new Lean theorem. The complete nonlinear history remains open.
"""

import hashlib
import itertools
import json
import math
from fractions import Fraction as Q
from pathlib import Path

import sympy as sy

import actual_generated_band as ag
import paired_stretching_history as ep

require = ag.require
UNIT_NET = Q(3223590835793494022092219,
             1114620334542398815526191104000000)
EXPECTED_POWERS = {(4, 2, 6), (4, 4, 4), (6, 2, 4)}


def coefficient(amplitudes):
    original = ag.cc.initial(amplitudes, sine=True)
    heat = {k: tuple({(1, 0): Q(str(row.get(k, ag.f.ZERO).y))}
                    if row.get(k, ag.f.ZERO) else {} for row in original)
            for k in ag.cp.h.modes(original)}
    U, N, P = ep.evolve_amplitudes(heat, 6)
    higher = [{}]+[{k: value for k, value in u.items()
                    if sum(x*x for x in k) > 2} for u in U[1:]]
    higher += [{} for _ in range(13-len(higher))]
    parts = {}
    for i, j, ell in itertools.product(range(3, 7), repeat=3):
        if i+j+ell == 12:
            value = ep.weighted_pair(higher[i], ep.advection(higher[j], higher[ell]), 1)
            if value:
                parts[i, j, ell] = value
    result = ep.add(*parts.values())
    require(result == ep.literal_cubic(higher, 12),
            'Independent literal vorticity retains the complete next return')
    require(not ep.literal_cubic(higher, 11), 'The odd total amplitude degree vanishes')
    return result, dict(amplitudes=amplitudes,
                        complete_velocity_modes=[len(u) for u in U[1:]],
                        complete_pressure_modes=[len(p) for p in P[2:]],
                        ordered_partitions=[list(p) for p in parts],
                        complete_integral=str(ep.integral_infinity(result)))


def complete_family():
    # Translation parity and the three invariant zero-parent limits justify
    # even powers, at least two in each parent, and total degree twelve.
    powers = [p for p in itertools.product((2, 4, 6, 8), repeat=3) if sum(p) == 12]
    points = [(1, b, c) for b in range(1, 5) for c in range(1, 6-b)]
    matrix = sy.Matrix([[a**i*b**j*c**ell for i, j, ell in powers]
                        for a, b, c in points])
    require(len(points) == len(powers) == 10 and matrix.det() != 0,
            'The entire justified degree-twelve parameter space is unisolvent')
    values, fixtures = [], []
    for point in points:
        value, row = coefficient(point)
        values.append(value)
        fixtures.append(row)
    inverse = matrix.inv()
    functions = {p: ep.add(*(ep.scale(Q(str(inverse[i, j])), values[j])
                             for j in range(10))) for i, p in enumerate(powers)}
    functions = {p: value for p, value in functions.items() if value}
    require(set(functions) == EXPECTED_POWERS,
            'Only the three complete parent correction channels survive')
    independent, independent_row = coefficient((2, 1, 1))
    require(independent == ep.add(*(ep.scale(Q(2)**p[0], value)
                                    for p, value in functions.items())),
            'An independent A parent reconstructs the entire family')
    zero_rows = []
    for point in ((0, 1, 1), (1, 0, 1), (1, 1, 0)):
        value, row = coefficient(point)
        require(not value, 'Complete zero-parent coefficient vanishes')
        zero_rows.append(row)
    rows = []
    for power, value in sorted(functions.items()):
        net = ep.integral_infinity(value)
        require(net > 0 and ep.jet(value, 9) > 0,
                'Each complete correction channel has positive net and initial work')
        require(all(ep.jet(value, j) == 0 for j in range(9)),
                'Every earlier time derivative of this correction vanishes')
        majorant = {k: abs(v) for k, v in value.items()}
        tail = ep.tail_integral(majorant)
        require(all(v >= 0 for v in tail.values()) and
                ep.derivative(tail) == ep.scale(-1, majorant),
                'One nonnegative original tail pays the entire correction channel')
        rows.append(dict(powers=power, coefficients=ep.encode(value),
                         complete_integral=str(net), ninth_derivative=str(ep.jet(value, 9)),
                         nonnegative_majorant=ep.encode(majorant), original_tail=ep.encode(tail),
                         initial_price=str(2*ep.integral_infinity(majorant))))
    unit = ep.add(*functions.values())
    require(unit == values[0] and ep.integral_infinity(unit) == UNIT_NET,
            'The complete unit correction has the independently specified positive integral')
    return functions, unit, dict(complete_parameter_powers=powers,
                                 interpolation_determinant=str(matrix.det()),
                                 complete_fixtures=fixtures, independent_parent=independent_row,
                                 zero_parent_fixtures=zero_rows, parent_channels=rows,
                                 unit_coefficients=ep.encode(unit), unit_integral=str(UNIT_NET))


def independent_actual_jets(functions):
    rows = []
    for amplitudes, nu in (((1, 1, 1), Q(1)), ((2, 3, 5), Q(2, 7))):
        jets, pressure = ag.gp.velocity_time_jets(
            ag.cc.initial(amplitudes, sine=False), ag.qq(nu), 5)
        higher = [ag.select(u, lambda band: band > 2) for u in jets]
        contractions = []
        for triple in (ag.cc.triple, ag.gp.literal_triple):
            contractions.append(Q(str(sum(
                math.factorial(9)//(math.factorial(i)*math.factorial(j)*math.factorial(ell))*
                triple(higher[i], higher[j], higher[ell])
                for i, j, ell in itertools.product(range(2, 6), repeat=3)
                if i+j+ell == 9))))
        A, B, C = amplitudes
        leading = nu**2*A**4*B**2*C**4*ep.jet(ag.EXPECTED, 9)
        correction = sum(A**i*B**j*C**ell*ep.jet(value, 9)
                         for (i, j, ell), value in functions.items())
        require(contractions[0] == contractions[1] == leading+correction,
                'Independent actual viscosity/time jets recover both complete coefficients')
        rows.append(dict(amplitudes=amplitudes, nu=str(nu),
                         actual_ninth_derivative=str(contractions[0]),
                         depleting_coefficient_derivative=str(leading),
                         correction_derivative=str(correction),
                         complete_pressure_modes=[len(p) for p in pressure]))
    return rows


def actual_comparison_constants(unit):
    # The global Wiener-space contraction and Cauchy estimate are analytic
    # premises proved in the catalogue. Here their scalar margins are exact.
    radius, M = Q(1, 1536), Q(1, 16)
    require(Q(48)*radius+4*M*M < M and 8*M == Q(1, 2),
            'The full mild solution has strict contraction and invariant-ball margins')
    absolute = ep.integral_infinity({k: abs(v) for k, v in unit.items()})
    bound = min(radius**2/4, 3*UNIT_NET*radius**14/(32*M**3),
                (UNIT_NET/(64*(absolute+UNIT_NET/4)))**2, Q(1, 256))
    require(bound > 0 and (8*M**3/(3*radius**14))*bound <= UNIT_NET/4,
            'The complete degree-fourteen remainder costs at most one quarter of the positive net')
    require(16*sy.sqrt(sy.Rational(bound))*(sy.Rational(absolute)+sy.Rational(UNIT_NET)/4)
            <= sy.Rational(UNIT_NET)/4,
            'The actual original-data history weight costs at most another quarter')
    return dict(full_solution_radius=str(radius), higher_Wiener_bound=str(M),
                unit_absolute_coefficient_integral=str(absolute),
                sufficient_positive_lambda_squared=str(bound),
                complete_remainder='|eta_rho-lambda^12 G12|<=2M^3 exp(-3t/4)(|lambda|/radius)^14',
                physical_conclusion='For 0<lambda^2<=the stated original bound, integral_0^infinity chi_lambda eta_rho>=lambda^12 I12/2>0',
                exact_defect='eta_rho=g(P_(>2)u_lambda)-lambda^10 G10, retaining the actual complete flow',
                restriction='Analytic small-data PDE comparison, not a finite-amplitude family payment or a claim that g(rho) itself is positive here')


def physical_price_constants():
    nu, t, chi0, monomial = sy.symbols('nu t chi0 monomial', positive=True)
    # L12=nu^-9 sum A^i B^j C^k F_ijk(nu*t), with total power twelve.
    require(sy.simplify(2*chi0*monomial*nu**(-10)*nu-
                        2*chi0*monomial*nu**(-9)) == 0,
            'The original tail uses the exact physical viscous clock')
    return dict(complete_correction='L12(t)=nu^-9 sum_(i,j,k) A^i B^j C^k F_ijk(nu*t)',
                original_reserve='R12(t)=2chi0 nu^-10 sum |A|^i |B|^j |C|^k tail_abs(F_ijk)(nu*t)>=0',
                complete_payment='R12prime+2chi|L12|<=0 at every finite amplitude on every available prefix',
                remaining_defect='eta14=ACTUAL g(rho)-L10-L12; at small amplitude it starts at degree fourteen',
                OPEN='One original finite K14 with 2integral chi*eta14<=nu integral chi*Drho+K14 before every same-datum prefix',
                consumer='||grad u||_2^2<=E0+Q0+R12(0)+K14, retaining nu/4 generated-fluid dissipation',
                scope='A paid complete coefficient and its exact full-flow remainder; no high-amplitude approximation is discarded')


def main():
    functions, unit, family = complete_family()
    return dict(complete_correction_family=family,
                independent_actual_time_jets=independent_actual_jets(functions),
                actual_comparison_receipts=actual_comparison_constants(unit),
                analytic_original_price=physical_price_constants(),
                certification='Exact complete coefficients and scalar receipts. Physical history and PDE consequences are analytic, not new Lean-certified results.',
                OPEN='Complete nonlinear remainder at arbitrary amplitudes; scale-summable prices, general geometry and whole-space transfer',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
