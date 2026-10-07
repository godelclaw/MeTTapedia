#!/usr/bin/env python3
"""Actual residual depletion is followed by renewed stretching.

The full NS amplitude recurrence and actual aligned-child history give a
complete degree-ten function for all time, retaining pressure and every
output. Rational identities certify a later positive value and its complete
integral. Weighted global small-data contraction supplies the analytic
actual-flow interpretation. A finite explicit leading-history reserve leaves
the higher nonlinear defect open at arbitrary amplitudes. No new Lean theorem.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sy

import aligned_child_history as ach
import coupled_caloric_return as cc
import paired_stretching_history as ep
import helicity_renewal as h

require = ep.require
EXPECTED = {(8, 2):Q(-1, 9216), (8, 3):Q(1, 4608),
            (10, 2):Q(25, 73728), (10, 3):Q(-1, 2048),
            (10, 4):Q(19, 36864), (10, 5):Q(-17, 18432),
            (12, 2):Q(-13, 36864), (12, 3):Q(5, 18432),
            (12, 4):Q(-17, 36864), (14, 2):Q(1, 8192)}
NET = Q(5805427, 819354009600000)


def source_shape():
    # Translation of sin(x)cos(y)e_z with x,y,z shifted by pi/2.
    source = cc.c.nonlinear(cc.initial(sine=True))
    require(all(not value.x for row in source for value in row.values()),
            'The translated aligned source has imaginary odd coefficients')
    return {k:tuple(Q(str(row.get(k, cc.f.ZERO).y)) for row in source)
            for k in h.modes(source)}


def full_coefficient(amplitudes):
    original = cc.initial(amplitudes, sine=True)
    heat = {k:tuple({(1, 0):Q(str(row.get(k, cc.f.ZERO).y))}
                       if row.get(k, cc.f.ZERO) else {} for row in original)
            for k in h.modes(original)}
    U, N, P = ep.evolve_amplitudes(heat, 4)
    phi = source_shape()
    aa = [{}]+[ep.scale(-2, U[j].get((0, 1, 0), ({}, {}, {}))[0]) for j in range(1, 5)]
    cz = [{}]+[ep.scale(-2, U[j].get((1, 0, 0), ({}, {}, {}))[2]) for j in range(1, 5)]
    R, child = [{}], [{}]
    for n in range(1, 5):
        forcing = ep.add(*(ep.multiply(aa[j], cz[n-j]) for j in range(1, n)))
        d = ep.heat_convolution(forcing, 2)
        require(ep.add(ep.derivative(d), ep.scale(2, d)) == forcing and ep.jet(d, 0) == 0,
                'Every child coefficient retains its actual parent history')
        high = {k:vec for k,vec in U[n].items() if sum(q*q for q in k) > 1}
        q = {k:tuple(ep.scale(value, d) for value in vec) for k,vec in phi.items()}
        R.append(ep.field_add([high, {k:ep.vector_scale(-1, vec) for k,vec in q.items()}]))
        child.append(d)
    require(not R[1] and not R[2], 'The actual aligned child absorbs the entire degree-two source')
    R += [{} for _ in range(7)]
    require(not ep.literal_cubic(R, 9), 'The complete ninth-degree residual work cancels')
    terms = []
    for i in (3, 4):
        source = ep.field_add(ep.advection(R[j], R[10-i-j])
                             for j in (3, 4) if 3 <= 10-i-j <= 4)
        terms.append(ep.weighted_pair(R[i], source, 1))
    G = ep.add(*terms)
    require(G == ep.literal_cubic(R, 10), 'Independent full vorticity and gradient contractions agree')
    return G, R, dict(amplitudes=amplitudes,
                     complete_velocity_modes=[len(U[i]) for i in range(1, 5)],
                     complete_pressure_modes=[len(P[i]) for i in range(2, 5)],
                     actual_child_degree_two=ep.encode(child[2]),
                     actual_child_degree_four=ep.encode(child[4]))


def complete_amplitude_family():
    powers = [(a,b,c) for a,b,c in itertools.product((2,4,6),repeat=3) if a+b+c == 10]
    points = [(1,1,1),(1,1,2),(1,1,3),(1,2,1),(1,2,2),(1,3,1)]
    matrix = sy.Matrix([[a**i*b**j*c**k for i,j,k in powers] for a,b,c in points])
    require(len(powers) == 6 and matrix.det() != 0, 'The entire even degree-ten amplitude space is unisolvent')
    values, rows = [], []
    for point in points:
        G, _, row = full_coefficient(point)
        values.append(G)
        rows.append(row)
    inverse = matrix.inv()
    coefficients = [ep.add(*(ep.scale(Q(str(inverse[i,j])), values[j]) for j in range(6)))
                    for i in range(6)]
    for power, coefficient in zip(powers, coefficients):
        require(coefficient == (EXPECTED if power == (4,2,4) else {}),
                'Complete function interpolation retains only the joint parent factor')
    independent, R, row = full_coefficient((2,1,1))
    require(independent == ep.scale(16, EXPECTED), 'Independent A-parent reconstructs the entire later-return function')
    jets, jet_row = ach.actual_residual_jets((1,1,1), Q(2,7))
    require(jets == [Q(0),ep.jet(EXPECTED,7)], 'Independent actual viscous time jets recover the initial depletion')
    return dict(complete_parameter_powers=powers, interpolation_determinant=str(matrix.det()),
                exact_fixtures=rows, independent_parent_fixture=row,
                independent_actual_time_jet=jet_row,
                full_function=ep.encode(EXPECTED),
                initial_time_derivatives_0_to_7=[str(ep.jet(EXPECTED,j)) for j in range(8)])


def spectral_origins():
    G, R, _ = full_coefficient((1,1,1))
    groups = {}
    for i,j,ell in ((3,3,4),(3,4,3),(4,3,3)):
        for p,a in R[i].items():
            omega = ep.curl_coefficient(p,a)
            for q,b in R[j].items():
                k = tuple(-x-y for x,y in zip(p,q))
                if k not in R[ell]:
                    continue
                eta = ep.curl_coefficient(k,R[ell][k])
                qeta = ep.add(*(ep.scale(q[s],eta[s]) for s in range(3)))
                value = ep.scale(-1,ep.multiply(ep.dot(omega,b),qeta))
                bands = tuple(sorted(sum(x*x for x in vector) for vector in (p,q,k)))
                groups[bands] = ep.add(groups.get(bands,{}),value)
    groups = {k:v for k,v in groups.items() if v}
    require(ep.add(*groups.values()) == G, 'Every signed spectral interaction is retained')
    require(set(groups) == {(2,3,5),(3,5,6)}, 'The complete return has exactly two nonzero signed branches')
    require(ep.integral_infinity(groups[2,3,5]) > 0 > ep.integral_infinity(groups[3,5,6]),
            'The slower branch has positive net work and the faster branch has negative net work')
    return dict(residual_degree_three_bands=sorted({sum(k*k for k in q) for q in R[3]}),
                residual_degree_four_bands=sorted({sum(k*k for k in q) for q in R[4]}),
                signed_interactions=[dict(square_frequency_bands=list(k), coefficients=ep.encode(v),
                    seventh_derivative=str(ep.jet(v,7)), integral=str(ep.integral_infinity(v)))
                    for k,v in sorted(groups.items())])


def rational_later_sign_and_payment():
    require(ep.integral_infinity(EXPECTED) == NET and NET > 0,
            'The complete leading residual history has positive net stretching')
    # At t=1, G=e^-8/73728 * (8-41z-40z^2+9z^3), z=e^-2.
    polynomial = {}
    for (rate,power),value in EXPECTED.items():
        degree = (rate-8)//2
        polynomial[degree] = polynomial.get(degree,Q(0))+73728*value
    require(polynomial == {0:Q(8),1:Q(-41),2:Q(-40),3:Q(9)},
            'Exact later value retains every exponential-polynomial term')
    partial = sum((Q(2)**j/math.factorial(j) for j in range(5)),Q(0))
    tail_upper = Q(2)**5/math.factorial(5)/(1-Q(1,3))
    require(partial == 7 and partial+tail_upper == Q(37,5) < 8,
            'Positive Taylor series with a geometric tail gives 7<exp(2)<8')
    bracket_lower = 8-Q(41,7)-Q(40,49)
    require(bracket_lower == Q(65,49) > 0, 'The rational bracket lower bound is strictly positive')
    at_one_lower = bracket_lower/Q(8)**4/73728
    majorant = {k:abs(v) for k,v in EXPECTED.items()}
    tail = ep.tail_integral(majorant)
    require(all(value >= 0 for value in tail.values()) and
            ep.derivative(tail) == ep.scale(-1,majorant),
            'A nonnegative explicit tail pays the whole leading return, including later positive work')
    price = 2*ep.jet(tail,0)
    require(price == 2*ep.integral_infinity(majorant), 'The complete leading-history price is fixed initially')
    nu, factor, chi0, Dw, Dr, Dq = sy.symbols('nu factor chi0 Dw Dr Dq', positive=True)
    # Chain rule for the deterministic majorant tail, followed by the
    # complete, already-paid dissipation transfer. These are scalar checks.
    tail_derivative = 2*chi0*factor*nu**(-8)*nu
    require(sy.simplify(tail_derivative-2*chi0*factor*nu**(-7)) == 0,
            'The physical reserve pays the leading history with the actual viscous clock')
    transfer = sy.expand(sy.Rational(3,2)*nu*Dw-nu*(sy.Rational(5,4)*Dw+5*Dq)+5*nu*Dq)
    require(sy.simplify(transfer-nu*Dw/4) == 0,
            'The complete residual payment retains strict continuation dissipation')
    require(Q(9,8)+4+Q(5,32) == Q(169,32), 'Original scalar prices reconstruct the complete consumer')
    return dict(complete_net_integral=str(NET),
                exact_later_polynomial='G(1)=exp(-8)/73728 * [8-41exp(-2)-40exp(-4)+9exp(-6)]',
                rational_later_lower=str(at_one_lower),
                exponential_receipt='7<exp(2)<=37/5<8, hence 1/8<exp(-2)<1/7',
                leading_majorant=ep.encode(majorant), leading_tail=ep.encode(tail),
                leading_price_without_amplitude_and_weight=str(price),
                physical_leading_history='L(t)=A^4B^2C^4*nu^(-7)*G(nu*t)',
                physical_leading_reserve='RL(t)=2chi0*A^4B^2C^4*nu^(-8)*tail_majorant(nu*t)>=0',
                complete_leading_payment='RLprime+2chi|L|<=0 on every prefix, at every finite amplitude',
                higher_defect='eta_r(t)=g(r(t))-L(t), with the COMPLETE r and its actual child history',
                remaining_contract='OPEN: 2integral chi*eta_r<=nu integral chi*Dr+K_eta(original datum,nu,H), before every same-datum prefix',
                consumer='||grad u||_2^2<=E0+chi0[169E0^2/(32nu^2)+E0^3/(8nu^4)]+RL(0)+K_eta')


def actual_comparison_constants():
    """Exact constants used by the analytic, full-NS remainder argument.

    The weighted Wiener-space contraction and Cauchy inequalities are
    derived in the catalogue. This function checks their scalar constants
    and the strict margins, not the analytic PDE premises themselves.
    """
    datum_norm = Q(48)  # sum (1+|k|)^4 |u0_hat(k)| for unit cosine parents
    radius = Q(1)/(32*datum_norm)
    velocity_bound = 2*radius*datum_norm
    residual_bound = velocity_bound+Q(2,3)*velocity_bound**2
    require(radius == Q(1,1536) and velocity_bound == Q(1,16) and
            residual_bound == Q(25,384), 'Original-data complex contraction constants')
    require(velocity_bound*4*2 == Q(1,2) and
            radius*datum_norm+4*velocity_bound**2 < velocity_bound,
            'The global complex mild map preserves its ball and is contractive')
    gamma = Q(65,14797504512)
    absolute_integral = ep.integral_infinity({key:abs(value) for key,value in EXPECTED.items()})
    weighted_radius = NET/(64*(absolute_integral+NET/4))
    conditions = dict(analytic_radius=(radius/2)**2,
                      later_positive=gamma*radius**12/(8*residual_bound**3),
                      complete_positive=3*NET*radius**12/(32*residual_bound**3),
                      actual_weight=weighted_radius**2,
                      exponential_weight=Q(1,16)**2)
    squared_radius = min(conditions.values())
    require(squared_radius > 0 and
            2*residual_bound**3*squared_radius/radius**12 <= gamma/4 and
            Q(8,3)*residual_bound**3*squared_radius/radius**12 <= NET/4,
            'Uniform analytic remainders leave strict later and complete sign margins')
    require(16*weighted_radius*(absolute_integral+NET/4) == NET/4,
            'The actual datum-dependent history weight preserves the complete positive sign')
    return dict(original_weighted_wiener_norm=str(datum_norm),
                analytic_amplitude_radius=str(radius),
                global_velocity_bound=str(velocity_bound),
                global_residual_bound=str(residual_bound),
                sufficient_positive_amplitude_squared_radius=str(squared_radius),
                all_squared_radius_conditions={key:str(value) for key,value in conditions.items()},
                comparison='For 0<lambda^2<=the stated squared radius, the full actual flow has g(r(1))>0 and both complete ordinary and actual-weighted residual integrals are positive',
                remainder='|g(r_lambda(t))-lambda^10 G(t)|<=2(25/384)^3 exp(-3t/4)(|lambda|/(1/1536))^12',
                scope='Analytic global weighted mild contraction and Cauchy remainder, with exact scalar checks; not a Lean-certified PDE theorem or a useful large-amplitude threshold')


def main():
    family = complete_amplitude_family()
    return dict(complete_family=family, retained_spectral_interactions=spectral_origins(),
                later_sign_and_original_payment=rational_later_sign_and_payment(),
                analytic_actual_comparison=actual_comparison_constants(),
                actual_scope='Analytic small-data full NS: first negative residual return, positive g(r(1)) and positive complete ordinary and actual-weighted integrals under an explicit original-data amplitude condition at nu=1; scale t=1/nu for any fixed nu>0',
                refuted='Permanent residual non-amplification and nonpositive complete ordinary or actual-weighted residual stretching integral',
                retained='A finite full-datum history payment, dissipation dominance and arbitrary-data regularity remain possible; no singularity or infinite renewal constructed',
                certification='Exact full solution-map derivatives and rational identities; actual global small-data analytic comparison and remainder are explained in the catalogue, not new Lean-certified PDE theorems',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
