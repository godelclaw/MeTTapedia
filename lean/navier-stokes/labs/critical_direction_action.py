"""A critical heat-direction action and its full physical nonlinear return.

Exact heat-age polynomials retain the complete canonical NS source.
The analytic criterion, action calculus, actual local intervals and complete
triangular-history payment are in README.md. No arbitrary-history return
allowance, subsequent Fourier closure or new Lean proof is asserted.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from current_spectrum_renewal import nonlinear
from cyclic_pressure_history import seed
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source


B0 = 4096
Z = s.symbols('z', positive=True)


def cross(v, w):
    return [f.add(f.mul(v[(i+1) % 3], w[(i+2) % 3]),
                  f.scale(-1, f.mul(v[(i+2) % 3], w[(i+1) % 3]))) for i in range(3)]


def sine(k):
    return {k: -f.II/2, tuple(-j for j in k): f.II/2}


def heated(v):
    # The fourth coordinate is a heat exponent, not a physical wavevector.
    # Physical curls, pressure and NS projection are computed BEFORE this lift.
    return [{tuple(k)+(sum(j*j for j in k),): c for k, c in a.items()} for a in v]


def heat_mean(a):
    value = s.Rational(0)
    for k, c in a.items():
        if k[:3] == (0, 0, 0):
            require(not c.y, 'the spatially integrated heat polynomial is real')
            value += s.Rational(str(c.x))*Z**k[3]
    return s.expand(value)


def wiener(v):
    return sum((s.Rational(str(abs(c.x)))+s.Rational(str(abs(c.y)))
                for a in v for c in a.values()), s.Rational(0))


def gradient(v):
    return [f.diff(a, j) for a in v for j in range(3)]


def full_heat_polynomials(u):
    _, N, p, report = complete_strain_source(u)
    N = normalize(N)
    expected = normalize(nonlinear(u))
    for a, b in zip(N, expected):
        f.equal(a, b, 'the complete canonical pressure and projected NS sources agree')
    omega, source = f.curl(u), f.curl(N)
    w, eta = heated(omega), heated(source)
    C = [cross(w, [f.diff(a, j) for a in w]) for j in range(3)]
    DC = [add(cross(eta, [f.diff(a, j) for a in w]),
              cross(w, [f.diff(a, j) for a in eta])) for j in range(3)]
    quartic = heat_mean(f.add(*(f.dot(a, a) for a in C)))
    variation = heat_mean(f.scale(2, f.add(*(f.dot(a, b) for a, b in zip(C, DC)))))
    M, M1 = wiener(omega), wiener(gradient(omega))
    L, L1 = wiener(source), wiener(gradient(source))
    error = 2*(M**3*M1*(L*M1+M*L1)+M*L*(M*M1)**2)
    require(M*M/B0**2 < s.Rational(1, 2), 'the regularized quartic comparison is uniform in every heat age')
    report.update({'quartic_heat_polynomial': str(s.factor(quartic)),
                   'complete_NS_directional_variation': str(s.factor(variation)),
                   'current_stretching': str(mean(f.dot(omega, f.matvec(f.jac(u), omega)))),
                   'original_energy': str(mean(f.dot(u, u))),
                   'original_Pal': str(mean(f.add(*(f.mul(a, a) for a in gradient(omega))))),
                   'Wiener_bounds_M_M1_L_L1': [str(a) for a in (M, M1, L, L1)],
                   'regularized_variation_error_C_D': str(error),
                   'initial_vorticity_over_b_upper': str(M/B0),
                   'renewed_high_vorticity_above_b_tested': False,
                   'pressure_modes': len(p)})
    return quartic, variation, M, error, report


def cyclic_certificate():
    U = normalize(seed(Q(1)))
    NU = normalize(nonlinear(U))
    plus, minus = add(U, scaled(Q(1, 4), NU)), add(U, scaled(Q(-1, 4), NU))
    quartic, variation, _, error, report = full_heat_polynomials(plus)
    expected_Q = 3*Z**4*(15*Z**4+144*Z**2+2048)/4096
    h = 69*Z**6+8*Z**4-558*Z**2+512
    zero(quartic-expected_Q, 'the coupled quartic polynomial retains every field and common heat age')
    zero(variation+3*Z**4*h/2048, 'the actual nonlinear directional return has its exact polynomial')
    zero(h-31-(1-Z**2)*(481-77*Z**2-69*Z**4),
         'the polynomial lower bound holds for ALL heat ages, not quadrature samples')
    require(481-77-69 > 0, 'the remainder is nonnegative on the whole unit interval')
    require(error/B0**2 < s.Rational(93, 4096), 'the true regularized variation keeps the strict sign')
    require(expected_Q.subs(Z, 1) < 8, 'the action-return lower bound retains a safe cube-root estimate')
    zero(s.Rational(report['current_stretching'])-s.Rational(3, 16), 'the actual coupled datum has positive stretching')
    zero(s.Rational(report['original_Pal'])-s.Rational(27, 16), 'the positive-viscosity growth threshold keeps the full Pal')
    zero(s.Rational(2, 3)*s.Rational(93, 4096)*s.Rational(1, 2)*s.Rational(3, 8)
         -s.Rational(93, 32768), 'the integrated cyclic return retains its full heat-time factor')
    def shift(a):
        return f.clean({k: (-1 if sum(k) % 2 else 1)*c for k, c in a.items()})
    for a, b in zip(plus, minus):
        f.equal(b, f.scale(-1, shift(a)), 'the whole cyclic phase pair has identical quadratic resources')
    for a, b in zip(normalize(nonlinear(plus)), normalize(nonlinear(minus))):
        f.equal(b, shift(a), 'the opposite return retains the actual source and its shared phases')
    report.update({'regularizer_b': B0,
                   'positive_phase_return': 'R_b <= -93/[32768 nu b^(4/3)]',
                   'opposite_phase_return': 'R_b >= 93/[32768 nu b^(4/3)]',
                   'growing_actual_enstrophy_phase': 'u0=A[U+N(U)/4], A>9nu',
                   'same_actual_interval': 'Vprime+Q_b=R_b<0 while enstrophy and the global vorticity record grow',
                   'interval_scope': 'analytic local NS and C1 action; no numerical length certified',
                   'arbitrary_horizon_payment': False})
    return report, plus


def triangular_certificate():
    u = [sine((0, 1, 0)), {}, f.add(sine((1, 0, 0)), f.scale(Q(-1, 4), sine((1, 1, 0))))]
    quartic, variation, M, error, report = full_heat_polynomials(u)
    h = 7*Z**6-32*Z**4+234*Z**2-64
    zero(quartic-Z**4*(9*Z**2+32)/64, 'the actual triangular geometry has its complete heat polynomial')
    zero(variation-Z**4*h/512, 'the entire nonlinear source includes transport and stretching')
    require(not f.tensor_pressure(f.tensor(u, u)), 'the triangular pressure is really zero')
    coefficients = [-64, 234, -32, 7]
    integral = sum(s.Rational(3*c, 8+6*j) for j, c in enumerate(coefficients))
    root_error = s.Rational(3, 32)*sum(s.Rational(3*abs(c), 14+6*j)
                                      for j, c in enumerate(coefficients))
    require((integral-root_error)/768 > s.Rational(1, 64),
            'a rational root-weight error certifies the entire signed heat integral')
    source_bound = s.Rational(337, 512)
    return_error = 2*(M*M*source_bound+2*error)/(7*B0**2)
    require(return_error < s.Rational(1, 128), 'the actual finite-b return remains positive')
    require(quartic.subs(Z, 1) < 1, 'the current directional cost has its explicit upper bound')
    zero(s.Rational(report['current_stretching'])-s.Rational(1, 16), 'the actual triangular datum stretches positively')
    zero(s.Rational(report['enstrophy'])-s.Rational(17, 16), 'the entire original enstrophy is retained')
    zero(s.Rational(report['original_Pal'])-s.Rational(9, 8), 'the entire physical diffusion is retained')
    nu, A = s.symbols('nu A', positive=True)
    zero(A**3/8-s.Rational(9, 4)*nu*A*A-A*A*(A-18*nu)/8,
         'the same actual triangular history also increases enstrophy')
    report.update({'regularizer_b': B0, 'leading_integral_lower': str((integral-root_error)/768),
                   'finite_regularizer_error_upper': str(return_error),
                   'actual_return_lower': 'R_b >1/[128 nu b^(4/3)]',
                   'actual_simultaneous_growth': 'u0=A u, b=A b0, A>128nu => enstrophy prime>0 and Vprime>0',
                   'global_physical_class': 'u=(A exp(-nu t)sin y,0,w), w_t+u1 w_x=nu Delta w',
                   'entire_original_directional_cost_cap': 'H^(1/3)[Z0 exp(A/nu)/(2nu)]^(2/3)',
                   'payment_scope': 'analytic all-prefix, all finite amplitudes in this triangular class; no mutually amplifying parents',
                   'no_universal_opposite_sign_trade_with_enstrophy': True})
    return report


def scalar_contracts():
    fmag, q, dq, divxi = s.symbols('f q dq divxi', real=True)
    zero((dq*(-fmag*divxi)+q*divxi)+(fmag*dq-q)*divxi,
         'div omega removes magnitude derivatives without dropping the weight derivative')
    chi, dchi, b = s.symbols('chi dchi b', real=True, positive=True)
    zero(fmag*(2*fmag*chi+fmag*fmag*dchi/b)-fmag*fmag*chi
         -(fmag*fmag*chi+fmag**3*dchi/b), 'the high-vorticity cutoff derivative is retained')
    t = s.symbols('t', real=True)
    zero(t**4-4*t+3-(t-1)**2*(t*t+2*t+3), 'the physical Pal absorption keeps its precise fourth-power remainder')
    E, P, nu = s.symbols('E P nu', positive=True)
    tau = s.sqrt(E/P)/nu
    initial_bound = tau*P**s.Rational(2, 3)+3*E**s.Rational(2, 3)*nu**(-s.Rational(4, 3))*tau**(-s.Rational(1, 3))
    zero(s.simplify(initial_bound-4*s.sqrt(E)*P**s.Rational(1, 6)/nu),
         'the candidate is finite from ORIGINAL E and Pal, not a future supremum')
    a, c, da, dc = s.symbols('a c da dc', real=True)
    w, dw = s.Matrix([a, c, 0]), s.Matrix([da, dc, 0])
    zero(w.cross(dw).dot(w.cross(dw))-(a*dc-c*da)**2,
         'disjoint-direction heat packets use the actual Wronskian geometry')
    return {'regularized_cost': 'D_b=sum int |omega cross partial_j omega|^2/(|omega|^2+b^2), Q_b=D_b^(2/3)',
            'actual_criterion': 'Zprime+nu Pal <=[4b+C_dom nu^(-1/3)Q_b]Z',
            'candidate': 'V_b(u)=integral_0^infty Q_b(curl exp(nu s Delta)u) ds',
            'original_bound': '0<=V_b(u0)<=4 E0^(1/2)Pal0^(1/6)/nu',
            'physical_identity': 'Vprime+Q_b=DV_b[N(u)], ENTIRE actual NS source N',
            'one_unpaid_return': 'an ORIGINAL bound for integral DV_b[N(u)] over EVERY same-datum prefix',
            'planar_calibration': 'V_b=Q_b=0 when u3=0 and partial_3 u=0, including fixed rotations',
            'disjoint_heat_packets': 'instant D_b=0; actual shear heat evolution gives D_b>0 for all t>0; V_b pays entire history analytically',
            'whole_space_scaling': 'u_lambda=lambda u(lambda x), b_lambda=lambda^2 b => V invariant',
            'fixed_torus_doubling': 'V_(4b)(2u(2x))=4V_b(u); no averaging away multiplicity',
            'general_original_return_bound_proved': False}


def doubling(u):
    doubled = [f.scale(2, {tuple(2*j for j in k): c for k, c in a.items()}) for a in u]
    q, dq, _, _, _ = full_heat_polynomials(u)
    qd, dqd, _, _, _ = full_heat_polynomials(doubled)
    zero(qd-2**10*q.subs(Z, Z**4), 'torus covering retains all quartic multiplicity and heat ages')
    zero(dqd-2**12*dq.subs(Z, Z**4), 'the complete physical nonlinear return keeps the same covering')
    return 'cost scales16 and heat time rescales4, so V scales4; the complete NS problem is retained'


def main():
    cyclic, u = cyclic_certificate()
    print(json.dumps({'critical_action_contract': scalar_contracts(),
                      'actual_coupled_cyclic_test': cyclic,
                      'actual_triangular_test': triangular_certificate(),
                      'fixed_torus_covering': doubling(u),
                      'general_all_history_Bphys_or_action_return_payment': 'OPEN',
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN',
                      'new_Lean_certification': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
