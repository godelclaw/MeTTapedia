#!/usr/bin/env python3
"""Actual pressure feedback in the passively normalized Cauchy history.

The fixtures retain the entire canonical pressure and first NS time jet.
Classical smooth local existence and the stochastic moment identities
transfer their strict coefficients to actual short unforced histories.
These analytic arguments are not Lean proofs or numerical trajectories.

On the normalized periodic domain set
 V=(sin z-sin y+cos y,sin x-sin z,sin y-sin x),
 W=(0,sin^(2m)(Lx)cos(Lx),0), u0=A(V+sign M W), m>=3,L>=2.
At the origin S0=0 and omega0=2A(1,1,1). The signs have identical modal
Gram matrices and local velocity derivatives through order 2m-1.

For the preceding Cauchy payoff F, Q and active log gain eta, put
 C=E(aF)/E F-E a. At the origin C(0)=C_t(0)=0. If r=eps^2+12A^2,
 g=M gamma_m,L, the exact initial laws are

 bar_a_t=8A^4(sign g-3)/r,
 eta_tt=8A^4(sign g-3)/r+16nu A^5/r^2,
 C_tt=-64nu A^6(eps^2+4sign g A^2)/r^3.

For sufficiently large g, the first tilt correction opposes the pressure
turn in both phases. Its positive part nevertheless cannot be charged
pointwise to a universal multiple of the actual HJB optimizer action
nu|grad eta|^2: in the minus phase the small-time ratio tends to
2(4g A^2-eps^2)/r, unbounded as g increases. The signed complete source,
original-data allowances and integrated-history estimates remain separate.
No infinite renewal, singularity or arbitrary-data payment is asserted.
"""
import json
from fractions import Fraction as Q

import sympy as s

from caloric_tangent_projection import normalize
from current_spectrum_renewal import moment, require, zero
from cyclic_pressure_history import velocity_time_jets
from helicity_renewal import coefficient, conjugate, modes
from solenoidal_geometric_cost import add, f, harmonic, pm, scale


def value(field):
    return s.Rational(f.evaluate(field))


def vector(field):
    return s.Matrix([value(row) for row in field])


def matrix(field):
    return s.Matrix([[value(entry) for entry in row] for row in field])


def profile(m, ell):
    n = 2*m+1
    out = {}
    coefficients = []
    for j in range(m+1):
        frequency = 2*j+1
        c = Q((-1)**j*int(s.binomial(n, m-j))*frequency, 4**m*n)
        out = f.add(out, f.scale(c, harmonic((ell*frequency, 0, 0), 'cos')))
        coefficients.append((frequency, c))
    return [{}, out, {}], coefficients


def pressure_coefficient(m, ell):
    a = s.Rational(1, ell)
    integral = 1/(a*a+1)
    for j in range(1, m+1):
        n = 2*j+1
        integral *= s.Rational(n*(n-1))/(a*a+n*n)
    return s.factor(2*integral/((2*m+1)*ell**2))


def base():
    sx, sy, sz = [harmonic(tuple(int(i == j) for i in range(3))) for j in range(3)]
    cy = harmonic((0, 1, 0), 'cos')
    return [f.add(sz, f.scale(-1, sy), cy), f.add(sx, f.scale(-1, sz)),
            f.add(sy, f.scale(-1, sx))]


def exact_fixture(m, ell, amplitude, nu, eps, g):
    require(m >= 3 and ell >= 2, 'the flat mode support is separated from the base')
    w, coefficients = profile(m, ell)
    gamma = pressure_coefficient(m, ell)
    zero(gamma-2*sum(s.Rational(c)/((ell*n)**2+1) for n, c in coefficients),
         'the full inverse-Laplacian coefficient equals its positive Laplace integral')
    require(gamma > 0, 'nonzero pressure coupling at every checked member')
    require(not set(modes(base())) & set(modes(w)), 'the full velocity Fourier supports are disjoint')
    field = dict(w[1])
    for order in range(2*m):
        zero(value(field), ('hidden input vanishes to the stated local order', order))
        field = f.diff(field, 0)
    amplitude, nu, eps, g = map(s.Rational, [amplitude, nu, eps, g])
    r = eps**2+12*amplitude**2
    remote = Q(g/gamma)
    rows = []
    fields = []
    for sign in [1, -1]:
        u = normalize(scale(Q(amplitude), add(base(), scale(sign*remote, w))))
        fields.append(u)
        jets, pressures = velocity_time_jets(u, Q(nu), 1)
        require(pm.divergence(u) == {}, 'actual full incompressibility')
        require(all(not row.get((0, 0, 0), f.ZERO) for row in u), 'the full initial velocity is mean zero')
        require(s.Matrix(modes(u)).rank() == 3, 'all three spatial directions are retained')
        b = matrix(f.jac(u))
        sj = matrix(f.jac(jets[1]))
        strain, strain_t = (b+b.T)/2, (sj+sj.T)/2
        require(strain == s.zeros(3), 'actual initial core strain vanishes')
        omega = f.curl(u)
        om = vector(omega)
        require(om == 2*amplitude*s.ones(3, 1), 'same nonzero actual initial vorticity')
        require(vector(f.curl(jets[1])) == -nu*om, 'actual physical vorticity initially decays in both phases')
        hessian = matrix(f.hess(pressures[0]))
        expected_hessian = amplitude**2*s.Matrix([[2, -sign*g, 0], [-sign*g, 2, 0], [0, 0, 2]])
        require(hessian == expected_hessian, 'the ENTIRE canonical pressure gives the stated phase response')
        zero(2*s.Rational(pm.mean(f.dot(u, jets[1])))+2*nu*moment(u, 2),
             'the actual full unforced kinetic energy identity')
        numerator = f.dot(omega, f.matvec(f.jac(u), omega))
        radius = f.add({(0, 0, 0):f.QQ_I.convert(eps**2)}, f.dot(omega, omega))
        zero(value(radius)-r, 'the original regularizer is retained')
        zero(value(numerator), 'initial directed stretching is exactly zero')
        grad_n, grad_r = vector(f.grad(numerator)), vector(f.grad(radius))
        grad_a = grad_n/r
        lap_a = value(f.lap(numerator))/r-2*grad_n.dot(grad_r)/r**2
        bar_t = (om.T*strain_t*om)[0]/r
        eta_tt = bar_t-vector(u).dot(grad_a)+nu*lap_a+nu*grad_r.dot(grad_a)/r
        ordinary_tt = bar_t-vector(u).dot(grad_a)+nu*lap_a
        zero(bar_t-8*amplitude**4*(sign*g-3)/r, 'actual pressure starts the directed turn')
        zero(eta_tt-bar_t-16*nu*amplitude**5/r**2, 'the actual passive-normalized gain has its full second jet')
        zero(eta_tt-ordinary_tt+16*nu*amplitude**5/r**2, 'the centered Jensen correction can be strictly negative')
        # At t=0 the vector is deterministic. The exact first difference of
        # tilted and ordinary direction tensors is 2nu grad log F0.grad Q0.
        qtilt_t = s.zeros(3)
        for j in range(3):
            dw = vector([f.diff(v, j) for v in omega])
            dq = (dw*om.T+om*dw.T)/r-om*om.T*grad_r[j]/r**2
            qtilt_t += 2*nu*(grad_r[j]/(2*r))*dq
        covariance_tt = 2*s.trace(strain_t*qtilt_t)
        predicted = -64*nu*amplitude**6*(eps**2+4*sign*g*amplitude**2)/r**3
        zero(covariance_tt-predicted, 'actual joint stochastic tilt retains the full hidden pressure phase')
        action_coefficient = nu*grad_a.dot(grad_a)
        zero(action_coefficient-16*nu*amplitude**6/r**2, 'the actual active HJB optimizer action starts at this coefficient')
        require(g > max(3, eps**2/(4*amplitude**2), 2*nu*amplitude/r-3),
                'the chosen fixtures have strict opposite turns and the favorable signed feedback')
        require(bar_t*covariance_tt < 0, 'the first joint tilt opposes the pressure-induced turn in either phase')
        relative_depletion = -covariance_tt/(2*bar_t)
        require(relative_depletion > 0, 'the actual local ratio |bar a|/|E a| starts strictly decreasing')
        require(sign*eta_tt > 0, 'actual active directional gain has opposite second-order signs')
        if sign == -1:
            ratio = covariance_tt/(2*action_coefficient)
            zero(ratio-2*(4*g*amplitude**2-eps**2)/r, 'exact positive-tilt to actual control-action ratio')
            require(ratio > 1, 'unit action absorption fails on this actual NS fixture')
        else:
            ratio = None
        rows.append(dict(sign=sign, pressure_modes=len(pressures[0]), actual_first_NS_modes=len(modes(jets[1])),
            bar_a_t=str(bar_t), eta_tt=str(eta_tt), covariance_tt=str(covariance_tt),
            active_action_t2_coefficient=str(action_coefficient),
            relative_tilt_depletion_rate=str(relative_depletion),
            positive_tilt_to_action_ratio=None if ratio is None else str(ratio),
            full_initial_energy=str(moment(u, 0)), full_initial_helicity=str(pm.mean(f.dot(u, omega)))))
    for k in modes(fields[0]):
        plus, minus = coefficient(fields[0], k), coefficient(fields[1], k)
        for i in range(3):
            for j in range(3):
                require(conjugate(plus[i])*plus[j] == conjugate(minus[i])*minus[j],
                        'the entire modal Gram matrix is identical, including helicity information')
    zero(moment(fields[0], 0)-moment(fields[1], 0), 'same full initial kinetic reserve')
    return dict(m=m, ell=ell, amplitude=str(amplitude), viscosity=str(nu), regularizer=str(eps),
                gamma=str(gamma), remote_amplitude=str(remote), flat_jet_order=2*m-1,
                full_modal_Gram_equal=True, rows=rows)


def uniform_ratio():
    a, eps, g, nu = s.symbols('A eps g nu', positive=True)
    r = eps**2+12*a*a
    ctt = 64*nu*a**6*(4*g*a*a-eps**2)/r**3
    action = 16*nu*a**6/r**2
    ratio = s.factor(ctt/(2*action))
    zero(s.diff(ratio, g)-8*a*a/r, 'the local action ratio is unbounded with hidden parent amplitude')
    return dict(positive_phase='bar_a_t>0, first covariance correction<0',
                negative_phase='bar_a_t<0, first covariance correction>0',
                ratio=str(ratio), unbounded_with_g=True,
                refuted='universal pointwise positive covariance absorption by nu|grad eta|^2',
                not_refuted=['signed complete-history payment', 'full-original-datum allowances', 'NS regularity'],
                physical_NS_history_transfer='classical local existence and strict actual stochastic time jets; analytic',
                all_horizon_bound=False, arbitrary_data_payment='OPEN')


def actual_abc_startup(a, b, c, nu, eps):
    sx, sy, sz = [harmonic(tuple(int(i == j) for i in range(3))) for j in range(3)]
    cx, cy, cz = [harmonic(tuple(int(i == j) for i in range(3)), 'cos') for j in range(3)]
    a, b, c, nu, eps = map(s.Rational, [a, b, c, nu, eps])
    u = normalize([f.add(f.scale(a, sz), f.scale(c, cy)),
                   f.add(f.scale(b, sx), f.scale(a, cz)),
                   f.add(f.scale(c, sy), f.scale(b, cx))])
    jets, pressures = velocity_time_jets(u, Q(nu), 1)
    omega = f.curl(u)
    for row, target in zip(omega, u):
        f.equal(row, target, 'the ABC fixture is Beltrami at every spatial point')
    for row, target in zip(jets[1], u):
        f.equal(row, f.scale(-nu, target), 'the full actual ABC NS tangent is pure viscous decay')
    for row in u:
        f.equal(f.lap(row), f.scale(-1, row), 'the exact ABC history stays on its heat eigenfield')
    total = a*a+b*b+c*c
    pairs = a*a*b*b+b*b*c*c+c*c*a*a
    db = f.jac(u)
    f.equal(f.add(*(f.mul(z, z) for row in db for z in row)),
            {(0, 0, 0):f.QQ_I.convert(total)}, 'global ABC gradient bound pays a finite original exponential allowance')
    db0 = matrix(db)
    strain = (db0+db0.T)/2
    om = vector(omega)
    r = eps**2+om.dot(om)
    q = om*om.T/r
    gradient = []
    covariance_rate = 0
    cross_rate = 0
    for j in range(3):
        dw = vector([f.diff(v, j) for v in omega])
        ds = matrix([[f.diff(v, j) for v in row] for row in f.jac(u)])
        ds = (ds+ds.T)/2
        dr = 2*om.dot(dw)
        dq = (dw*om.T+om*dw.T)/r-om*om.T*dr/r**2
        grad_a = s.trace(ds*q)+s.trace(strain*dq)
        gradient.append(grad_a)
        covariance_rate += 2*nu*(dr/(2*r))*s.trace(strain*dq)
        cross_rate += 2*nu*(dr/(2*r))*grad_a
    zero(s.trace(strain*q)-3*a*b*c/r, 'actual ABC directed initial reward')
    zero(covariance_rate-4*nu*a*b*c*(r*total-3*pairs)/r**3,
         'full unequal-parent ABC covariance birth on an exact regular NS flow')
    action_t2 = nu*sum(v*v for v in gradient)
    gamma_source_rate = covariance_rate+cross_rate
    zero(gamma_source_rate-6*nu*a*b*c*(r*total-4*pairs)/r**3,
         'the complete signed centered-Jensen defect retains its cross-gradient cancellation')
    require(covariance_rate > 0 and action_t2 > 0, 'the selected ABC action ratios are nondegenerate')
    if a == b == c == s.Rational(1, 2) and nu == eps == 1:
        zero(covariance_rate-s.Rational(24, 343), 'actual weak ABC covariance coefficient')
        zero(gamma_source_rate-s.Rational(27, 343), 'the complete signed defect is positive on the actual weak ABC flow')
        zero(action_t2-s.Rational(3, 9604), 'actual weak ABC action coefficient')
        zero(gamma_source_rate/action_t2-252, 'complete pointwise signed-defect price ratio diverges as252/t')
        zero((gamma_source_rate/2)/(action_t2/3)-378, 'complete expected-history price ratio diverges as378/S')
    return dict(actual_NS='u(t)=exp(-nu t)(a sin z+c cos y,b sin x+a cos z,c sin y+b cos x)',
                parent_amplitudes=list(map(str, [a, b, c])), viscosity=str(nu), regularizer=str(eps),
                globally_regular=True, positive_viscosity=True, complete_pressure_modes=len(pressures[0]),
                initial_directed_reward=str(3*a*b*c/r), actual_initial_vorticity_squared=str(om.dot(om)),
                covariance_t_coefficient=str(covariance_rate),
                signed_Gamma_source_t_coefficient=str(gamma_source_rate), Gamma_t2_coefficient=str(gamma_source_rate/2),
                active_optimizer_action_t2_coefficient=str(action_t2),
                positive_signed_defect_to_action_leading_pointwise_ratio=None if gamma_source_rate <= 0 else str(gamma_source_rate/action_t2)+'/t',
                positive_signed_defect_to_action_leading_expected_history_ratio=None if gamma_source_rate <= 0 else str(3*gamma_source_rate/(2*action_t2))+'/S',
                finite_datum_dependent_homogeneous_action_price=False,
                full_signed_defect_homogeneous_action_price=False if gamma_source_rate > 0 else 'not decided by this coefficient',
                finite_original_exponential_allowance='integral_0^H exp(sup eta)dt<=H exp(sqrt(a^2+b^2+c^2)/nu)',
                additive_original_allowance_refuted=False, recurrence_after_later_reactivation_asserted=False)


def unequal_parent_law():
    a, b, c, eps, nu, lam = s.symbols('a b c eps nu lam', positive=True)
    total = a*a+b*b+c*c
    pairs = a*a*b*b+b*b*c*c+c*c*a*a
    r = eps**2+total
    om = s.Matrix([c, a, b])
    db = s.Matrix([[0, 0, a], [b, 0, 0], [0, c, 0]])
    strain = (db+db.T)/2
    q = om*om.T/r
    derivatives = [(s.Matrix([0, b, 0]), s.Matrix([[0, 0, -b/2], [0, 0, 0], [-b/2, 0, 0]])),
                   (s.Matrix([0, 0, c]), s.Matrix([[0, -c/2, 0], [-c/2, 0, 0], [0, 0, 0]])),
                   (s.Matrix([a, 0, 0]), s.Matrix([[0, 0, 0], [0, 0, -a/2], [0, -a/2, 0]]))]
    covariance, cross = 0, 0
    for dw, ds in derivatives:
        dr = 2*om.dot(dw)
        dq = (dw*om.T+om*dw.T)/r-om*om.T*dr/r**2
        covariance += 2*nu*(dr/(2*r))*s.trace(strain*dq)
        cross += 2*nu*(dr/(2*r))*(s.trace(ds*q)+s.trace(strain*dq))
    zero(s.expand(r**3*(covariance-4*nu*a*b*c*(r*total-3*pairs)/r**3)),
         'all-parameter ABC covariance law from the complete physical point jets')
    zero(s.expand(r**3*(covariance+cross-6*nu*a*b*c*(r*total-4*pairs)/r**3)),
         'all-parameter signed ABC defect law, without discarding cross terms')
    imbalance = total**2-4*pairs
    zero(imbalance+(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c),
         'the balanced versus dominant-parent polynomial has its exact factorization')
    coefficient = 6*nu*a*b*c*(eps**2*total+imbalance)/(eps**2+total)**3
    dominant = 18*nu*lam**5*(11*eps**2+45*lam**2)/(eps**2+11*lam**2)**3
    zero(coefficient.subs({a:3*lam, b:lam, c:lam}, simultaneous=True)-dominant,
         'the complete signed defect is positive for the whole dominant-parent family, at every amplitude')
    require(dominant.is_positive, 'the strong-vorticity obstruction is not a small-regularizer artifact')
    return dict(Gamma_tt='6nu abc[(eps^2+Sigma)Sigma-4Pi]/(eps^2+Sigma)^3',
                definitions='Sigma=a^2+b^2+c^2,Pi=a^2b^2+b^2c^2+c^2a^2',
                dominant_parents='(a,b,c)=(3lambda,lambda,lambda),lambda>0',
                dominant_coefficient=str(dominant), positive_at_arbitrarily_large_vorticity=True,
                covariance_and_cross_gradient_cancellation_retained=True)


def main():
    fixtures = [exact_fixture(3, 2, 1, 1, 1, s.Rational(54, 13)),
                exact_fixture(4, 3, s.Rational(3, 2), s.Rational(2, 3), s.Rational(5, 4), 5)]
    print(json.dumps(dict(fixtures=fixtures, uniform_family=uniform_ratio(),
        actual_ABC_startup=[actual_abc_startup(s.Rational(1, 2), s.Rational(1, 2), s.Rational(1, 2), 1, 1),
                            actual_abc_startup(1, 1, 1, 1, 1), actual_abc_startup(30, 10, 10, 1, 1)],
        unequal_parent_law=unequal_parent_law(),
        analytic_actual_unforced_local_histories=True, new_Lean_declarations=0, new_axioms=0,
        numerical_NS_histories=0, arbitrary_data_NS_regularity='OPEN'), indent=2))


if __name__ == '__main__':
    main()
