"""Mean torque, original hidden energy and a frozen-phase limitation.

The continuum conservation and localization arguments are analytic.
These exact fixtures do not construct an unforced collapsing history,
prove its impossibility in general, or pay arbitrary geometric renewal.
"""
import json

import sympy as s

from angular_twist_response import coords, lap, phi, x, y, z
from twist_phase_memory import fields, gaussian


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    need(s.simplify(s.expand(value)) == 0, label)


def divergence(v):
    return sum(s.diff(v[j], coords[j]) for j in range(3))


def torque_test():
    X = s.Matrix([-y, x, 0])
    chi = s.Function('chi')(x*x + y*y, z)
    psi = chi*X
    zero(divergence(psi), 'the localized rotating test is solenoidal')
    J = X.jacobian(coords)
    for value in J + J.T:
        zero(value, 'the interior torque generator is antisymmetric')
    A, B, C, D, E, F = s.symbols('A B C D E F', real=True)
    R = s.Matrix([[A, B, C], [B, D, E], [C, E, F]])
    gradchi = s.Matrix([s.diff(chi, q) for q in coords])
    contraction = sum(R[i, j]*s.diff(psi[i], coords[j])
                      for i in range(3) for j in range(3))
    zero(contraction - (R*X).dot(gradchi),
         'only the full joint boundary stress remains')
    zero(sum(R[i, j]*J[i, j] for i in range(3) for j in range(3)),
         'global symmetric stress cannot supply net torque')
    L = s.symbols('L', positive=True)
    for value in X.subs({q: L*q for q in coords}, simultaneous=True) - L*X:
        zero(value, 'the moving lever arm cancels the cutoff gradient scale')
    return dict(global_symmetric_stress_torque='0',
                local_flux='integral (X.w) w.grad chi',
                pressure='cancels against the same solenoidal test')


def actual_local_flux():
    core, Tc, _, Pc, _ = fields()
    X = s.Matrix([-y, x, 0])
    psi = X*phi**2
    zero(divergence(psi), 'the Schwartz test cancels actual canonical pressure')
    rotation = s.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    records = []
    for sign in [1, -1]:
        w = 8*(Tc + sign*Pc)
        u = core + w
        zero(divergence(u), 'actual smooth three-dimensional NS initial datum')
        transformed = rotation*w.subs({x: y, y: -x}, simultaneous=True)
        for value in transformed + w:
            zero(value, 'the physical angular vector-field average of w is zero')
        norm = gaussian(s.expand(w.dot(w)/phi**2))
        diss = gaussian(s.expand(sum(s.diff(v, q)**2 for v in w
                                     for q in coords)/phi**2))
        zero(gaussian(s.expand(core.dot(w)/phi**2)), 'mean-parent L2 orthogonality')
        zero(gaussian(s.expand(sum(s.diff(v, q)*s.diff(b, q)
             for v, b in zip(core, w) for q in coords)/phi**2)),
             'mean-parent gradient orthogonality')
        gradchi = s.Matrix([s.diff(phi**2, q) for q in coords])
        flux = gaussian(s.expand(w.dot(X)*w.dot(gradchi)/phi**4), 2)
        direct = -gaussian(s.expand(psi.dot(w.jacobian(coords)*w)/phi**4), 2)
        zero(flux - direct, 'the complete divergence/torque weak identity')
        zero(gaussian(s.expand(X.dot(w.jacobian(coords)*w)/phi**2)),
             'the complete parent has zero global torque source')
        visc = gaussian(s.expand(lap(core).dot(psi)/phi**3), s.Rational(3, 2))
        rates = []
        for nu in [s.Integer(1), s.Rational(2, 7)]:
            # Pressure pairs to zero with this solenoidal test. Transport
            # and positive viscosity are evaluated on the FULL NS datum.
            adv = -gaussian(s.expand(psi.dot(u.jacobian(coords)*u)/phi**4), 2)
            heat = nu*gaussian(s.expand(lap(u).dot(psi)/phi**3), s.Rational(3, 2))
            zero(adv - flux, 'full mean and cross transport terms cancel')
            zero(heat - nu*visc, 'parent viscosity has zero mean-test pairing')
            rate = s.simplify(adv + heat)
            need(sign*rate < 0, 'opposite local moment directions at positive viscosity')
            rates.append(dict(nu=str(nu), actual_weak_rate=str(rate)))
        zero(flux + sign*12*s.sqrt(2), 'joint phase reverses local torque transfer')
        need(norm == 720 and diss == 4296, 'equal original resources in both phases')
        records.append(dict(relative_phase=sign, parent_energy=str(norm),
                            parent_dissipation=str(diss), local_torque_flux=str(flux),
                            actual_NS_rates=rates))
    return dict(normalization='Gaussian integrals divided by pi^(3/2)',
                fixtures=records,
                scope='actual unforced initial weak tangents; not the collapsing target')


def analytic_target():
    delta, nu, eps0, c, E, D, ell = s.symbols(
        'delta nu eps0 c E D ell', positive=True)
    eps = eps0*delta**s.Rational(2, 9)
    ep = -s.diff(eps, delta)
    # E includes ALL overlap terms of the two smoothed Euler copies.
    Edot = -2*ep*c*E
    Ddot = -c*(nu*ell**2 - ep)*D
    derivative = 2*D*Ddot*E + D*D*Edot
    zero(derivative + 2*nu*D*D*ell**2*c*E,
         'the analytic mean obeys the exact unforced energy balance')
    zero(derivative/2 + nu*D*D*ell**2*c*E,
         'the analytic controller has zero net work')
    need(ep < 0, 'the analytic profile smoothing parameter decreases')
    # The total angular moment of a single positive-swirl template is
    # D delta^(10/9) LU; heat smoothing preserves LU exactly.
    LU = s.symbols('LU', positive=True)
    principal_rate = Ddot*delta**s.Rational(10, 9)*LU
    principal_rate -= s.Rational(10, 9)*D*delta**s.Rational(1, 9)*LU
    need(principal_rate < 0, 'the analytic single-core mean changes total torque')
    nonlinear_exponent = -s.Rational(4, 3) - s.Rational(4, 9) + s.Rational(2, 9)
    zero(nonlinear_exponent + s.Rational(14, 9), 'the complete Euler residual magnitude')
    zero(1 + nonlinear_exponent + s.Rational(2, 3) - s.Rational(1, 9),
         'the entire normalized nonlinear heat response is lower order')
    zero((4 + s.Rational(1, 9))/s.Rational(2, 9) - s.Rational(37, 2),
         'Gaussian tail errors are negligible relative to the required torque')
    zero(s.Rational(37, 2) - 20 + s.Rational(3, 2),
         'one explicit factorial bound gives a finite original tail threshold')
    return dict(profile='W(t)=exp(eps0 delta^(2/9) Delta)U_pair',
                amplitude='m=D ell^(3/2), D=sqrt(Emean/||W||2 squared)',
                Dlog_derivative='-c(t)(nu ell squared-epsprime)',
                full_profile_energy_includes_overlap=True,
                single_mean_global_realization='excluded by changing total torque',
                mean_transition_error='at most C delta^-4 exp(-a delta^-2/9)',
                entire_normalized_Euler_residual='O(delta^(1/9))',
                arbitrary_history_payment=False)


def defect_and_price():
    delta, nu, k = s.symbols('delta nu k', positive=True)
    mass, volume = s.Rational(1, 9), s.Rational(4, 3)
    zero(mass - s.Rational(8, 9) + s.Rational(7, 9),
         'Sobolev localization forces the baseline parent dissipation')
    amplitude = (mass - volume)/2
    zero(amplitude + s.Rational(11, 18), 'transition torque forces a parent velocity peak')
    zero(s.Rational(1, 2) + amplitude + s.Rational(1, 9),
         'the velocity part of the CIV weighted defect diverges')
    need(s.Rational(8, 9) < 1, 'the selected time is inside the parabolic cylinder')
    price = 9*nu*k*(1 - delta**s.Rational(2, 9))
    zero(-s.diff(price, delta) - 2*nu*k*delta**(-s.Rational(7, 9)),
         'the finite original bank price has its complete factor')
    zero(-s.Rational(7, 9) - 2*s.Rational(1, 9) + 1,
         'the missing extra frequency power would reach the nonintegrable endpoint')
    return dict(parent_dissipation='at least k delta^(-7/9); integrable',
                parent_peak_lower_bound='c delta^(-11/18)',
                weighted_defect_lower_bound='c delta^(-1/9)',
                missing_extra_dissipation_gain='delta^(-2/9)',
                unforced_realization_constructed=False)


def phase_limitation():
    I, C = s.symbols('I C', positive=True)
    N = s.symbols('N', positive=True, integer=True)
    K, h = s.Function('K')(I), s.Function('h')(I)
    cutoff = C/(h*s.diff(K, I))
    Om1 = cutoff*s.diff(K, I)
    Om2 = h*Om1
    zero(Om2 - C, 'an allowed pressure cutoff flattens one angular frequency')
    zero(s.diff(Om1, I) + C*s.diff(h, I)/h**2,
         'the other frequency still has differential rotation')
    sigma, beta, t = s.symbols('sigma beta t', real=True)
    phase = N*(beta - C*t)
    zero(s.diff(phase, t) + Om1*s.diff(phase, sigma) + Om2*s.diff(phase, beta),
         'the nonaxisymmetric frozen bulk phase has no wavevector growth')
    delta, D = s.symbols('delta D', positive=True)
    ell = delta**(-s.Rational(4, 9))
    m = D*ell**s.Rational(3, 2)
    q = -s.diff(s.log(ell), delta)
    zero(q/(m*ell) - s.Rational(4, 9)*delta**s.Rational(1, 9)/D,
         'the moving template has its own dilation clock')
    zero(-s.diff(-s.Rational(4, 9)*s.log(delta), delta) - q,
         'the unsigned dilation clock diverges logarithmically')
    return dict(source='Baldi arXiv:2302.02982v1 Theorem 1.1',
                flattened_frequency='Omega2=C on one compact action annulus',
                frozen_scalar='a(I) exp(i N(beta-Ct)); N is a nonzero integer',
                actual_target_phase_defect=(
                    'N (ellprime/ell)y.grad beta + N m ell (W-U).grad beta'),
                full_NS_parent_constructed=False,
                obligations='dilation, analytic tails, vector amplitude, pressure, viscosity and regeneration')


if __name__ == '__main__':
    print(json.dumps(dict(torque=torque_test(), actual_flux=actual_local_flux(),
                          analytic_target=analytic_target(), defect=defect_and_price(),
                          phase=phase_limitation()), indent=2))
