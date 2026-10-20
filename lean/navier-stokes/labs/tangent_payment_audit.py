#!/usr/bin/env python3
"""Explicit tangent-work prices and the failed absolute-estimate bootstrap.

Finite physical coefficients and scalar proof identities are exact. The
Sobolev/interpolation, PDE, comparison and arbitrary-prefix arguments are
analytic in README.md, not proved by executing this checker or in Lean.
"""
import json
from fractions import Fraction as Q

import sympy as s

from current_spectrum_renewal import (
    enclosure, moment, nonlinear, require, tangent, zero,
)
from solenoidal_geometric_cost import add, f, harmonic, scale
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import sobolev_pair
import helical_source_balance as h


def convert(poly):
    return {k: s.Rational(f.QQ_I.convert(value).x)
            +s.I*s.Rational(f.QQ_I.convert(value).y) for k, value in poly.items()}


def physical_tangent_work(u, nu, label):
    jets, pressures = velocity_time_jets(u, nu, 2)
    a = jets[1]
    U, A = [list(map(convert, v)) for v in (u, a)]
    potential = [{k: c/s.sqrt(sum(j*j for j in k)) for k, c in row.items()} for row in A]
    grad = [[h.diff(row, j) for j in range(3)] for row in potential]
    strain = [[h.scale(s.Rational(1, 2), h.add(grad[i][j], grad[j][i]))
               for j in range(3)] for i in range(3)]
    observed = 4*h.pair(U, [h.add(*(h.mul(strain[i][j], A[j]) for j in range(3)))
                           for i in range(3)])
    Ta = 2*sobolev_pair(a, tangent(u, a), -1)
    zero(observed-Ta, 'the complete signed work uses the smoothed actual tangent strain')
    zero(h.pair(potential, h.grad(convert(pressures[1]))),
         'the actual pressure derivative cancels only from this solenoidal pairing')
    Ubound = sum(abs(f.QQ_I.convert(c).x)+abs(f.QQ_I.convert(c).y)
                 for row in u for c in row.values())
    zeta, Da = moment(a, -1), moment(a, 1)
    gap = s.simplify(16*Ubound**2*zeta*Da-Ta**2)
    require(enclosure(gap)[0] >= 0, 'the full physical source obeys the amplitude work bound')
    return {'label': label, 'nu': str(nu), 'full_pressure_modes': [len(p) for p in pressures],
            'actual_Ta': str(Ta), 'original_Fourier_velocity_bound': str(Ubound),
            'amplitude_inequality_gap_lower': str(enclosure(gap)[0]),
            'trust': 'complete finite fields and pressure exact; function-space estimates analytic'}


def uniform_prices():
    M, zeta, alpha = s.symbols('M zeta alpha', positive=True)
    stock = M+8*M*zeta/(zeta+alpha*M)
    qM, qa = s.diff(stock, M), s.diff(stock, zeta)
    weight_difference = M*(alpha*M-3*zeta)**2/(zeta+alpha*M)**2
    zero(qM*M-qa*zeta-weight_difference,
         'the two physical derivative weights cannot be replaced by independent bounds')
    zero(qM*M+qa*zeta-stock, 'the same weights reconstruct the actual stock')
    zero(s.Rational(5, 2)*stock-qM*M-4*qa*zeta
         -s.Rational(3, 2)*weight_difference,
         'the common velocity price is five halves, not separate worst-case weights')
    zero(18*stock-9*qM*M-27*qa*zeta-9*weight_difference,
         'the common enstrophy price retains the exact weight correlation')
    x, a = s.symbols('x a', nonnegative=True)
    nu = s.symbols('nu', positive=True)
    zero(nu*x*x-2*a*x+a*a/nu-(nu*x-a)**2/nu,
         'critical-flux diffusion payment')
    zero(nu*x*x-4*a*x+4*a*a/nu-(nu*x-2*a)**2/nu,
         'velocity-amplitude payment for the actual tangent')
    zero(nu*x**4-a*x**3+27*a**4/(256*nu**3)
         -(4*nu*x-3*a)**2*(16*nu**2*x*x+8*nu*a*x+3*a*a)/(256*nu**3),
         'the exact tangent Sobolev Young constant is twenty-seven over two-fifty-six')
    t = s.symbols('t', nonnegative=True)
    zero(27*t**4+2*t-1-(3*t-1)*(9*t**3+3*t*t+t+1),
         'the complete physical stock has a paid critical smallness basin')
    require(4**4*s.Rational(27, 256) == 27,
            'Sobolev factors produce27S^6, with no missing multiplicity')
    return {
        'fixed_domain_constant': 'S>=1, ||v||6<=S||Lambda v||2; interpolation gives ||v||3<=sqrt(S)||Lambda^1/2v||2 on R3 or the mean-zero torus',
        'actual_signed_work': 'T_a=4 integral u^T symgrad(Lambda^-1 a) a, a=u_t',
        'tangent_Sobolev_price': '|T_a|<=4S^(3/2) Z^(1/2) zeta^(1/4) D_a^(3/4); T_a<=nuD_a+27S^6nu^-3 Z^2zeta',
        'tangent_amplitude_price': '|T_a|<=4U sqrt(zeta D_a), U=||u||infinity; T_a<=nuD_a+4U^2zeta/nu',
        'critical_source_prices': 'Pcrit<=2S^(3/2)Zsqrt(L), Pcrit<=2UZ, Z^2<=ML',
        'shared_derivative_weights': 'qM*M-qa*zeta=M(alpha M-3zeta)^2/(zeta+alpha M)^2>=0; qM*M+qa*zeta=Q',
        'uniform_F_velocity': 'F<=[5U^2/(2nu)-kappa Z]Q',
        'small_current_basin': 'M<=nu^2/(9S^3) implies F<=-kappa ZQ<=0; the basin is invariant under the actual critical energy balance',
        'large_current_F': 'M>=nu^2/(9S^3) implies F<=[18S^6 Z^2/nu^3-kappa Z]Q',
        'positive_cost_necessary_conditions': 'F>0 requires M>nu^2/(9S^3), Z>kappa nu^3/(18S^6), U^2>(2nu kappa/5)Z; necessary global norm conditions, not a closed model or local singularity detector',
        'status': 'universal actual-prefix norm estimates analytic; no finite original-data payment in the remaining regime',
    }


def pressure_free_calibration():
    t, H, gamma, R0, d = s.symbols('t H gamma R0 d', positive=True)
    R = s.Function('R')(t)
    zero(s.diff(s.exp(-gamma*t)*R, t)+s.exp(-gamma*t)*d
         -s.exp(-gamma*t)*(s.diff(R, t)+d-gamma*R),
         'the original speed allowance carries the same stock and spent dissipation')
    B0 = (s.exp(gamma*H)-1)*R0
    zero(R0+B0-s.exp(gamma*H)*R0,
         'the complete history allowance is finite original data, not a future maximum')
    return {
        'history_hypothesis': 'grad p=0 on the ENTIRE supplied smooth unforced prefix, not only at the original time',
        'actual_velocity_maximum': '(partial_t+u.grad-nuDelta)|u|^2=-2nu|grad u|^2<=0, hence U(t)<=U0',
        'original_rate': 'gamma=5U0^2/(2nu), fixed before the prefix',
        'complete_candidate_price': 'integral_0^t weight F<=[exp(gamma H)-1]R0 for every same-datum prefix t<=H in this class',
        'critical_control': 'M(t)+nu integral_0^t L<=exp(gamma H)R0',
        'cyclic_warning': 'the full cyclic field has initial p=0 but nonzero p_t immediately, so initial pressure cancellation does not put it in this class',
        'scope': 'analytic complete-history calibration for a class already known to be regular, including the old actual unforced triangular mixing family; not arbitrary-data progress or November3 closure',
    }


def cap_bootstrap_audit():
    S, Gamma, Z0, Z, nu, Qstock = s.symbols('S Gamma Z0 Z nu Q', positive=True)
    kappa = 32*S**6*Gamma*Z0/nu**3
    upper = (18*S**6*Z**2/nu**3-kappa*Z)*Qstock
    zero(upper.subs(Z, Gamma*Z0)+14*S**6*Gamma**2*Z0**2*Qstock/nu**3,
         'a prescribed enstrophy factor is paid with explicit strict margin')
    x = s.symbols('x', positive=True)
    zero(s.diff(x-1-s.log(x), x)-(x-1)/x,
         'logarithm is below its affine tangent for x>=1')
    zero(s.Rational(27, 16)*(1+18*Gamma)-(Gamma-1)
         -(s.Rational(43, 16)+s.Rational(235, 8)*Gamma),
         'the estimated ceiling exceeds the cap even with the exact initial stock')
    return {
        'comparison_parameter': 'Gamma>=1 is fixed BEFORE the unknown future; comparison kappa=32S^6Gamma Z0/nu^3 leaves the selected Q and original alpha unchanged',
        'paid_prefix': 'if Z<=Gamma Z0 throughout a prefix, then F<=0 and M(t)+nu integral L<=R0; small-M times need no cap',
        'estimated_H1_ceiling': 'Z_est=Z0 exp[27S^6 R0^2/(16nu^4)], R0=Q0 exp[c E0Z0/(2nu^4)], c=kappa nu^3/Z0',
        'necessary_bootstrap_test': 'log Gamma>27S^6(Q0/nu^2)^2 exp[c E0Z0/nu^4]/16',
        'failure_domain': 'M0>=nu^2, S>=1, Gamma>=1, c>=18S^6Gamma; E0Z0>=M0^2 and Q0>=M0',
        'exact_failure': 'the right side is at least(27/16)exp(18Gamma)>Gamma-1>=logGamma; this absolute-estimate ceiling cannot close the enstrophy bootstrap for ANY such Gamma or larger energy discount',
        'scope': 'failure of this proof implication, not evidence that actual Z reaches Z_est, no refutation of the signed candidate or regularity',
        'decision': 'stop constant tuning and formalization of this absolute closure; the signed action/tangent price in the joint concentration regime remains open',
    }


def reached_high_enstrophy():
    Gamma, r = s.symbols('Gamma r', positive=True)
    z = 2**10*(Gamma+1)+1+1/r
    zero(4*(Gamma+1)**2-Gamma-(4*Gamma**2+7*Gamma+4),
         'the reached original mixing history exceeds every fixed enstrophy factor')
    zero(r*(1+1/r)**2-4-(r-1)**2/r,
         'the inherited actual interval lies inside the prescribed horizon')
    return {
        'accepted_source': 'evolving_critical_history.py and the actual PDE estimates in Evolving critical reserves must prepay actual mixing; reused, not rederived as a new flow',
        'actual_family': 'u=(a exp(-nu t)sin y,0,a theta), theta_t+a exp(-nu t)sin y theta_x=nuDelta theta, theta0=cos x, p=0',
        'original': 'E0=M0=Z0=a^2, a=nu z^3, z=2^10(Gamma+1)+1+1/(nu H)',
        'chosen_z_with_r_nuH': str(z),
        'reached_interval': '[1/(16nu z^2),1/(8nu z^2)] lies inside(0,H)',
        'actual_enstrophy_amplification': 'Z(t)/Z0>=z^2/2^18>Gamma throughout the interval; Gamma>=1 arbitrary fixed',
        'what_fails': 'there is no universal fixed amplification cap Z<=Gamma Z0 for all original data, even on the fixed torus and this globally regular class',
        'what_does_not_fail': 'full-data allowances, the signed tangent reserve or regularity; the same history is paid by the pressure-free calibration',
        'trust': 'scalar inheritance exact; the full actual-history comparison is the accepted analytic result, not a new finite-mode or Lean proof',
    }


def main():
    U = seed(Q(1))
    full3D = [harmonic((0, 0, 1), 'cos'),
              f.add(harmonic((3, 0, 0)), harmonic((0, 0, 1))),
              f.add(harmonic((0, 4, 0), 'cos'),
                    f.scale(-1, harmonic((3, 4, 0), 'cos')))]
    physical = [physical_tangent_work(U, Q(2, 3), 'cyclic original'),
                physical_tangent_work(add(U, scale(Q(1, 2), nonlinear(U))), Q(3, 2),
                                      'changed cyclic parents'),
                physical_tangent_work(scale(512, full3D), Q(1), 'large full3D interacting parents')]
    print(json.dumps({'actual_signed_work': physical, 'universal_prices': uniform_prices(),
                      'pressure_free_payment': pressure_free_calibration(),
                      'absolute_bootstrap_decision': cap_bootstrap_audit(),
                      'reached_high_enstrophy': reached_high_enstrophy(),
                      'status': 'exact checks passed; current tangent prices and pressure-free calibration analytic; absolute enstrophy bootstrap fails, arbitrary-data signed history price OPEN'},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
