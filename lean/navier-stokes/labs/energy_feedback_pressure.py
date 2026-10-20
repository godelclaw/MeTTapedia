#!/usr/bin/env python3
"""Exact fixtures for an energy-feedback pressure bank and its scale limit.

The actual-history norm estimate, unbounded-cap limit and scalar optimality
argument are analytic in README.md. The critical-scale curve below is a
scalar relaxation, not an unforced NS solution. No new Lean certificate.
"""

import json

import sympy as s

from green_history_payment import datum
from solenoidal_geometric_cost import Q, f, pm, velocity_time_jets
from vorticity_direction_payment import zero


def feedback_bank():
    e, e0, A, C, nu, D = s.symbols('e e0 A C nu D', positive=True)
    z = s.log(e0/e)
    cap = 4*A*e0/(e*(2+z)**2)
    primitive = 4*A*e0/(2+z)
    zero(s.diff(primitive, e)-cap, 'the exact feedback primitive')
    zero(s.diff(cap, e)+cap*z/(e*(2+z)),
         'the cap increases as remaining energy decreases')
    zero(primitive.subs(e, e0)-2*A*e0,
         'an unbounded cap has twice the constant-cap allowance')
    zero(s.limit(primitive, e, 0, dir='+'), 'the bank vanishes at zero energy')
    zero(s.limit(e*cap, e, 0, dir='+'),
         'finite feedback still falls below a critical inverse-energy cap')
    bank = C*primitive/nu**3
    zero(s.diff(bank, e)*(-2*nu*D)+2*C*cap*D/nu**2,
         'the full physical kinetic loss pays the complete carrier bound')
    x = s.symbols('x', nonnegative=True)
    zero(4*(1+x+x*x/2)-(2+x)**2-x*x,
         'a positive exponential remainder makes the cap at least A')
    beta, b0, u, pressure, mu = s.symbols(
        'beta b0 u pressure mu', real=True)
    b = beta*u+(1-beta)*b0
    c = (1-beta)*(u-b0)
    zero(b+c-u, 'the feedback retains the same complete velocity')
    zero(-b*pressure-c*pressure-mu-(-u*pressure-mu),
         'the exact density equation retains full physical dissipation')
    beta_old = s.symbols('beta_old', real=True)
    b_old = beta_old*u+(1-beta_old)*b0
    d = (beta-beta_old)*(u-b0)
    zero(b-b_old-d, 'the carrier difference has no missing parent')
    zero(-(u-b_old)*pressure-mu
         -(-(u-b)*pressure-mu)-(-d*pressure),
         'old and feedback diagnostics differ by the paid corrector')
    zero((3*C*primitive/(2*nu**3)).subs(e, e0)-3*C*A*e0/nu**3,
         'the complete change of policy has an original-data allowance')
    lam = s.symbols('lambda', positive=True)
    scaling = {e: e/lam, e0: e0/lam, A: lam*A}
    zero(cap.subs(scaling, simultaneous=True)-lam*cap,
         'the whole-space feedback retains exact NS speed scaling')
    zero(bank.subs(scaling, simultaneous=True)-bank,
         'the whole-space original pressure bank remains critical')
    return {
        'cap': 'B(e)=A*(E0/e)*[2/(2+log(E0/e))]^2 >= A',
        'primitive': 'F(e)=4*A*E0/(2+log(E0/e)), F(0)=0',
        'carrier': 'b=chi(M/B(E))*u+(1-chi(M/B(E)))*b_lag, ||b||_infinity<=2B(E)',
        'original_bank': 'J(E0)=2*C_D*A*E0/nu^3',
        'actual_payment': 'integral_0^S||Y_b||_infinity <= J(E0)-J(E(S))',
        'policy_change_allowance': 'integral||Y_(b-b_old)||_infinity<=3*C_D*A*E0/nu^3',
        'unpaid': 'integral||(Xi_feedback)_+||_infinity',
        'scope': 'actual-history estimates and cutoff limits analytic; algebra exact',
    }


def zero_energy_approximation():
    e, eps, e0, A = s.symbols('e eps e0 A', positive=True)
    F = lambda v: 4*A*e0/(2+s.log(e0/v))
    B = lambda v: 4*A*e0/(v*(2+s.log(e0/v))**2)
    threshold = eps*e0
    high_primitive = threshold*B(threshold)+F(e)-F(threshold)
    low_primitive = e*B(threshold)
    zero(high_primitive.subs(e, threshold)-low_primitive.subs(e, threshold),
         'the bounded-cap primitive is continuous at its join')
    zero(s.diff(high_primitive, e)-B(e), 'the upper truncated-bank derivative')
    zero(s.diff(low_primitive, e)-B(threshold), 'the lower truncated-bank derivative')
    zero(s.limit(high_primitive, eps, 0, dir='+')-F(e),
         'the cutoff bank converges without a future positive-energy bound')
    zero(s.limit(threshold*B(threshold), eps, 0, dir='+'),
         'the cutoff corner leaves no terminal bank defect')
    return {
        'bounded_cap': 'B_eps(e)=B(max(e,eps*E0))',
        'primitive': 'integral_0^e B_eps(v)dv increases to F(e)',
        'zero_energy': 'set the physical policy b=0 when E=0; the actual velocity and pressure source vanish',
        'scope': 'primitive identities exact; corrector convergence and norm limits analytic',
    }


def actual_energy_and_pressure():
    reports = []
    for phase in (-1, 1):
        u = datum(phase)
        nu = s.Rational(1, 7)
        jets, pressures = velocity_time_jets(u, Q(1, 7), 1)
        D = pm.mean(f.dot(f.curl(u), f.curl(u)))
        E = pm.mean(f.dot(u, u))
        rate = 2*pm.mean(f.dot(u, jets[1]))
        if s.Rational(rate)+2*nu*s.Rational(D) != 0:
            raise ArithmeticError(('complete actual kinetic rate', phase))
        pressure_work = f.dot(u, f.grad(pressures[0]))
        if not pressure_work or pm.mean(pressure_work) != 0:
            raise ArithmeticError(('local pressure work must persist with zero total', phase))
        B = f.jac(u)
        q = f.add(*(f.mul(B[i][j], B[j][i])
                    for i in range(3) for j in range(3)))
        f.equal(q, f.scale(-1, f.lap(pressures[0])),
                ('canonical pressure is generated by the same full field', phase))
        reports.append({'phase': phase, 'energy': str(E), 'D': str(D),
                        'energy_rate': str(rate),
                        'local_pressure_modes': len(pressure_work)})
    return {'full_unforced_initial_jets': reports,
            'scope': 'full physical initial identities; not a constructed critical cascade'}


def critical_history_test():
    age, T, E0, A, nu, C = s.symbols('age T E0 A nu C', positive=True)
    # age=T-t>0; physical differentiation is -d/dage.
    e = E0*s.sqrt(age/T)
    D = E0/(4*nu*s.sqrt(T*age))
    M = A*s.sqrt(T/age)
    z = s.log(E0/e)
    cap = A*(E0/e)*(2/(2+z))**2
    zero(-s.diff(e, age)+2*nu*D, 'the scalar test has the exact kinetic balance')
    zero(M*e-A*E0, 'the adversarial scale curve has a constant critical product')
    zero(M/cap-(2+z)**2/4, 'the actual tested feedback misses the late scales')
    zero(M*M-A*A*T/age, 'the critical speed-square history is nonintegrable')
    zero(M*D-A*E0/(4*nu*age),
         'the uncontrolled absolute pressure envelope remains nonintegrable')
    zero(-s.diff(s.log(T/age), age)-1/age, 'the logarithmic divergence rate')
    k = s.symbols('k', nonnegative=True)
    L = s.symbols('L', positive=True)
    remaining = 4*C*A*E0/(nu**3*(2+k*L))
    loss = 4*C*A*E0*L/(nu**3*(2+k*L)*(2+(k+1)*L))
    zero(remaining-remaining.subs(k, k+1)-loss,
         'the proposed bank telescopes on every critical shell')
    lower_log2 = s.Rational(2, 3)+s.Rational(2, 81)
    upper_log2 = lower_log2+s.Rational(1, 540)
    if not s.Rational(69, 100) < lower_log2 < upper_log2 < s.Rational(7, 10):
        raise ArithmeticError('exact atanh-series enclosures for log 2')
    if not (2+2*s.Rational(69, 100))**2/4 > 2:
        raise ArithmeticError('the high-speed branch is fully active by shell two')
    zero(s.limit(remaining, k, s.oo), 'summable carrier bills do not cover the critical event count')
    return {
        'scalar_curve': 'E=E0*sqrt((T-t)/T), D=-Eprime/(2nu), M=A*sqrt(T/(T-t))',
        'feedback_ratio': 'M/B(E)=[2+log(E0/E)]^2/4 -> infinity',
        'critical_shells': 'E_k=E0*2^-k, M_k=A*2^k, duration proportional to 4^-k',
        'remaining_bank': '4*C_D*A*E0/[nu^3*(2+k*log 2)]',
        'shell_bill': '4*C_D*A*E0*log 2/[nu^3*(2+k*log 2)*(2+(k+1)*log 2)]',
        'decision': 'finite carrier bank; the critical high-speed complement survives',
        'scope': 'a scalar relaxation and NS scaling test, not an actual unforced history or a counterexample to the signed price',
    }


def scalar_optimality():
    e, e0, A, C, nu, D = s.symbols('e e0 A C nu D', positive=True)
    # For all D>=0, a local energy-only bank J must have
    # J_E >= C*B(E)/nu^3 for the carrier cap 2B(E).
    critical_primitive = A*e0*s.log(e0/e)
    zero(s.diff(critical_primitive, e)+A*e0/e,
         'an inverse-energy cap has a divergent required payment')
    zero(s.diff(critical_primitive, e)*(-2*nu*D)
         -2*nu*A*e0*D/e, 'critical scalar expenditure per unit physical time')
    alpha = s.symbols('alpha', real=True)
    power_primitive = A*e0**alpha*e**(1-alpha)/(1-alpha)
    zero(s.diff(power_primitive, e)-A*(e0/e)**alpha,
         'the subcritical power feedback has its exact finite primitive for alpha<1')
    return {
        'minimal_bank_in_relaxation': '(C_D/nu^3)*integral_0^E B(e)de for upper-envelope reward 2*C_D*B(E)*D/nu^2',
        'finite_iff': 'B is integrable at zero; nonnegative local energy banks cannot improve this scalar upper-envelope optimum',
        'critical_obstruction': 'covering M*E>=constant at every small energy requires B(E)>=constant/E and infinite allowance',
        'monotone_cap_limit': 'E*B(E)<=integral_0^E B(e)de -> 0 for every finite monotone bank',
        'background': 'if E(t)->E_star>0 and B is locally bounded there, the paid cap stays bounded',
        'scope': 'optimality only in the energy-control relaxation; no NS realizability or arbitrary-reserve impossibility claim',
    }


def main():
    print(json.dumps({
        'feedback_bank': feedback_bank(),
        'zero_energy_approximation': zero_energy_approximation(),
        'actual_equations': actual_energy_and_pressure(),
        'critical_history_test': critical_history_test(),
        'scalar_optimality': scalar_optimality(),
        'status': 'analytic partial pressure payment; critical unforced signed-history estimate OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
