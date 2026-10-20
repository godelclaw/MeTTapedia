#!/usr/bin/env python3
"""Exact checks for an evolving critical reserve and actual mixing costs.

The complete NS histories, phase mixing, Fourier tail estimates, reserve
inequalities and continuation bridges are analytic in README.md. No modes
are truncated in the physical construction. These checks are not Lean PDE
certificates or an arbitrary-data payment theorem.
"""

import json

import sympy as s

from solenoidal_geometric_cost import (
    Q, add, eqv, f, harmonic, pm, projection, scale, velocity_time_jets,
)
from vorticity_direction_payment import zero


def transported_reference():
    y, B = s.symbols('y B', real=True)
    q = s.exp(-s.I*B*s.sin(y))
    qy = s.simplify(s.diff(q, y)/q)
    qyy = s.simplify(s.diff(q, y, 2)/q)
    zero(qy+s.I*B*s.cos(y), 'the complete transported phase gradient')
    zero(qyy-(s.I*B*s.sin(y)-B*B*s.cos(y)**2),
         'the complete transported phase Hessian')
    average = lambda a: s.integrate(s.expand_trig(a), (y, -s.pi, s.pi))/(2*s.pi)
    first = s.simplify(average(s.expand_complex(qy*s.conjugate(qy))))
    second = s.simplify(average(s.expand_complex(qyy*s.conjugate(qyy))))
    zero(first-B*B/2, 'the entire second Fourier moment')
    zero(second-(B*B/2+3*B**4/8), 'the entire fourth Fourier moment')
    tau, alpha = s.symbols('tau alpha', positive=True)
    phase = alpha*(1-s.exp(-tau))
    actual_reference = q.subs(B, phase)
    zero(s.diff(actual_reference, tau)
         +s.I*alpha*s.exp(-tau)*s.sin(y)*actual_reference,
         'the reference uses the actual decaying parent')
    z = s.symbols('z', positive=True)
    tau0 = 1/(8*z*z)
    error = tau0+z**3*tau0**2/2+z**6*tau0**3/3
    zero(error-(z**-2/8+z**-1/128+s.Rational(1, 1536)),
         'uniform actual diffusive error over the entire chosen window')
    bound = s.Rational(205, 1536)
    zero(error.subs(z, 1)-bound, 'the original upper bound for z>=1')
    if not bound**2 < s.Rational(1, 32):
        raise ArithmeticError('the actual error must be below half the tail norm')
    return {
        'actual_scalar': 'q_tau=q_yy-q-i*alpha*exp(-tau)*sin(y)*q, q(0)=1',
        'transported_reference': 'q_T=exp[-i*B(tau)*sin(y)], B=alpha*(1-exp(-tau))',
        'exact_moments': 'sum|qT_n|^2=1, sum n^2|qT_n|^2=B^2/2, sum n^4|qT_n|^2=B^2/2+3B^4/8',
        'actual_diffusion_error': '||q-qT||_2<=tau+alpha*tau^2/2+alpha^2*tau^3/3',
        'window': 'tau0=alpha^(-2/3)/8; alpha>=2^18',
        'uniform_error': '<=205/1536<1/(4sqrt(2))',
        'scope': 'derivatives and moments exact; contractivity and interval comparison analytic',
    }


def actual_tail_costs():
    B, z = s.symbols('B z', positive=True)
    fourth = B*B/2+3*B**4/8
    zero(B**4/2-fourth-B*B*(B*B-4)/8,
         'the fourth-moment bound when B>=2')
    zero((B*B/4)**2/(B**4/2)-s.Rational(1, 8),
         'Cauchy gives the full transported high-mode mass')
    zero((s.sqrt(s.Rational(1, 8))/2)**2-s.Rational(1, 32),
         'the actual high-mode mass after the full L2 error')
    mass = s.Rational(1, 32)
    L = s.Rational(1, 2)*(B/2)**3*mass
    M = s.Rational(1, 2)*(B/2)*mass
    Z = s.Rational(1, 2)*(B/2)**2*mass
    zero(L-B**3/512, 'the real scalar critical dissipation normalization')
    zero(M-B/128, 'the actual critical mass')
    zero(Z-B*B/256, 'the actual gradient mass')
    tau0 = 1/(8*z*z)
    lower_phase = z/32
    zero(lower_phase.subs(z, 64)-2, 'the threshold alpha>=2^18')
    zero(tau0*L.subs(B, lower_phase)-z/2**27,
         'the integrated actual critical dissipation on a whole subinterval')
    zero(M.subs(B, lower_phase)-z/2**12, 'the actual transient critical growth')
    zero(Z.subs(B, lower_phase)-z*z/2**18, 'the actual transient enstrophy growth')
    amplitude, nu = s.symbols('amplitude nu', positive=True)
    omega_lower = amplitude*z/2**9
    BKM_lower = tau0*omega_lower/(2*nu)
    zero(BKM_lower-amplitude/(2**13*nu*z), 'actual vorticity-integral interval price')
    zero(BKM_lower.subs(amplitude, nu*z**3)-z*z/2**13,
         'equal-amplitude physical BKM cost')
    kappa = s.symbols('kappa', positive=True)
    normalized_stock_upper = 1-kappa*z/2**27
    zero(normalized_stock_upper.subs(z, 2**28/kappa)+1,
         'a perfectly decreasing history ledger can have negative stock')
    return {
        'physical_family': 'u=(a*exp(-nu*t)*sin(y),0,b*Re[exp(ix)q(nu*t,y)]), alpha=a/nu>0',
        'actual_tail': 'sum_(|n|>=B/2)|q_n|^2>=1/32 on [tau0/2,tau0]',
        'equal_amplitudes': 'b=a; initial critical mass M0=a^2',
        'critical_dissipation_bill': '2nu*integral_0^(tau0/nu)||Lambda^(3/2)u||_2^2 >= 2^-27*alpha^(1/3)*M0',
        'critical_mass_on_interval': 'M(t)/M0>=2^-12*alpha^(1/3)',
        'enstrophy_on_interval': '||curl u||_2^2/M0>=2^-18*alpha^(2/3)',
        'vorticity_integral': 'integral_0^(tau0/nu)||curl u||_infinity >=2^-13*alpha^(2/3)',
        'history_obstruction': 'for any fixed kappa>0, M0-2kappa*nu*integral L becomes negative for sufficiently large finite alpha',
        'scope': 'actual globally regular unforced family; not infinite renewal, a singularity or a refutation of full-data allowances',
    }


def nonnegative_family_reserve():
    t, a, nu = s.symbols('t a nu', positive=True)
    M, L, slack = s.symbols('M L slack', nonnegative=True)
    parent = a*s.exp(-nu*t)
    g = s.exp(parent/nu)
    Mprime = -2*nu*L+parent*M-slack
    rate = s.diff(parent*parent/2, t)+s.diff(g, t)*M+g*Mprime
    zero(rate+2*nu*(parent*parent/2+g*L)+g*slack,
         'the original parent prepays all physical receiver mixing')
    zero(g.subs(t, 0)-s.exp(a/nu), 'the explicit joint initial allowance')
    return {
        'infinite_mode_transport_bound': 'M_theta_prime+2nu*L_theta <= |a|*exp(-nu*t)*M_theta',
        'reserve': 'R=M_parent+exp[(|a|/nu)*exp(-nu*t)]*M_theta >= M_full',
        'actual_payment': 'Rprime+2nu*(L_parent+exp[(|a|/nu)*exp(-nu*t)]*L_theta)<=0',
        'original_allowance': 'a^2/2+exp(|a|/nu)*M_theta(0)',
        'scope': 'full globally regular triangular family at arbitrary finite amplitude; general replenishing parents not covered by this decay law',
    }


def spectral_pair(v, w, power):
    value = s.Integer(0)
    for p, q in zip(v, w):
        for k, a in p.items():
            b = q.get(k, f.ZERO)
            value += s.Rational(a.x*b.x+a.y*b.y)*s.Integer(
                sum(j*j for j in k))**s.Rational(power, 2)
    return s.simplify(value)


def actual_parent_refeeding():
    phi = [harmonic((0, 1, 0)), {}, {}]
    rows = []
    g = s.symbols('g', positive=True)
    for sign in (-1, 1):
        u = [f.add(phi[0], f.scale(-sign, harmonic((1, 1, 0))),
                   harmonic((0, 0, 1), 'cos')),
             f.add(harmonic((1, 0, 0)), f.scale(sign, harmonic((1, 1, 0)))), {}]
        f.equal(pm.divergence(u), {}, 'the refeeding datum is fully solenoidal')
        jets, pressures = velocity_time_jets(u, Q(1, 7), 1)
        aprime = s.Rational(2*pm.mean(f.dot(phi, jets[1])))
        F = s.simplify(aprime+s.Rational(1, 7))
        direct_F = s.Rational(2*pm.mean(f.mul(f.mul(u[0], u[1]),
                                              harmonic((0, 1, 0), 'cos'))))
        zero(F-direct_F, 'all surrounding-fluid work in the actual parent equation')
        zero(F+s.Rational(sign, 2), 'the hidden shared phase controls refeeding')
        pressure_pair = pm.mean(f.dot(phi, f.grad(pressures[0])))
        if pressure_pair != 0 or not pressures[0]:
            raise ArithmeticError('pressure cancels only from the fixed parent observation')
        w = add(u, scale(-1, phi))
        wprime = add(jets[1], scale(-Q(int(aprime.p), int(aprime.q)), phi))
        Mw = spectral_pair(w, w, 1)
        zero(Mw-1-s.sqrt(2), 'the same initial receiver resource in both phases')
        E = spectral_pair(u, u, 0)
        zero(E-s.Rational(5, 2), 'the same total original kinetic energy')
        zero(2*spectral_pair(u, jets[1], 0)
             +s.Rational(2, 7)*spectral_pair(u, u, 2),
             'the complete actual unforced energy balance')
        Mwp = 2*spectral_pair(w, wprime, 1)
        interaction = lambda v, z: projection(scale(-1, [f.adv(v, p) for p in z]))
        advection = interaction(phi, w)
        deformation = interaction(w, phi)
        intrinsic = interaction(w, w)
        full_receiver_rhs = add(scale(Q(1, 7), [f.lap(p) for p in w]),
                                advection, deformation, intrinsic,
                                scale(-Q(int(F.p), int(F.q)), phi))
        eqv(wprime, full_receiver_rhs,
            'the actual receiver keeps complete pressure and parent feedback')
        T = 2*spectral_pair(w, advection, 1)
        S = 2*spectral_pair(w, deformation, 1)
        P = 2*spectral_pair(w, intrinsic, 1)
        zero(Mwp+s.Rational(2, 7)*spectral_pair(w, w, 3)-T-S-P,
             'the complete physical critical receiver balance')
        zero(T-s.Rational(sign, 2)*(1-s.sqrt(2)), 'the actual advection work')
        zero(S-s.Rational(sign, 2)*s.sqrt(2), 'the actual deformation work')
        zero(P, 'the fixture initially isolates parent refeeding from self-production')
        rate = s.expand(aprime+g*(Mwp+21*aprime*Mw))
        expected = (5+(94+97*s.sqrt(2))*g)/14 if sign == -1 else (
            -9-(186+197*s.sqrt(2))*g)/14
        zero(rate-expected, 'the complete nonlinear weight derivative and viscous NS work')
        rows.append({'phase': sign, 'a_prime': str(aprime), 'internal_parent_source': str(F),
                     'Mw': str(Mw), 'reserve_derivative': str(rate),
                     'T_advection': str(T), 'S_deformation': str(S),
                     'intrinsic_production': str(P),
                     'pressure_modes': len(pressures[0]),
                     'full_tangent_modes': len(set().union(*(q.keys() for q in jets[1])))})
    return {
        'data': 'u_sigma=(sin y-sigma*sin(x+y)+cos z, sin x+sigma*sin(x+y),0)',
        'viscosity': '1/7', 'parent': 'a=2*integral u_x*sin y=1',
        'tested_reserve': 'R=a^2/2+exp(3a/nu)*M_w, w=u-a*sin(y)e_x; g=exp(21)',
        'complete_actual_rows': rows,
        'decision': 'the direct adaptive extension grows in the refed phase; finite original-data payment remains possible',
        'scope': 'actual full NS initial tangents and local intervals, not an independently forced parent or a long-time counterexample',
    }


def complete_generic_defect_and_coarse_price():
    a, nu, g, F, Mw, Lw, T, S, P = s.symbols(
        'a nu g F Mw Lw T S P', real=True)
    aprime = -nu*a+F
    Mwprime = -2*nu*Lw+T+S+P
    Rprime = a*aprime+g*Mwprime+3*g*aprime*Mw/nu
    defect = F*(a+3*g*Mw/nu)+g*(P+T+S-3*a*Mw)
    zero(Rprime+2*nu*(a*a/2+g*Lw)-defect,
         'the exact reserve law keeps both internal refeeding and receiver self-production')
    E0, R, production, dissipation, t, H = s.symbols(
        'E0 R production dissipation t H', positive=True)
    gamma = 3*E0/nu
    lower = s.sqrt(2)*E0**s.Rational(3, 2)
    remainder = lower*(s.exp(-gamma*t)-s.exp(-gamma*H))/gamma
    zero(s.diff(remainder, t)+lower*s.exp(-gamma*t),
         'the horizon allowance is fixed before the continuation')
    upper_rate = -dissipation+production+gamma*R+lower
    discounted = s.exp(-gamma*t)*(upper_rate-gamma*R)+s.diff(remainder, t)
    zero(discounted-s.exp(-gamma*t)*(-dissipation+production),
         'the original energy pays coarse renewal without discarding intrinsic work')
    return {
        'actual_parent_equation': 'a_prime=-nu*a+F, F=2*integral u_x*u_y*cos y; pressure remains in the full equation',
        'exact_defect_for_a_positive': 'Rprime+2nu*(L_parent+g*L_w)=F*(a+3g*M_w/nu)+g*(P_self+T_adv+S_def-3a*M_w)',
        'cross_bound': 'T_adv+S_def<=(1+sqrt(2))*|a|*M_w<=3|a|*M_w',
        'original_coarse_bounds': '|F|<=E0, |a|<=sqrt(2E0)',
        'paid_coarse_law': 'Rprime+2nu*(L_parent+g*L_w)<=g*P_self+gamma*R+C0, gamma=3E0/nu, C0=sqrt(2)*E0^(3/2)',
        'nonnegative_discounted_reserve': 'exp(-gamma*t)*R+C0*(exp(-gamma*t)-exp(-gamma*H))/gamma',
        'unpaid': 'the signed discounted intrinsic production integral exp(-gamma*t)*g*P_self',
        'scaling_filter': 'on the period-pi subspace, u=2v(4t,2x) has a=F=0 and w=u, leaving the full uncontrolled NS self-production',
        'scope': 'coarse payment analytic for all actual mean-zero periodic prefixes; not an arbitrary-data continuation bound',
    }


def main():
    print(json.dumps({
        'transported_reference': transported_reference(),
        'actual_tail_costs': actual_tail_costs(),
        'nonnegative_family_reserve': nonnegative_family_reserve(),
        'actual_parent_refeeding': actual_parent_refeeding(),
        'generic_defect_and_paid_coarse_part': complete_generic_defect_and_coarse_price(),
        'status': 'actual evolving history checked; arbitrary-data intrinsic payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
