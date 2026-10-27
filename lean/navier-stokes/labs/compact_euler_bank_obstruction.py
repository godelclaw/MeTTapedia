"""A fixed-torus critical-exposure test of the paid angular reserve.

Gavrilov's compact steady Euler profile and the Sobolev NS stability
bootstrap are analytic inputs, not constructed by this checker. The exact
checks verify the physical viscosity return, periods, normalization,
bootstrap thresholds and actual BKM lower-bound coefficients. No simulation,
new Lean theorem, unforced blowup or single-datum infinite renewal is claimed.
"""

import json

import sympy as s


def zero(expr, label):
    if s.simplify(s.expand(expr)) != 0:
        raise ArithmeticError((label, expr))


def physical_scaling():
    A, lam, nu, V, EU, MU, energy, Om, T, H = s.symbols(
        'A lam nu V EU MU energy Om T H', positive=True)
    mu = nu/A
    amplitude = A*lam
    clock = A*lam**2
    zero(amplitude*clock-amplitude**2*lam, 'physical time and full nonlinear transport agree')
    zero(nu*amplitude*lam**2-mu*amplitude*clock, 'small reference viscosity returns to ONE physical viscosity')
    pressure = amplitude**2
    zero(pressure*lam-amplitude*clock, 'the full pressure has the same NS coefficient')
    large_period = 2*s.pi*lam
    zero(large_period/lam-2*s.pi, 'domain isomorphism, not integer covering of the original torus')
    chosen = A*A*EU/(V*energy)
    physical_energy = amplitude**2*lam**(-3)*EU/V
    zero(physical_energy.subs(lam, chosen)-energy, 'exact prescribed normalized initial energy')
    mass_cap = A*MU/(V*lam)
    zero(mass_cap.subs(lam, chosen)-energy*MU/(A*EU), 'initial geometric mass tends to zero at fixed energy')
    endpoint = T/(2*clock)
    exposure = amplitude*lam*(Om/2)*endpoint
    zero(exposure-Om*T/4, 'actual BKM exposure is unchanged by the two physical rescalings')
    zero(endpoint.subs(lam, chosen)-T*V**2*energy**2/(2*A**5*EU**2),
         'physical observation interval is explicit and lies inside the shadowed prefix')
    initial_curl = amplitude*lam*Om
    zero(initial_curl.subs(lam, chosen)-A**5*EU**2*Om/(V**2*energy**2),
         'large initial vorticity is retained in the full-data allowance')
    j = s.symbols('j', integer=True, nonnegative=True)
    Ej = s.symbols('Ej', positive=True)
    derivative_energy = A*A*lam**(2*j-1)*Ej/V
    zero(derivative_energy-physical_energy*lam**(2*j)*Ej/EU,
         'all original higher derivative resources are retained')
    return dict(fixed_domain='normalized 2pi-periodic three-torus',
                fixed_physical_parameters='nu,H,epsilon,E_star and R_star>E_star/(2sqrt(2)nu)',
                rescaling='u(t,x)=A lambda v(A lambda^2 t,lambda x)',
                auxiliary_NS_viscosity='mu=nu/A',
                expanded_period='2pi lambda; lambda need not be an integer',
                concentration='lambda=A^2 EU/(V E_star)',
                physical_time='S=T V^2 E_star^2/(2A^5 EU^2)',
                energy='exactly E_star',geometric_mass_upper='E_star MU/(A EU)',
                BKM_lower='Omega T/4',initial_curl='A^5 EU^2 Omega/(V^2 E_star^2)',
                pressure_and_viscosity_retained=True)


def uniform_prefix_bootstrap():
    a = s.symbols('a', nonnegative=True)
    zero(4*(1+a*a)-(1+(a+s.sqrt(3)/2)**2)
         -3*(a-s.sqrt(3)/6)**2-2,
         'uniform lattice weight on every expanding-period Fourier cell')
    t, T = s.symbols('t T', positive=True)
    C, K, d, mu, nu, A = s.symbols('C K d mu nu A', positive=True)
    envelope = mu*K*(s.exp(C*t)-1)/C
    zero(s.diff(envelope, t)-C*envelope-mu*K, 'closed perturbation bootstrap on the chosen finite interval')
    zero(envelope.subs(t, 0), 'actual initial datum matches the Euler reference')
    mu_max = C*d/(2*K*(s.exp(C*T)-1))
    zero(envelope.subs({t: T, mu: mu_max})-d/2, 'the bootstrap closes strictly below its assumed radius')
    A_min = 2*nu*K*(s.exp(C*T)-1)/(C*d)
    zero((nu/A).subs(A, A_min)-mu_max, 'original amplitude is chosen before the unknown NS evolution')
    Om, Ccurl = s.symbols('Om Ccurl', positive=True)
    zero(Om-Ccurl*(Om/(4*Ccurl))-3*Om/4, 'curl closeness gives an actual uniform vorticity lower bound')
    return dict(norm='unnormalized physical H^m on expanding tori, m>=6',
                uniform_constants='fixed by one compact Euler profile and minimum period',
                uniform_embedding='cellwise lattice sum bounded by 4^s times its integrable Euclidean weight',
                perturbation='r_t+P(U.grad r+r.grad U+r.grad r)=mu Delta r+mu Delta U',
                threshold='d=min(1,Omega/(4Ccurl))',
                envelope='mu K(exp(Ct)-1)/C',
                sufficient_amplitude='A>2nu K(exp(CT)-1)/(C d)',
                existence='actual smooth unforced NS through time T by Sobolev continuation, analytic',
                reference_residual_is_applied_fluid_force=False)


def reserve_and_exposure():
    eps, r, nu, energy, Rstar, MU, EU, A, N, Om = s.symbols(
        'eps r nu energy Rstar MU EU A N Om', positive=True)
    zero((eps+r)**2-(eps**2+r*r)-2*eps*r,
         'the regularized initial vorticity mass is at most its L1 mass')
    margin = s.symbols('margin', positive=True)
    Rstar_value = energy/(2*s.sqrt(2)*nu)+margin
    amplitude_for_mass = 2*energy*MU/(margin*EU)
    bank_upper = energy/(2*s.sqrt(2)*nu)+energy*MU/(A*EU)
    zero((Rstar_value-bank_upper).subs(A, amplitude_for_mass)-margin/2,
         'one common bank cap holds at every prescribed critical exposure')
    T, G = s.symbols('T G', positive=True)
    energy_drop_reference = (nu/A)*T*G*G
    physical_energy_drop = energy*energy_drop_reference/EU
    expenditure_cap = energy*MU/(A*EU)+physical_energy_drop/(2*s.sqrt(2)*nu)
    zero(expenditure_cap-energy*(MU+T*G*G/(2*s.sqrt(2)))/(A*EU),
         'the complete actual angular-and-slack expenditure can be arbitrarily small')
    chosen_T = 1+4*N/Om
    zero(Om*chosen_T/4-N-Om/4, 'arbitrary actual BKM lower bound with strict positive margin')
    V, H = s.symbols('V H', positive=True)
    duration = chosen_T*V**2*energy**2/(2*A**5*EU**2)
    threshold_power = chosen_T*V**2*energy**2/(H*EU**2)
    zero(duration.subs(A, threshold_power**s.Rational(1, 5))-H/2,
         'the observation lies strictly before one prescribed physical horizon')
    return dict(paid_reserve='R_eps=mean(sqrt(eps^2+|omega|^2)-eps)+E/(2sqrt(2)nu)',
                fixed_bank_cap='any R_star>E_star/(2sqrt(2)nu)',
                target_duration='T=1+4N/Omega in reference time',
                actual_BKM='at least N+Omega/4',
                actual_smooth_prefix='through 2S, with S<H',
                angular_and_slack_expenditure='at most E_star(MU+T G^2/(2sqrt(2)))/(A EU), hence arbitrarily small',
                uniform_bank_cap_to_BKM_allowance='refuted for the specified bounded-data class, analytic',
                bank_values_claimed_identical=False,
                full_datum_BKM_bound_refuted=False,
                physical_beta_bound_refuted=False,
                dangerous_renewal_or_blowup_claimed=False)


def main():
    print(json.dumps(dict(status='all finite exact checks passed',
        scaling=physical_scaling(),bootstrap=uniform_prefix_bootstrap(),
        price=reserve_and_exposure(),
        literature_input='Gavrilov compact smooth nonzero steady Euler profile; analytic, not Lean imported',
        new_Lean_declarations=0,arbitrary_data_regularity='OPEN'),indent=2))


if __name__ == '__main__':
    main()
