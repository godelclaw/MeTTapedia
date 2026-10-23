#!/usr/bin/env python3
"""A physical history payment for moving thin Fourier observations of NS.

Use the complete actual equation u_t=nu Delta u+N(u), including pressure.
On R3 let v=m_t(D)u, where 0<=m_t<=1 is real/even and its support lies
over a transverse set of area at most A about an axis n(t). Axes, centers
and the selected axial frequencies may change. The full axial frequency
line is allowed. A one-dimensional heat estimate and the complete NS
partial-Fourier source bound give a finite original E0,nu,H allowance for
integral||grad v||infinity,F. No evolution as autonomous NS is assigned
to v. The ENDPOINT selector acts on the full historical Duhamel equation;
it is not silently replaced by a historical selector.

The normalized mean-zero periodic counterpart allows at most M transverse
fibers, infinitely many axial harmonics, and arbitrary changes of offsets
and choices among the three coordinate axes. Its price is independent of
how many fibers are visited over time. Continuous rotations are asserted
on R3 only, not for the integer torus lattice.

Both estimates retain a nonnegative original-energy reserve and the AGE
PROFILE of the actual source. Fractional heat memory is not one scalar
Markov state. A positive mixture of exponential filters reconstructs it.
The accepted critical mixed-source consumer applies to m_t; all receiver
positions and both nonnegative slacks remain. No selector time derivative
is needed for the full-u balance. Evolving v or its remainder separately
would require that derivative and the complete physical defects.

A fixed transverse-area coverage claim fails on actual concentrating
Schwartz initial data with positive critical NS production. Even the
best rotating finite-area observation misses most of that source at
large concentration. This refutes universal instantaneous coverage,
not an original-full-datum payment for its complete future history.
A Fourier cylinder is not automatically a localized physical pancake.

Gaussian maxima, kernel constants, Bellman algebra, complete pressure
fixtures and scaling are checked exactly below. The all-prefix PDE,
localization and continuation implications are ANALYTIC, not new Lean
certificates. Arbitrary-data R3/T3 regularity remains OPEN.
"""

import json

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
import moment_bellman_obstruction as old


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,label)


def gaussian_fiber():
    a,r,z=s.symbols('a r z',positive=True)
    integral=s.integrate((r*r+z*z)*s.exp(-2*a*(r*r+z*z)),(z,-s.oo,s.oo))
    expected=s.sqrt(s.pi)/(2*a)**s.Rational(3,2)*s.exp(-2*a*r*r)*(2*a*r*r+s.Rational(1,2))
    zero(integral-expected,'full gradient Gaussian fiber integral')
    x=s.symbols('x',nonnegative=True)
    profile=s.exp(-x)*(x+s.Rational(1,2))
    zero(s.diff(profile,x)-s.exp(-x)*(s.Rational(1,2)-x),'the exact global fiber maximum is at x=1/2')
    zero(s.limit(profile,x,s.oo),'the upper-frequency endpoint vanishes')
    Ck=s.pi**s.Rational(1,4)/(2**s.Rational(3,4)*s.exp(s.Rational(1,4)))
    zero(Ck*Ck-s.sqrt(s.pi)*profile.subs(x,s.Rational(1,2))/2**s.Rational(3,2),
         'uniform axis/offset gradient-kernel constant')
    c3=(2*s.pi)**(-s.Rational(3,2));c2=(2*s.pi)**-1
    zero(2*c2-1/s.pi,'unitary partial-Fourier full-source constant')
    return dict(C_kernel=str(Ck),inverse_Fourier_constant=str(c3),
                actual_source='sup_eta ||Nhat(eta,.)||L2<=E^(1/4) Z^(3/4)/pi, uniform in spatial orientation',
                source_contains='both derivatives of u tensor u and its whole Leray pressure',
                uniform_kernel='C_kernel*(nu*t)^(-3/4)',
                initially_selected_modes='all axial frequencies; transverse area A, not a finite 3D mode count')


def real_laplace_memory():
    t,H,rho=s.symbols('t H rho',positive=True)
    kernel=s.exp(s.Rational(1,2)-t/(2*H))*t**(-s.Rational(3,4))
    tail=s.exp(s.Rational(1,2))*(2*H)**s.Rational(1,4)*s.uppergamma(s.Rational(1,4),t/(2*H))
    zero(s.diff(tail,t)+kernel,'the complete remaining fractional-memory tail')
    integral=s.exp(s.Rational(1,2))*(2*H)**s.Rational(1,4)*s.gamma(s.Rational(1,4))
    zero(s.limit(tail,t,0,dir='+')-integral,'finite original kernel mass')
    mixture=s.integrate(rho**(-s.Rational(1,4))*s.exp(-rho*t),(rho,0,s.oo))/s.gamma(s.Rational(3,4))
    zero(mixture-t**(-s.Rational(3,4)),'positive exponential mixture reconstructs the fractional heat memory')
    # Nonconstant logarithmic derivative rules out a one-exponential memory.
    zero(s.diff(kernel,t)/kernel+s.Rational(3,4)/t+1/(2*H),'no lost fractional age dependence')
    return dict(kernel=str(kernel),tail=str(tail),mass=str(integral),
                majorant_domain='0<age<=H; exp(1/2-age/(2H))>=1',
                carried_state='actual E plus the source age profile, or all positive exponential-filter channels',
                scalar_memory_claimed_Markov=False,
                positive_filter='Yrho_prime=g-(rho+1/(2H))*Yrho, Yrho(0)=0',
                seam='old source ages continue advancing; add new compatible source, never reset the old profile')


def bellman_reserve():
    T,E,Z,nu,x=s.symbols('T E Z nu x',positive=True)
    B=T**s.Rational(1,4)*E/(2*nu)**s.Rational(3,4)
    loss=s.diff(B,T)+2*nu*Z*s.diff(B,E)
    g=E**s.Rational(1,4)*Z**s.Rational(3,4)
    normal=E*T**(-s.Rational(3,4))/(2*nu)**s.Rational(3,4)
    converted=s.powdenest((loss-g).subs(Z,E*x**4/(2*nu*T))/normal,force=True)
    zero(converted-(x**4+s.Rational(1,4)-x**3),'actual energy Bellman source payment')
    square=(x**4+(x-1)**2*(3*x*x+2*x+1))/4
    zero(converted-square,'nonnegative exact Bellman square, including the unused credit')
    # R=C0[sqrt(A E0)Tail + (A/pi)(memory+I*B)].
    I,K,G,Mdot,Bdot,init=s.symbols('I K G Mdot Bdot init',real=True)
    memory_prime=I*G-Mdot
    source_reserve_prime=memory_prime+I*Bdot
    zero(source_reserve_prime+Mdot-I*(G+Bdot),'one memory input is paid by the SAME original Bellman reserve')
    Rprime=-init*K+(memory_prime+I*Bdot)
    zero(Rprime-(-init*K-Mdot+I*(G+Bdot)),'complete signed reserve law')
    return dict(B='(2H-t)^(1/4) E(t)/(2nu)^(3/4), -Bprime>=g=E^(1/4)Z^(3/4)',
                full_reserve='R=C0[sqrt(A E0) Tail(t)+(A/pi)(integral g(s)Tail(t-s)ds+I B(t,E(t)))]>=0',
                C0='(2pi)^(-3/2) C_kernel nu^(-3/4)',
                original_allowance='Gamma_A=C0 I[sqrt(A E0)+(A/pi)(2H)^(1/4) E0/(2nu)^(3/4)]',
                actual_law='Rprime<=-Psi_A<=-||grad(m_t(D)u)||inf on every smooth prefix S<=H',
                input_full_equation=True,initial_original_data_only=True,
                fresh_initial_reserve_on_axis_change=False,
                future_solution_norm_in_allowance=False)


def coefficient(v,k):
    return [z.get(k,f.ZERO) for z in v]


def squared(values):
    return sum(s.Rational(z.x*z.x+z.y*z.y) for z in values)


def pressure_fibers(u,label):
    N,pressure=c.nonlinear(u)
    E=s.Rational(c.kinetic(u));Z=sum(s.Rational(c.kinetic([f.diff(z,j) for z in u])) for j in range(3))
    require(E<=Z,'mean-zero periodic spectral gap')
    stress=[[f.mul(u[i],u[j]) for j in range(3)] for i in range(3)]
    modes=set().union(*(p.keys() for row in stress for p in row),*N)
    fibers={};sourcefibers={};count=0
    for k in modes:
        kk=sum(x*x for x in k)
        R=[[stress[i][j].get(k,f.ZERO) for j in range(3)] for i in range(3)]
        rhs=[-f.II*sum(k[j]*R[i][j] for j in range(3)) for i in range(3)]
        if kk:
            divergence=sum(k[j]*rhs[j] for j in range(3))
            projected=[rhs[i]-k[i]*divergence/kk for i in range(3)]
        else:projected=[f.ZERO]*3
        require(projected==coefficient(N,k),'independent complete divergence-form source including pressure')
        bound=kk*squared([z for row in R for z in row])
        actual=squared(projected)
        require(actual<=bound,'whole pressure-projected source norm at every frequency')
        ell=k[:2]
        fibers[ell]=fibers.get(ell,s.Integer(0))+bound
        sourcefibers[ell]=sourcefibers.get(ell,s.Integer(0))+actual
        count+=1
    require(all(sourcefibers[e]<=fibers[e]<=36*Z*Z for e in fibers),
            'actual complete source fiber bound, not a selected nonlinear leg')
    return dict(label=label,E=str(E),Z=str(Z),full_stress_modes=count,
                full_NS_modes=len(set().union(*N)),full_pressure_modes=len(pressure),
                transverse_fibers=len(fibers),all_modes_and_pressure_retained=True,
                forcing_bound='sup_ell ||N_ell||l2<=6Z',
                coupled_field_not_autonomous_projection=True)


def periodic_kernel():
    a=s.symbols('a',positive=True)
    # S0(a)<=1+sqrt(pi/a), n^2 exp(-a n^2)<=2/(e a)exp(-a n^2/2).
    upper=3/(s.E*a)+(s.sqrt(s.pi)+2*s.sqrt(2*s.pi))/(s.E*a**s.Rational(3,2))
    derivation=(1+s.sqrt(s.pi/a))/(s.E*a)+2*(1+s.sqrt(2*s.pi/a))/(s.E*a)
    zero(upper-derivation,'complete axial and transverse gradient contributions')
    t,nu=s.symbols('t nu',positive=True)
    kernel=s.exp(-nu*t/2)*(2/(nu*t)**s.Rational(1,2)+3/(nu*t)**s.Rational(3,4))
    mass=(2*s.sqrt(2*s.pi)+3*2**s.Rational(1,4)*s.gamma(s.Rational(1,4)))/nu
    zero(s.integrate(kernel,(t,0,s.oo))-mass,'entire uniform periodic-fiber kernel is integrable')
    I,K,G,old=s.symbols('I K G old',real=True)
    # Memory derivative=I*Z-K*Z, while Eprime=-2nuZ pays the new input.
    zero(-old*K+6*(I*G-G*K)+(3*I/nu)*(-2*nu*G)-(-old*K-6*G*K),
         'one original periodic energy-plus-age-profile account')
    return dict(kernel=str(kernel),mass=str(mass),mass_bound='I<36/nu',
                actual_source='sup_ell ||N_ell||l2<=6Z, from full stress derivatives and pressure contraction',
                maximal_envelope='sup_ell sum_n |(ell,n)||u_hat(ell,n)|<=sqrt(E0)k(t)+6 integral k(t-s)Z(s)ds',
                reserve='R=sqrt(E0)Tail(t)+6 integral Z(s)Tail(t-s)ds+(3I/nu)E(t)>=0',
                original_allowance='Gamma_T=I(sqrt(E0)+3E0/nu)<=36sqrt(E0)/nu+108E0/nu^2',
                M_selected_fibers='integral||grad v||inf<=M Gamma_T, regardless of offsets visited',
                torus_axes='any of the three coordinate axes; no continuous rotation of the integer lattice claimed',
                horizon_required=False)


def full_critical_consumer():
    M,L,nu,beta,Rprime,q,Ju,Jw=s.symbols('M L nu beta Rprime q Ju Jw',real=True)
    mixed=12*q*M-4*(Ju-Jw)
    bank=(-12*Rprime-12*q)*M
    zero(beta*(4*Ju+12*Rprime*M)-beta*(4*Jw-mixed-bank),
         'full critical balance retains BOTH mixed and observer-bank slacks')
    return dict(selector='real even scalar0<=m_t<=1; same full current field, contractive critical remainder',
                mixed='|J(u)-J(u-v)|<=3||grad v||inf M(u)',
                beta='exp[12(R-R0)]>=exp[-12R0]',
                exact_balance='(beta M)prime+2nu beta L=4beta J(u-v)-sigma',
                sigma='beta[12qM-4(Ju-Jw)]+beta[-12Rprime-12q]M>=0',
                selector_derivative_in_full_balance=False,
                selector_derivative_in_projected_PDE_required=True,
                entire_unselected_history_paid=False)


def coverage_obstruction():
    seed=old.actual_seed()
    lam,A,cu,m,p,ell,nu=s.symbols('lambda A C_U m p ell nu',positive=True)
    M=m*lam;L=ell*lam**3;production=p*lam**s.Rational(7,2)
    observed=cu*A*s.sqrt(lam)
    slack=production-12*observed*M-2*nu*L
    zero(s.limit(slack/lam**s.Rational(7,2),lam,s.oo)-p,
         'any fixed-area rotating observation misses the large concentrating critical source')
    return dict(accepted_actual_seed=seed,
                localized_seed='reuse the accepted compact-Fourier Schwartz localization with positive critical production p>0',
                initial_data_family='u_lambda(x)=lambda^(3/2)U(lambda*x); SAME energy, different full initial data, not one NS orbit',
                scaling=dict(E='e',M='lambda m',L='lambda^3 ell',critical_production='lambda^(7/2) p',
                             any_fixed_area_selected_gradient='<=C_U A lambda^(1/2), uniform over orientation and transverse position'),
                failed_claim='one universal finite transverse area always leaves a dissipation-dominated critical remainder',
                actual_NS_scope='each datum starts a genuine local unforced solution; the positive initial remainder persists locally for each fixed selector',
                rules_out_full_datum_dependent_area=False,
                rules_out_finite_transient_original_allowance=False,
                one_future_flow_or_blowup_constructed=False)


def forced_shear_filter():
    r,nu,c=s.symbols('r nu c',positive=True)  # r=1-t>0 on the stated interval
    packet_energy=r**4
    Y=s.symbols('Y',positive=True)
    Yprime=4*r**3-2*nu*c-2*nu*Y
    energy_prime=-s.diff(packet_energy,r)+Yprime
    zero(energy_prime+2*nu*(c+Y),
         'the explicitly forced shear obeys the exact unforced kinetic-energy identity')
    zero(energy_prime/2+nu*(c+Y),'the force has zero total kinetic work')
    a=r*r;scale=r**-2
    zero(a*a*scale**2-1,'constant packet gradient L2 cost before the fixed shape factor')
    zero(a*scale**s.Rational(3,2)-1/r,
         'the selected spectral fiber has a nonintegrable gradient history')
    budget,d=s.symbols('budget d',positive=True)
    latest=1-s.exp(-budget/d)
    zero(-d*s.log(1-latest)-budget,'explicit datum-dependent latest possible matching time')
    return dict(actual_field='u=e1[a(t)W_lambda(z)+b(t)cos(y)], a=(1-t)^2, lambda=(1-t)^(-2)',
                shape='real smooth mean-zero compact bump, periodized; ||W_lambda||2=1, ||Wlambda_z||2^2=c lambda^2',
                pressure='0; the entire quadratic NS source is zero',
                background='Y=b^2/2, Yprime+2nuY=4(1-t)^3-2nu c; choose Y0>2nu c exp(2nu)+1',
                energy='E=(1-t)^4+Y, Z=c+Y, Eprime=-2nuZ',
                kinetic_force_work='0 at every preterminal time',
                force='f=u_t-nu Delta u, smooth for t<1; not claimed smooth through t=1',
                projected_fiber='v=e1 a(t)W_lambda(z), exactly one transverse fiber',
                selected_gradient='||grad v||inf=d/(1-t), d>0, so its time integral diverges',
                scenario_exclusion='no finite-energy actual unforced full3D periodic fluid can contain this observed history up to t=1, even with arbitrary hidden parents',
                quantitative_matching_limit='S<=1-exp(-Gamma_T/d) if the selected gradient equals d/(1-t) on[0,S]',
                energy_inequality_alone_suffices=False,
                imported_forced_theorem_hypotheses_claimed=False,
                unforced_blowup_claimed=False,
                field_and_PDE_identification='analytic; finite scaling and work identities checked here')


def main():
    u=old.seed();N=c.nonlinear(u)[0]
    coupled=[f.add(a,f.scale(f.QQ_I(s.Rational(1,4)),b)) for a,b in zip(u,N)]
    # The second fixture contains its actual generated modes and every parent.
    print(json.dumps(dict(real_gaussian_fiber=gaussian_fiber(),
        real_memory=real_laplace_memory(),real_bellman=bellman_reserve(),
        periodic_pressure_fixtures=[pressure_fibers(u,'positive full3D seed'),
                                    pressure_fibers(coupled,'seed plus complete generated field')],
        periodic_adaptive_payment=periodic_kernel(),
        full_critical_consumer=full_critical_consumer(),
        geometric_coverage_test=coverage_obstruction(),
        forced_pattern_filter=forced_shear_filter(),
        scope=dict(new_Lean_certification=False,new_Lean_declarations=0,
                   actual_full_NS_source=True,rotating_axes_on_R3=True,
                   freely_rotating_torus_lattice=False,
                   constant_footprint_entire_history_paid=True,
                   physical_pancake_to_spectral_cylinder_identified=False,
                   changing_footprint_area_paid=False,
                   all_unselected_signed_critical_history_paid=False,
                   arbitrary_unforced_regularity=False,actual_unforced_blowup=False,
                   projected_observer_assumed_autonomous=False)),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
