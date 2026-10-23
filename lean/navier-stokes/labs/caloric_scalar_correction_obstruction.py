#!/usr/bin/env python3
"""No universal scalar critical-moment correction makes Rc monotone.

Write M=||Lambda^(1/2)u||2^2 on the normalized period2pi torus. For each
viscosity nu>0 and ANY fixed differentiable function phi_nu of M, there
is smooth real mean-zero divergence-free actual unforced NS initial data
where Rc+phi_nu(M) has a strictly positive right derivative. The same
conclusion holds for a Rc+phi_nu(M) with any fixed a>0, by division by a.
No positivity or monotonicity assumption on phi is needed.

This is a consumer of the prior COMPLETE all-mode/all-age certificate at
u*=16(W-N(W)), W=(sin z,sin x,sin y),nu1. That unchanged certificate gives
Rcprime>250. Exact algebra gives
 M*=384+192sqrt2, -5000<Mprime*=5376-6912sqrt2<0.
The full caloric PDE, its relative sensitivity and actual NS tangent
commute with integer parabolic replication u_l(t,x)=l u(l^2t,l x):
 Rc_l=l^3Rc, M_l=l^3M, and both physical rates scale by l^5.
These are normalized torus density scalings, not R3 Jacobian scalings.

Set l=16 and m=l^3M*. One actual initial state is the replicated u*.
Its rate can be nonpositive only if phi'(m)>1/20. A second actual datum is
 A(sin y,0,sin x-sin(x+y)), with (1+sqrt2/2)A^2=m.
Here A>800, Rcprime=-2(1+sqrt2)A^2, and
 Mprime=A^2[(sqrt2-1)A/2-2(1+sqrt2)].
At phi'(m)>1/20 its corrected rate exceeds 11A^2/4>0. At phi'(m)<=1/20
the first state's corrected rate is already positive. Thus the SAME
visible M demands incompatible correction slopes. Both derivatives are
those of genuine local smooth unforced NS, not freely chosen jets or
closed finite-dimensional dynamics. No reset of initial data is involved.
Viscosity-amplitude-time scaling gives the statement for every nu>0;
the matching triangular amplitude satisfies A/nu>800.

In particular K4=Rc+4nu(sqrt(M+nu^2)-nu) is not universally decreasing.
Already l=2 yields its rate>1600 at nu1, and >1600nu^3 after viscosity
scaling. This is an exact analytic consumer of the inherited whole-PDE
forecast proof; the checker below does not recompute that enclosure.
It verifies all output pressures, actual and forecast time-jet scaling,
the exact matching moment and the rational separation margins.

The obstruction concerns a UNIVERSAL CURRENT-MOMENT correction. It does
not exclude a function of further geometry, original-data-dependent or
history-dependent controls, a finite original allowance, or a bounded
critical-storage theorem. It does not disprove NS regularity, produce
blowup, or give a finite-energy whole-space example. General PDE and
all-age scaling arguments are analytic, not inferred solely from finite
jets. These checks are not new Lean proofs; no novelty is claimed.
"""
import json
from fractions import Fraction as Q
import sympy as s
import frozen_transport_reserve as fr
import caloric_parent_forecast as caloric
import caloric_reserve_growth as growth
import current_spectrum_renewal as csr


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,label)


def replicate(field,l,amplitude):
    return [{tuple(l*x for x in k):amplitude*z for k,z in row.items()} for row in field]


def actual_replication():
    u=fr.scale(16,growth.datum());N,P=fr.c.nonlinear(u)
    actual,ap=fr.velocity_time_jets(u,s.Rational(1),2)
    a,f,fp=caloric.forecast_jets(u,s.Rational(1),2)
    M=s.simplify(fr.hr.sobolev_pair(u,u));Mp=s.simplify(2*fr.hr.sobolev_pair(u,actual[1]))
    zero(M-384-192*s.sqrt(2),'The exact inherited critical moment')
    zero(Mp-5376+6912*s.sqrt(2),'The actual unforced inherited moment rate')
    require(csr.enclosure(Mp)[0]>-5000 and csr.enclosure(Mp)[1]<0,'Strict moment-rate bounds')
    results=[]
    for l in [2,16]:
        ul=replicate(u,l,l);Nl,Pl=fr.c.nonlinear(ul)
        fr.equal(Nl,replicate(N,l,l**3),'The full nonlinear source commutes with parabolic replication')
        fr.f.equal(Pl,{tuple(l*x for x in k):l*l*z for k,z in P.items()},'Every canonical pressure mode is retained')
        al,apl=fr.velocity_time_jets(ul,s.Rational(1),2)
        _,fl,fpl=caloric.forecast_jets(ul,s.Rational(1),2)
        for j in range(3):
            fr.equal(al[j],replicate(actual[j],l,l**(2*j+1)),'Complete actual NS time-jet scaling')
            fr.equal(fl[j],replicate(f[j],l,l**(2*j+1)),'Complete caloric forecast age-jet scaling')
        zero(fr.hr.sobolev_pair(ul,ul)-l**3*M,'Exact normalized torus moment density scaling')
        zero(2*fr.hr.sobolev_pair(ul,al[1])-l**5*Mp,'Exact physical moment-rate scaling')
        results.append(dict(integer=l,input_modes=len(fr.modes(ul)),source_modes=len(fr.modes(Nl)),
            pressure_modes=len(Pl),second_actual_modes=len(fr.modes(al[2])),
            actual_jets_checked=3,caloric_jets_checked=3,moment_density_power=3,physical_rate_power=5))
    return dict(fixtures=results,initial_M=str(M),initial_Mprime=str(Mp),
        inherited_complete_forecast_floor='Rcprime>250 at exactly16(W-N(W)),nu1',
        inherited_forecast_replayed_here=False,all_age_scaling_proved_analytic=True,
        forecast_scaling='f_l(s,x)=l f(l^2s,l x)',
        physical_solution_scaling='u_l(t,x)=l u(l^2t,l x)',
        R3_Jacobian_silently_used=False,actual_unforced_local_histories=True)


def incompatible_slopes():
    lo=s.Rational(7,5);hi=s.Rational(3,2);l=16
    require(lo**2<2<hi**2,'Exact positive sqrt2 brackets')
    Mstar=384+192*s.sqrt(2);m=l**3*Mstar;mu=1+s.sqrt(2)/2
    A=s.sqrt(m/mu)
    zero(mu*A*A-m,'Both actual initial states have exactly the same visible M')
    require(l**3*384>2*800**2,'The matching triangular amplitude is strictly larger than800')
    require(1+hi/2<2 and (lo-1)/2>=s.Rational(1,5) and 2*(1+hi)<=5,
            'All elementary amplitude and rate bounds are strict or outward')
    first_floor=s.Rational(250)-s.Rational(5000,20)
    second_floor=-5+s.Rational(1,20)*(s.Rational(1,5)*800-5)
    zero(first_floor,'First branch uses the strict inherited Rc and moment margins')
    zero(second_floor-s.Rational(11,4),'The opposite branch has a positive uniform margin')
    require(second_floor>0,'The scalar slopes cannot both pay the actual rates')
    return dict(quantifier='every nu>0 and every fixed differentiable phi_nu(M), some actual smooth unforced periodic datum',
        positive_Rc_coefficient='every fixed a>0 by dividing phi by a',
        chosen_replication=l,matching_M_nu1=str(s.expand(m)),
        matching_triangular_amplitude_nu1=str(A),matching_relative_amplitude='A/nu>800',
        branch_one='phi_nu_prime(m)<=1/20 implies the replicated actual rate>0',
        branch_two='phi_nu_prime(m)>1/20 implies triangular rate>11nu A^2/4',
        scalar_correction_sign_assumed=False,scalar_correction_monotone_assumed=False,
        universal_Rc_plus_phi_M_monotonicity_refuted=True,
        datum_dependent_phi_refuted=False,further_geometric_state_refuted=False,
        full_history_allowance_refuted=False,original_NEXT0_refuted=False)


def sqrt_critic():
    # At l2, sqrt(M_l+1)>50, hence2/sqrt(M_l+1)<1/25.
    require(2**3*384+1>50**2,'An exact lower square bound for the true denominator')
    margin=(Q(250)-Q(5000,25))*2**5
    require(margin==1600,'Strict inherited whole-PDE K4 margin')
    return dict(stock='K4=Rc+4nu(sqrt(M+nu^2)-nu)',
        actual_datum='nu*2*u_star(2x), u_star=16(W-N(W))',
        actual_rate_lower='>1600nu^3',nu1_lower=str(margin),
        scalar_slope_upper_nu1='2/sqrt(M_l+1)<1/25',
        actual_original_amplitude16_K4_rate='<-10 by the inherited complete forecast upper bound',
        universal_monotonicity_refuted=True,all_viscosities_by_actual_scaling=True,
        original_full_datum_allowance_refuted=False,actual_NS_integrator=False)


if __name__=='__main__':
    print(json.dumps(dict(replication=actual_replication(),slopes=incompatible_slopes(),critic=sqrt_critic(),
        scope=dict(inherited_whole_PDE_certificate_consumed=True,new_exact_Fourier_checks=True,
            analytic_general_PDE_argument=True,new_Lean_declarations=0,new_axioms=0,
            new_physical_NS_numerical_histories=0,whole_space_counterexample=False,
            NS_regularity_refuted=False,arbitrary_data_R3_T3_payment='OPEN',novelty_claim=False)),indent=2,sort_keys=True))
