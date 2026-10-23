#!/usr/bin/env python3
"""A critical source correction cancels a square but creates an unpaid bill.

Retain the full actual unforced NS source N=-Pi(u.grad u), h=u_t and
 R_N=DN[h]-nu Delta N
    =-Pi(N.grad u)-Pi(u.grad N)+2nu sum_j Pi(du_j.grad du_j).
No pressure, source or receiver is suppressed. The critical norm
 V=||Lambda^(-3/2)N||2^2 satisfies
 Vprime+2nu Y=2T_N,
 Y=||Lambda^(-1/2)N||2^2,
 T_N=<Lambda^(-3/2)N,Lambda^(-3/2)R_N>.
Sobolev duality gives V<=S_D^6 M^2 for a fixed suitable domain constant,
M=||Lambda^(1/2)u||2^2, on R3 and the mean-zero torus. Thus
 Q=Rc+M+V/(2nu^2)
is nonnegative, coercive through the existing Rc and finite at the
original datum without an assumption on the unknown future. It obeys
 Qprime+3nu L+zeta/nu=I_c+T_N/nu^2,
zeta=||Lambda^(-1/2)h||2^2. The positive Y cancels exactly. This is not
an original-data payment: the nonlinear and viscous parts of T_N remain.

An actual finite-amplitude 3D test rejects automatic absorption. At
u0=16(W-N(W)), W=(sin z,sin x,sin y), nu=1, the complete source calculation
gives T_N-zeta-3L>57000 and Vprime/2>63000. The prior entire-forecast
certificate gives Rcprime>250 and (Rc+M)prime<-3900 at this SAME datum.
Together they imply Qprime>59000 along its actual unforced NS solution.
Viscosity-amplitude scaling gives Qprime>59000nu^3 at the corresponding
datum16nu(W-N(W)), for every nu>0, while the original joint rate is
<-3900nu^3. The explicitly displayed constants below use nu=1.
The correction makes a favorable existing joint decrease into a large
increase. These conclusions use the prior all-mode/all-age certificate
from caloric_reserve_growth and caloric_stock_obstructions; this fast
checker verifies the new exact source and the consumer margin, not a
fresh numerical replay of that already checked forecast proof.

The finite-age action law is also retained without dropping endpoints:
 G_s=Pi[(H_sN).grad f_s], z=Df[h]-partial_s f,
 (partial_t-partial_s)G_s=Pi[(H_sR_N).grad f_s]+Pi[(H_sN).grad z_s],
 partial_t integral_0^sigma||G_s||H^(-1)^2 ds
 =||G_sigma||H^(-1)^2-||G_0||H^(-1)^2
  +2integral_0^sigma<G_s,Pi[(H_sR_N).grad f_s]+Pi[(H_sN).grad z_s]>H^(-1).
Both response positions, complete viscous commutator and finite endpoint
remain. No infinite-age passage is claimed from this identity alone.

This rejects pointwise T_N<=nu zeta+3nu^3 L and monotonicity of this
correction. It does not refute a finite original allowance, the original
Rc+M target, NEXT1, Ben's mechanism or NS regularity. The active candidate
is not replaced merely because an algebraic square can be cancelled.
In the original equation Y and zeta are already a correlated signed
difference; removing one term at the expense of nonlinear source growth
can destroy its useful cancellation.

The two finite-original-allowance contracts are equivalent, not a new
regularity reduction. Write c=S_D^6/(2nu^2), J=Rc+M. If
 J(S)+delta nu integral L<=B=J0+K_J
on every same-datum prefix, then V(S)/(2nu^2)<=cB^2 and
 Q(S)+delta nu integral L<=Q0+K_Q,
 K_Q=K_J+cB^2-V0/(2nu^2)>=0.
Conversely the Q contract gives the J contract with
 K_J=K_Q+V0/(2nu^2).
These maps use only original constants once a contract is proved. They
do not prove either contract. The integrated bills differ by the exact
terminal contribution (V(S)-V0)/(2nu^2); it must not be discarded or reset.

The general PDE identities, Sobolev bound and actual local-history
interpretation are analytic. Exact full Fourier identities, pressures
and rational radical margins below are consistency certificates, not
new Lean proofs or a closed Galerkin evolution. No novelty is claimed.
"""
import json
from math import comb
import sympy as s
import frozen_transport_reserve as fr
import current_spectrum_renewal as csr
import caloric_parent_forecast as cal
import caloric_reserve_growth as growth


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,label)


def jet_transport(a,b,count):
    fields=[];pressures=[]
    for j in range(count+1):
        terms=[];p={}
        for i in range(j+1):
            term,q=fr.transport(a[i],b[j-i]);terms.append(fr.scale(comb(j,i),term))
            p=fr.f.add(p,fr.f.scale(comb(j,i),q))
        fields.append(fr.add(*terms));pressures.append(p)
    return fields,pressures


def source_balance(u,nu):
    N,P=fr.c.nonlinear(u);h=fr.add(fr.scale(nu,fr.lap(u)),N)
    actual,actual_P=fr.velocity_time_jets(u,nu,2)
    fr.equal(actual[1],h,'The actual canonical unforced tangent')
    Nt=csr.tangent(u,h)
    fr.equal(actual[2],fr.add(fr.scale(nu,fr.lap(h)),Nt),
             'The complete actual source variation is the unforced linearization')
    RN=fr.add(Nt,fr.scale(-nu,fr.lap(N)))
    nonlinear=csr.tangent(u,N)
    commutator=fr.add(*(fr.transport(csr.derivative(u,j),csr.derivative(u,j))[0] for j in range(3)))
    viscous=fr.scale(2*nu,commutator)
    fr.equal(RN,fr.add(nonlinear,viscous),'Both nonlinear parents and the entire viscous commutator')
    V=fr.hr.sobolev_pair(N,N,-3);Y=fr.hr.sobolev_pair(N,N,-1)
    Vprime=2*fr.hr.sobolev_pair(N,Nt,-3)
    TN=fr.hr.sobolev_pair(N,nonlinear,-3);TV=fr.hr.sobolev_pair(N,viscous,-3);T=TN+TV
    zero(Vprime+2*nu*Y-2*T,'The complete critical source-storage law')
    M=fr.hr.sobolev_pair(u,u);L=fr.hr.sobolev_pair(u,u,3)
    zeta=fr.hr.sobolev_pair(h,h,-1);Mprime=2*fr.hr.sobolev_pair(u,h)
    zero(Mprime+nu*L-(Y-zeta)/nu,'The original signed source-minus-time action remains exact')
    I=s.symbols('I',real=True)
    Qprime=I-2*nu*L+Mprime+Vprime/(2*nu**2)
    zero(Qprime+3*nu*L+zeta/nu-I-T/nu**2,'The added bank cancels Y but not its regeneration')
    return dict(u=u,N=N,pressure=P,Nt=Nt,RN=RN,h=h,V=V,Y=Y,T=T,
        nonlinear=TN,viscous=TV,zeta=zeta,L=L,M=M,Mprime=Mprime,Vprime=Vprime,
        second_modes=len(fr.modes(actual[2])),second_pressure_modes=len(actual_P[1]))


def finite_age_law():
    u=cal.cube();nu=s.Rational(2,7);data=source_balance(u,nu)
    a,f,fp=cal.forecast_jets(u,nu,3);h=f[1]
    _,g=cal.sensitivity(a,f,h,nu,2)
    z=[fr.add(g[j],fr.scale(-1,f[j+1])) for j in range(3)]
    fr.equal(z[0],[{},{},{}],'No fictitious initial unforced response')
    n=cal.heat_jets(data['N'],nu,3)
    nt=cal.heat_jets(data['Nt'],nu,2)
    rn=cal.heat_jets(data['RN'],nu,2)
    G,PG=jet_transport(n,f,3)
    t1,p1=jet_transport(nt,f,2);t2,p2=jet_transport(n,g,2)
    s1,q1=jet_transport(rn,f,2);s2,q2=jet_transport(n,z,2)
    for j in range(3):
        fr.equal(fr.add(t1[j],t2[j],fr.scale(-1,G[j+1])),fr.add(s1[j],s2[j]),
                 'Complete physical-minus-age source law')
        fr.f.equal(fr.f.add(p1[j],p2[j],fr.f.scale(-1,PG[j+1])),fr.f.add(q1[j],q2[j]),
                   'Canonical pressure satisfies the same complete differentiated law')
    require(any(s2[1]),'The evolving receiver response cannot be discarded')
    gt=fr.add(t1[0],t2[0]);source=fr.add(s1[0],s2[0])
    zero(2*fr.hr.sobolev_pair(G[0],gt,-2)-2*fr.hr.sobolev_pair(G[0],G[1],-2)
         -2*fr.hr.sobolev_pair(G[0],source,-2),'The Hminus1 squared-action density balance')
    return dict(input_modes=len(fr.modes(u)),source_modes=len(fr.modes(data['N'])),
        source_pressure_modes=len(data['pressure']),
        full_G_age_jet_modes=[len(fr.modes(v)) for v in G],
        full_G_age_pressure_modes=[len(p) for p in PG],
        physical_minus_age_jets_checked=3,response_positions_retained=2,
        nonzero_generated_response_retained=True,canonical_pressure_identities_checked=True,
        finite_endpoint='||G_sigma||Hminus1^2-||G0||Hminus1^2',
        infinite_age_boundary_discarded=False,
        finite_age_history_payment_proved=False)


def reciprocal_test():
    u=fr.scale(16,growth.datum());d=source_balance(u,s.Rational(1))
    expectedV=s.Rational(2048,9)*s.sqrt(6)+s.Rational(12288,25)*s.sqrt(5)+12288*s.sqrt(2)+24576
    expectedT=-245760-s.Rational(77824,9)*s.sqrt(6)+s.Rational(57344,25)*s.sqrt(5)+278528*s.sqrt(2)
    zero(d['V']-expectedV,'Complete source norm, no frequency cutoff')
    zero(d['T']-expectedT,'Complete nonlinear and viscous regeneration')
    zero(d['Mprime']-(5376-6912*s.sqrt(2)),'Same physical datum as the prior full-forecast certificate')
    reaction_gap=s.simplify(d['T']-d['zeta']-3*d['L'])
    bank_rate=s.simplify(d['Vprime']/2)
    inherited_Rc_floor=s.Integer(250)
    corrected_lower=s.simplify(inherited_Rc_floor+d['Mprime']+bank_rate)
    require(csr.enclosure(reaction_gap)[0]>57000,'Source reaction exceeds both proposed absorbers')
    require(csr.enclosure(bank_rate)[0]>63000,'The added source bank strongly increases')
    require(csr.enclosure(corrected_lower)[0]>59000,'The prior actual Rc floor gives a positive complete corrected rate')
    # A constant solenoidal force F=N(u0) does no direct initial energy work.
    # Its source-bank defect is still DN[F], so the unforced result cannot be copied.
    zero(fr.hr.sobolev_pair(u,d['N'],0),'The test force has zero direct kinetic work')
    forced_defect=2*fr.hr.sobolev_pair(d['N'],csr.tangent(u,d['N']),-3)
    require(csr.enclosure(forced_defect)[0]>0,'The exact forcing defect remains despite zero energy work')
    rec={name:str(s.expand(d[name])) for name in ['V','Y','T','nonlinear','viscous','zeta','L','Mprime']}
    rec.update(input_modes=len(fr.modes(u)),full_source_modes=len(fr.modes(d['N'])),
        full_source_pressure_modes=len(d['pressure']),full_source_tangent_modes=len(fr.modes(d['Nt'])),
        actual_second_jet_modes=d['second_modes'],actual_second_pressure_modes=d['second_pressure_modes'],
        complete_reaction_gap_lower=str(csr.enclosure(reaction_gap)[0]),
        complete_reaction_gap='T_N-zeta-3L>57000',
        source_bank_rate='Vprime/2>63000',
        corrected_full_rate_lower=str(csr.enclosure(corrected_lower)[0]),
        corrected_full_rate='Qprime>59000',
        all_viscosities_analytic='at16nu(W-N(W)),Qprime>59000nu^3 and original Jprime<-3900nu^3',
        inherited_whole_forecast_Rc_floor='Rcprime>250',
        inherited_joint_rate='(Rc+M)prime<-3900',
        inherited_proof='caloric_reserve_growth and caloric_stock_obstructions: the complete all-mode/all-age certificate at exactly16(W-N(W)),nu1',
        inherited_whole_forecast_replayed_in_this_checker=False,
        new_full_rate_is_analytic_consumer_of_prior_certificate=True,
        source_pointwise_absorption_refuted=True,correction_universally_monotone=False,
        finite_original_allowance_refuted=False,original_joint_candidate_refuted=False,
        actual_unforced_local_history=True,closed_Galerkin_evolution=False,
        zero_energy_work_force_defect_retained=str(s.expand(forced_defect)))
    return rec


def critical_bound_and_scaling():
    M,S,nu,R,V=s.symbols('M S nu R V',nonnegative=True);nu=s.symbols('nu',positive=True)
    cap=R+M+S**6*M*M/(2*nu**2)
    zero(cap-(R+M+(S**3*M)**2/(2*nu**2)),'Critical Sobolev initial source cap')
    u=cal.cube();d=source_balance(u,s.Rational(1));lam=2
    doubled=[{tuple(lam*j for j in k):lam*z for k,z in row.items()} for row in u]
    dd=source_balance(doubled,s.Rational(1))
    zero(dd['V']-lam**3*d['V'],'Normalized periodic source-bank critical scaling')
    for name in ['Y','T','zeta','L']:
        zero(dd[name]-lam**5*d[name],'Complete doubled physical rate scaling')
    vis=s.Rational(3,2);dv=source_balance(fr.scale(vis,u),vis)
    for name,power in [('V',4),('Y',4),('T',5),('zeta',4),('L',2),('Mprime',3),('Vprime',5)]:
        zero(dv[name]-vis**power*d[name],'Full amplitude-viscosity scaling retains the actual tangent')
    return dict(source_norm='V=||Lambda^(-3/2)N(u)||2^2',
        initial_bound='V<=S_D^6 M^2',
        initial_corrected_cap='Q0<=Rc0+M0+S_D^6 M0^2/(2nu^2)',
        nonnegative=True,both_R3_and_mean_zero_periodic_analytic=True,
        extra_R3_moment_or_Poincare_assumed=False,
        original_data_only_initial_cap=True,
        physical_doubling_V_power=3,physical_doubling_rate_power=5,
        whole_space_parabolic_V_power=0,whole_space_parabolic_rate_power=2,
        viscosity_amplitude_scaling_checked=True,
        corrected_law='Qprime+3nu L+zeta/nu=I_c+T_N/nu^2',
        positive_Y_cancelled=True,remaining_regeneration_paid=False,
        forced_source_defect='extra DN[F]; Rc and temporal-square forcing terms also retained',
        averaged_equation_defect='F_eff=N_avg-N, not an actual unforced NS history',
        active_candidate_replaced=False)


def contract_equivalence():
    R0,M0,KJ,credit,slack,c=s.symbols('R0 M0 KJ credit slack c',nonnegative=True)
    J0=R0+M0;B=J0+KJ;Q0=J0+credit
    # The source cap supplies credit=V0/(2nu^2)<=c M0^2.
    KQ=KJ+c*B**2-credit
    zero(Q0+KQ-(B+c*B**2),'Original-to-corrected contract conversion')
    nonnegative=KQ.subs(credit,c*M0**2-slack)
    zero(nonnegative-(KJ+slack+c*(R0+KJ)*(2*M0+R0+KJ)),
         'The converted original allowance is nonnegative')
    reverse_K=s.symbols('KQ',nonnegative=True)+credit
    zero(J0+reverse_K-(Q0+s.symbols('KQ',nonnegative=True)),
         'Corrected-to-original contract conversion')
    vis,Y,T,zeta,I=s.symbols('vis Y T zeta I',real=True)
    old=I+(Y-zeta)/vis;new=I+T/vis**2-zeta/vis
    zero(new-old-(-2*vis*Y+2*T)/(2*vis**2),
         'The changed running bill is exactly the terminal source-potential increment')
    return dict(original_contract='J(S)+delta nu integral L<=J0+K_J on EVERY same-datum prefix',
        corrected_contract='Q(S)+delta nu integral L<=Q0+K_Q on EVERY same-datum prefix',
        original_to_corrected='K_Q=K_J+c(J0+K_J)^2-V0/(2nu^2)>=0,c=S_D^6/(2nu^2)',
        corrected_to_original='K_J=K_Q+V0/(2nu^2)>=0',
        running_bill_difference='(V(S)-V0)/(2nu^2)',
        same_original_data_quantifiers_retained=True,same_delta=True,
        zero_dissipative_margin_case_included=True,
        terminal_potential_retained=True,credit_reset_allowed=False,
        existence_of_either_contract_proved=False,
        corrected_contract_strictly_easier_claimed=False,
        full_original_data_payment='OPEN')


def main():
    print(json.dumps(dict(finite_age=finite_age_law(),reciprocal=reciprocal_test(),
        initial=critical_bound_and_scaling(),contracts=contract_equivalence(),
        scope=dict(analytic_PDE_identities=True,exact_full_Fourier_algebra=True,
            inherited_all_age_forecast_certificate_reused=True,
            new_Lean_declarations=0,new_axioms=0,new_kernel_proof=False,
            numerical_NS_histories=0,original_joint_Rc_plus_M_preserved=True,
            arbitrary_data_R3_T3_payment='OPEN',NS_regularity_refuted=False)),indent=2,sort_keys=True))


if __name__=='__main__':main()
