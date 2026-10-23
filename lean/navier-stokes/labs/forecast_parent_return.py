#!/usr/bin/env python3
"""An actual generated parent acts on the entire G stock before direct work.

On the normalized mean-zero period-2pi torus, nu1, put
 Lambda=(-Delta)^.5, B_a b=Pi((a.grad)b), N(u)=-B_u u,
 G=M+(1/2)integral C_u(exp[-s(-Delta+B_u)]u),
 M=||Lambda^.5u||2^2, C_a(b,c)=-2<Lambda b,B_a c>.
For P retaining ALL third-coordinate line harmonics, w=(I-P)u has
 w_t=Delta w+N(w)+f_int, f_int=(I-P)N(u)-N(w).
At Pu=0 this ACTUAL internal force is -PN(w), even though its direct
kinetic/critical work and the parent's current gradient vanish.

For a single-shell W, |k|=kappa, PW=0, A=-PN(W), the exact ALL-AGE
first heat coefficient T(W)=integral C_W(H_sW,H_sW) has
 DT(W)[A]=2 sum_q (kappa-|q|)/(kappa^2+|q|^2)|PN(W)hat(q)|^2.
The advector is frozen W, not heat evolved. Both receiver positions and
the full pressure remain. The norm is of the TOTAL source, retaining
interference; independently assigned parent powers cannot replace it.

A convergent full-operator Neumann estimate makes this a whole-G result.
With X=L2_age homogeneous-H1, ||K_b||X<=||b||inf for the projected heat
solver, r=epsilon U<1, F0>=sqrt(E(W)/2),Y0>=sqrt(E(A)/2),
 F=F0/(1-r), dF=F-F0, Y=(Y0+epsilon V F)/(1-r),dY=Y-Y0,
 Err=2V dF(F+F0)+2U[dY(F+F0)+dF(Y+Y0)],
 |DG(epsilon W)[epsilon^2 A]-epsilon^4 DT(W)[A]/2|<=epsilon^4 Err/2.
This bounds every forecast age and every generated mode, not a truncated
linear model or a coefficient-only inference. The PDE consequences are
analytic with exact finite checks; they are NOT Lean-certified.

Use the three real cosine waves
 ((K,1,1),(0,1,-1)),((-K,-1,1),(1,0,K)),((1,K,1),(K,-1,0)), K>=2.
They have genuine3D dependence, common radius sqrt(K^2+2), PW=0,
 PN(W)=(-1,K,0)sin(2z), pressure coefficient at(0,0,2)=K/2.
The uniform coefficient is (K^2+1)(sqrt(K^2+2)-2)/(K^2+6)>0.
At K2, epsilon1/16384, U5,V3,F02,Y03/2,
 DT=sqrt6/2-1 in(1/5,1/4), Err<1/10. Thus
 epsilon^4/20<DG(epsilon W)[f_int]<7epsilon^4/40.
Actual CREATION of that parent has the opposite, depleting contribution.
No sign of the TOTAL Gprime is inferred; diffusion and all other terms stay.

A stronger phase test defeats the bare extension "a lower-frequency
parent always depletes": three paired carriers K=2,5,20 have amplitudes
alpha=(1,sigma,-sigma),sigma=+1 or-1, with waves
 ((K,0,1),(0,1,0)),((-K,0,1),(alpha/K,0,alpha)).
Add cos(y+2z)e1 for genuine3D dependence. Both fields have identical
modal energies and PN(W)=e2 sin(2z), with ALL input frequencies above2.
Their response coefficients d2+sigma(d5-d20) have opposite signs,
 dK=(sqrt(K^2+1)-2)/(K^2+5).
At epsilon1/65536 the same full-operator remainder bound certifies
 DG(w)[f_int]>epsilon^4/32 for sigma+,
 DG(w)[f_int]<-epsilon^4/100 for sigma-.
Thus actual creation of the SAME parent can deplete or increase the
forecast stock, depending on hidden phases. On both examples the COMPLETE
nonlinear DG(u)[N(u)] is positive, whereas the complete ACTUAL Gprime is
negative: the explicit viscosity bound pays these small-amplitude bursts.
The all-data mechanism is not supplied by this perturbative certificate.
No all-data sign follows
from coarseness alone. Current full-datum reserves remain possible.

This refutes an interface price based ONLY on C||grad(Pu)||inf G(w),
including its zero-allowance time-integrated version. The existing original
observer-memory bank, diffusion payments and finite original allowances
are not refuted. Exact joint correction G(u)-G(w) cancels the birth term;
no sign or separate bound for that correction is asserted. The shell
condition is immediately lost under actual NS. Arbitrary-data R3/T3
continuation, repeated returns and changing geometry remain OPEN.
"""
import json

import sympy as s
import frozen_transport_reserve as fr
import signed_forecast_gramian as g
from cyclic_pressure_history import velocity_time_jets


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,(label,value))


def fields(K):
    return fr.h.waves([((K,1,1),(0,1,-1),True),((-K,-1,1),(1,0,K),True),
                       ((1,K,1),(K,-1,0),True)])


def parent(v):
    # This is the entire coordinate line, not one output selected after testing.
    return [{k:a for k,a in z.items() if k[0]==k[1]==0} for z in v]


def heat_C(a,b,c):
    """Exact integral C_a(H_s b,H_s c), including ALL canonical pressure.

    Heating the advector too would produce the wrong denominator and a
    different functional. Only the two receiver heat ages are integrated.
    """
    out={}
    for q in fr.modes(b):
        qq=sum(x*x for x in q);bq=fr.coef(b,q)
        require(qq>0,'mean-zero tested receivers')
        for k in fr.modes(c):
            p=tuple(q[j]-k[j] for j in range(3));av=fr.coef(a,p);cv=fr.coef(c,k)
            adv=sum((k[j]*av[j] for j in range(3)),fr.f.ZERO)
            if not adv:continue
            div=sum((q[j]*cv[j] for j in range(3)),fr.f.ZERO)/qq
            rhs=[fr.f.II*adv*(cv[j]-q[j]*div) for j in range(3)]
            real=sum(s.Rational(z.x*t.x+z.y*t.y) for z,t in zip(bq,rhs))
            outer,root=g.squarefree(qq)
            out[root]=out.get(root,0)-2*outer*real/(qq+sum(x*x for x in k))
    return {k:s.factor(z) for k,z in out.items() if z}


def expression(profile):return s.expand(sum(z*s.sqrt(k) for k,z in profile.items()))


def derivative_profile(w,a):
    positions=[heat_C(a,w,w),heat_C(w,a,w),heat_C(w,w,a)]
    return positions,g.profile_add(*positions)


def shell_fixture(K):
    w=fields(K);N,P=fr.c.nonlinear(w);observed=parent(N);a=fr.scale(-1,observed)
    radius2=K*K+2;kappa=s.sqrt(radius2)
    require({sum(x*x for x in k) for k in fr.modes(w)}=={radius2},'literal common input shell')
    require(s.Matrix(list(fr.modes(w))).rank()==3,'genuine3D field, not a triangular 2D3C example')
    require(not any(parent(w)),'observed parent initially empty')
    fr.f.equal(fr.f.trace(fr.f.jac(w)),{},'full physical input divergence')
    expected=fr.h.waves([((0,0,2),(-1,K,0),False)])
    fr.equal(observed,expected,'ACTUAL nonlinear line source including every parent and pressure')
    require(P.get((0,0,2),fr.f.ZERO)==fr.f.QQ_I.convert(s.Rational(K,2)),
            'longitudinal raw acceleration is removed by the retained canonical pressure')
    Ea=g.pair(a,a);E=g.pair(w,w)
    require(E==radius2 and Ea==s.Rational(K*K+1,2),'full energy and selected-source energy')
    for power in [0,1]:
        zero(fr.hr.sobolev_pair(w,a,power),'zero direct work despite future costate response')
    zero(fr.hr.sobolev_pair(fr.f.curl(w),a,0),'zero direct helicity work')
    positions,profile=derivative_profile(w,a)
    zero(expression(positions[0]),'all-age advector position vanishes by shell skewness')
    predicted=2*(kappa-2)*Ea/(radius2+4)
    zero(expression(profile)-predicted,'entire lower-shell parent response law')
    require(g.enclosure(profile)[0]>0,'strict positive complete heat coefficient')
    zero(expression(heat_C(w,w,w)),'the shell state has zero scalar first heat coefficient')
    if K==2:
        require(len(fr.modes(N))==10 and len(P)==12,'all original nonlinear outputs and pressure')
        zero(expression(positions[1])+1,'one retained receiver contributes -1')
        zero(expression(positions[2])-s.sqrt(6)/2,'the OTHER receiver contributes sqrt6/2')
        tangent=fr.add(fr.lap(w),N)
        fr.equal(parent(tangent),observed,'actual physical parent starts growing from zero')
        remainder_tangent=fr.add(tangent,fr.scale(-1,parent(tangent)))
        internal=fr.add(remainder_tangent,fr.scale(-1,fr.add(fr.lap(w),N)))
        fr.equal(internal,a,'actual remainder source is exactly -PN, without an external control')
        jets,pressures=velocity_time_jets(w,s.Integer(1),2)
        require(any(parent(jets[1])),'nonzero actual parent birth is retained')
        require(any(sum(x*x for x in k)!=radius2 for k in fr.modes(jets[1])),
                'the actual tangent immediately LEAVES the shell; no iterative shell hypothesis')
        dilate=lambda z,A:[{tuple(2*x for x in k):A*c for k,c in row.items()} for row in z]
        w2=dilate(w,2);N2,P2=fr.c.nonlinear(w2);a2=fr.scale(-1,parent(N2))
        fr.equal(N2,dilate(N,8),'full physical source under u=2v(2x,4t)')
        _,profile2=derivative_profile(w2,a2)
        zero(expression(profile2)-32*expression(profile),'complete source response keeps physical doubling')
        require(P2,'pressure has not disappeared under physical rescaling')
    return dict(K=K,input_modes=len(fr.modes(w)),full_source_modes=len(fr.modes(N)),
                full_pressure_modes=len(P),input_radius=str(kappa),E=str(E),selected_source_E=str(Ea),
                all_three_positions=list(map(expression,positions)),coefficient=expression(profile),
                profile=profile,parent_initially_zero=True,actual_internal_source=a)


def neumann_error(epsilon,U,V,F0,Y0):
    r=epsilon*U;require(0<r<s.Rational(1,2),'the FULL projected operator lies in a convergent ball')
    F=F0/(1-r);dF=F-F0;Y=(Y0+epsilon*V*F)/(1-r);dY=Y-Y0
    err=2*V*dF*(F+F0)+2*U*(dY*(F+F0)+dF*(Y+Y0))
    require(err>=0,'all coefficient and both receiver error positions retained')
    return err


def full_sign(row):
    w=fields(2);a=row['actual_internal_source']
    # Squared coefficient triangle bounds verify the pointwise constants.
    component=lambda v:[sum(s.Rational(abs(z.x)+abs(z.y)) for z in q.values()) for q in v]
    require(sum(z*z for z in component(w))<25 and sum(z*z for z in component(a))<9,
            'actual U<5,V<3, independent of a computed semigroup')
    require(g.pair(w,w)/2<4 and g.pair(a,a)/2<s.Rational(9,4),'exact heat-energy norm caps')
    epsilon=s.Rational(1,16384)
    err=neumann_error(epsilon,s.Integer(5),s.Integer(3),s.Integer(2),s.Rational(3,2))
    require(err==s.Rational(289807083780,4394021207939) and err<s.Rational(1,10),
            'explicit ALL-AGE and ALL-MODE remainder certificate')
    lo,hi=g.enclosure(row['profile'])
    require(s.Rational(1,5)<lo<hi<s.Rational(1,4),'integer-square coefficient enclosure')
    require((lo-err)/2>s.Rational(1,20) and (hi+err)/2<s.Rational(7,40),
            'true complete DG force contribution has a strict sign')
    return dict(epsilon=str(epsilon),Neumann_r=str(5*epsilon),error=str(err),
                positive_interface_response='epsilon^4/20<DG(w)[f_int]<7epsilon^4/40',
                actual_parent_creation_response='DG(u)[PN(u)]<-epsilon^4/20',
                all_forecast_ages_and_modes_charged=True,Taylor_coefficient_alone_used=False,
                actual_complete_Gprime_sign_inferred=False,parent_direct_energy_and_critical_work='0',
                current_parent_gradient='0',zero_allowance_q_only_price_refuted=True,
                original_observer_memory_price_refuted=False,diffusion_or_original_allowance_refuted=False)


def uniform_family(K,row):
    # Coarse closed bounds certify the same effect for an UNBOUNDED family.
    U=s.Integer(2*(K+1));V=s.Integer(K+1);F0=s.Integer(K+1);Y0=s.Rational(K+1,2)
    C=44*U*V*F0**2+24*U**2*F0*Y0
    require(C==136*(K+1)**4,'uniform bilinear-output error coefficient')
    epsilon=s.Rational(K-1,4352*(K+1)**4)
    err=neumann_error(epsilon,U,V,F0,Y0)
    require(err<=C*epsilon==s.Rational(K-1,32),'uniform whole-operator error, not just a formal coefficient')
    require(g.enclosure(row['profile'])[0]>s.Rational(K-1,8),'strict uniform lower-shell response')
    require((g.enclosure(row['profile'])[0]-err)/2>s.Rational(K-1,32),
            'whole-G returned-parent sign for each prescribed member')
    return dict(K=K,epsilon=str(epsilon),response_lower='epsilon^4*(K-1)/32',
                selected_source_energy=str(row['selected_source_E']),source_modes=row['full_source_modes'])



def phase_field(sigma):
    waves=[]
    for K,alpha in [(2,s.Integer(1)),(5,s.Integer(sigma)),(20,s.Integer(-sigma))]:
        waves.extend([((K,0,1),(0,1,0),True),((-K,0,1),(alpha/K,0,alpha),True)])
    waves.append(((0,1,2),(1,0,0),True))
    return fr.h.waves(waves)


def phase_twins():
    rows=[];states=[];sources=[];energy_spectra=[]
    epsilon=s.Rational(1,65536)
    err=neumann_error(epsilon,s.Integer(5),s.Integer(1),s.Rational(3,2),s.Rational(1,2))
    require(err==s.Rational(2061392614155,562821114232582) and err<s.Rational(1,200),
            'same exact all-age error certificate for BOTH phase choices')
    for sigma in [1,-1]:
        w=phase_field(sigma);N,P=fr.c.nonlinear(w);observed=parent(N);a=fr.scale(-1,observed)
        require(not any(parent(w)),'same zero observed parent')
        fr.equal(observed,fr.h.waves([((0,0,2),(0,1,0),False)]),
                 'identical actual initial parent force, including every source channel')
        require((len(fr.modes(w)),len(fr.modes(N)),len(P))==(14,62,36),
                'all full3D input, complete source and canonical pressure modes')
        require(s.Matrix(list(fr.modes(w))).rank()==3,'both actual fields have genuine3D spatial dependence')
        require(all(sum(x*x for x in k)>4 for k in fr.modes(w)),
                'EVERY input frequency lies above the generated parent')
        component=[sum(s.Rational(abs(z.x)+abs(z.y)) for z in row.values()) for row in w]
        require(sum(z*z for z in component)<25 and g.pair(w,w)/2<s.Rational(9,4),
                'same U5,F0=3/2 bounds, not fitted to a semigroup computation')
        require(g.pair(a,a)==s.Rational(1,2),'same exact force and heat-sensitivity norm')
        zero(g.pair(w,w)-s.Rational(2917,800),'equal original full kinetic energy')
        zero(fr.hr.sobolev_pair(w,a),'zero direct critical force work')
        zero(g.pair(w,a),'zero direct kinetic force work')
        zero(fr.hr.sobolev_pair(w,N),'same zero initial critical Euler production')
        zero(g.pair(w,N),'physical energy cancellation with full source and pressure')
        Nscaled,Pscaled=fr.c.nonlinear(fr.scale(epsilon,w))
        fr.equal(Nscaled,fr.scale(epsilon**2,N),'actual prescribed amplitude has the full quadratic source')
        fr.f.equal(Pscaled,fr.f.scale(epsilon**2,P),'actual full pressure has the same physical quadratic scaling')
        positions,profile=derivative_profile(w,a)
        d=lambda K:(s.sqrt(K*K+1)-2)/(K*K+5)
        predicted=d(2)+sigma*(d(5)-d(20))
        zero(expression(profile)-predicted,'joint signed cancellation, not independent source powers')
        zero(expression(positions[0]),'the frozen-advector position is retained before proving zero')
        lo,hi=g.enclosure(profile)
        if sigma==1:
            require(lo>s.Rational(2,25) and (lo-err)/2>s.Rational(1,32),
                    'strict POSITIVE whole-G internal-source response')
            signed='DG(w)[f_int]>epsilon^4/32'
        else:
            require(hi<-s.Rational(3,100) and (hi+err)/2<-s.Rational(1,100),
                    'strict NEGATIVE whole-G internal-source response')
            signed='DG(w)[f_int]<-epsilon^4/100'
        # Retain the entire nonlinear source rather than selecting its sign.
        positionsN,profileN=derivative_profile(w,N)
        loN,hiN=g.enclosure(profileN)
        componentsN=[sum(s.Rational(abs(z.x)+abs(z.y)) for z in row.values()) for row in N]
        require(sum(z*z for z in componentsN)<66**2 and g.pair(N,N)/2<12**2,
                'full current N has explicit pressure-inclusive sensitivity norm bounds')
        errN=neumann_error(epsilon,s.Integer(5),s.Integer(66),s.Rational(3,2),s.Integer(12))
        require(s.Rational(3,10)<loN<hiN<s.Rational(1,3) and errN<s.Rational(3,20),
                'the ENTIRE nonlinear G response is positive in BOTH phase choices')
        require((loN-errN)/2>s.Rational(1,16) and (hiN+errN)/2<s.Rational(1,4),
                'epsilon^4/16<DG(u)[N(u)]<epsilon^4/4')
        heat=fr.lap(w);heat_profile=derivative_profile(w,heat)[1]
        require(not heat_profile,'all three heat-direction primitive positions cancel by actual even parity')
        heat_components=[sum(s.Rational(abs(z.x)+abs(z.y)) for z in row.values()) for row in heat]
        require(sum(z*z for z in heat_components)<1000**2 and g.pair(heat,heat)/2<500**2,
                'full viscous direction caps before combining it with nonlinear production')
        # Apply the same all-age lemma to A_total=Delta W/epsilon+N(W),
        # including its NONZERO direct quadratic derivative -2 epsilon^2 L.
        errTotal=neumann_error(epsilon,s.Integer(5),1000/epsilon+66,
                               s.Rational(3,2),500/epsilon+12)
        require(epsilon**2*(s.Rational(1,3)+errTotal)/2<1 and g.pair(w,w)>1,
                'actual complete Gprime<-epsilon^2 L(W), since L(W)>1')
        # A cubic finite-difference identity independently checks all three
        # places of the infinite HEAT primitive, with exact age denominators.
        trial={t:expression(heat_C(z,z,z)) for t in [-2,-1,1,2]
               for z in [fr.add(w,fr.scale(t,a))]}
        zero((8*(trial[1]-trial[-1])-(trial[2]-trial[-2]))/12-expression(profile),
             'independent exact cubic-polarization derivative')
        energy_spectra.append({k:g.pair([{k:z.get(k,fr.f.ZERO)} for z in w],
                                       [{k:z.get(k,fr.f.ZERO)} for z in w]) for k in fr.modes(w)})
        states.append(w);sources.append(observed)
        rows.append(dict(sigma=sigma,E='2917/800',full_source_modes=62,pressure_modes=36,
                         all_three_positions=list(map(str,map(expression,positions))),
                         coefficient=str(expression(profile)),whole_G_source_response=signed,
                         entire_nonlinear_response='epsilon^4/16<DG(u)[N(u)]<epsilon^4/4',
                         actual_complete_Gprime='Gprime<-epsilon^2 L(W)',
                         full_nonlinear_coefficient_interval=[str(s.floor(loN*1000)/1000),str(s.ceiling(hiN*1000)/1000)]))
    require(energy_spectra[0]==energy_spectra[1],'identical energy at EVERY signed input mode, hence all scalar Sobolev moments')
    fr.equal(sources[0],sources[1],'same actual parent birth, not merely equal source norms')
    require(states[0]!=states[1],'the full phases were NOT identified or discarded')
    return dict(epsilon=str(epsilon),error=str(err),same_entire_input_energy_spectrum=True,
                same_current_observed_field=True,same_actual_parent_birth=True,
                all_inputs_above_parent=True,opposite_complete_stock_responses=True,
                same_full_initial_datum_claimed=False,same_future_forcing_claimed=False,
                all_data_payment_refuted=False,cases=rows)


def calculus_identities():
    K=s.symbols('K',integer=True,positive=True)
    zero(s.Matrix([[K,1,1],[-K,-1,1],[1,K,1]]).det()-2*(1-K*K),
         'unbounded genuinely3D input directions')
    zero(16*(K*K+2)-(K+7)**2-(15*(K-2)**2+46*(K-2)+15),
         'positive square gap for sqrt(K^2+2)-2>(K-1)/4, K>=2')
    zero((K*K+1)/(K*K+6)-s.Rational(1,2)-(K*K-4)/(2*(K*K+6)),
         'uniform source prefactor is at least one half, K>=2')
    x,y,z=s.symbols('Gprime_u Gprime_w interface_prime',real=True)
    zero((x-y)+y-x,'exact joint correction restores the full same-state stock')
    return dict(actual_remainder='w_t=Delta w+N(w)+(I-P)N(u)-N(w)',
                all_age_shell_law='DT(W)[-PN(W)]=2sum(kappa-|q|)|PNhat(q)|^2/(kappa^2+|q|^2)',
                no_independent_parent_average=True,joint_correction='G(u)-G(u-Pu)',
                joint_correction_sign_proved=False,joint_correction_separate_original_price=False,
                uniform_law_requires_current_shell=True,actual_shell_preserved=False,
                arbitrary_data_history_paid=False,new_Lean_certification=False)


def main():
    rows=[shell_fixture(K) for K in [2,3,4]]
    signs=full_sign(rows[0]);uniform=[uniform_family(r['K'],r) for r in rows]
    readable=[{k:([str(z) for z in v] if k=='all_three_positions' else str(v) if isinstance(v,s.Basic) else v)
               for k,v in r.items() if k not in ['profile','actual_internal_source']} for r in rows]
    print(json.dumps(dict(shell_fixtures=readable,full_forecast_certificate=signs,uniform_family=uniform,
        phase_twins=phase_twins(),identities=calculus_identities(),scope=dict(physical_flow='actual unforced periodic NS, genuine3D initial datum',
        infinite_forecast='full projected Oseen operator with explicit convergent remainder',
        evidence='analytic PDE and semigroup theorem, exact finite arithmetic; not a kernel certificate',
        new_Lean_declarations=0,new_axioms=0,actual_NS_blowup=False,new_R3_counterexample=False,
        arbitrary_data_R3_T3_regularity='OPEN',observer_bank_invalidated=False)),indent=2,sort_keys=True))


if __name__=='__main__':main()
