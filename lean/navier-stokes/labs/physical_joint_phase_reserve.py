#!/usr/bin/env python3
"""A joint phase correction for the complete physical pressure history.

The correction preserves a sufficient departure moment and accounts exactly
for its heat release. Complete original NS recurrences give a favorable
local coupled-family bill. An actual invariant odd-velocity class shows why
this does not give a universal instantaneous diffusion price. The complete
original-data history payment remains open. PDE transfers are analytic;
these exact operator checks are not new Lean PDE certificates.
"""
import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import sympy as sym
import caloric_planar_phase_activation as incoming

f,c,rc,heat,old,p=(incoming.f,incoming.c,incoming.rc,incoming.heat,
                  incoming.old,incoming.p)
add,scale,require=incoming.add,incoming.scale,incoming.require
even,odd=incoming.even,incoming.odd
ROOT=Path(__file__).resolve().parent
INPUT_PIN='f70e4cebec3161910f581d8a3b6945a5ab7330203ec250ac987615600e35c993'
ALPHA=Q(1,8)


def inputs():
    path=ROOT/'caloric_planar_phase_activation_results.json'
    require(c.digest(path)==INPUT_PIN,'JPR1: the accepted physical phase contract is unchanged')
    row=json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_planar_phase_activation.py')==row['source_sha256'],
            'JPR1: the actual evolving-parent calculation retains its source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'JPR1: every incoming mathematical source and receipt is pinned')
    incoming.inputs()
    return row


def real(z):return incoming.real(f.QQ_I.convert(z))


def fourth(w):
    square=f.dot(w,w)
    return heat.scalar_pair(square,square)


def fourth_derivative(w,z):
    return 4*heat.vector_pair([f.mul(f.dot(w,w),x) for x in w],z)


def phase_cross(e,o):
    return 2*heat.scalar_pair(f.dot(e,e),f.dot(o,o))+4*heat.scalar_pair(f.dot(e,o),f.dot(e,o))


def phase_derivative(w,z):
    e,o,ze,zo=even(w),odd(w),even(z),odd(z)
    direct=4*(heat.scalar_pair(f.dot(e,ze),f.dot(o,o))
              +heat.scalar_pair(f.dot(e,e),f.dot(o,zo)))
    direct+=8*heat.scalar_pair(f.dot(e,o),f.add(f.dot(ze,o),f.dot(e,zo)))
    require(not(direct-fourth_derivative(w,z)
                +fourth_derivative(e,ze)+fourth_derivative(o,zo)),
            'JPR2: the complete joint phase derivative agrees with full moment reconstruction')
    return direct


def diffusion(w):
    value=-fourth_derivative(w,[f.lap(z) for z in w])
    square=f.dot(w,w)
    G=heat.scalar_pair(f.dot(f.grad(square),f.grad(square)),{f.ORIGIN:f.QQ_I.one})
    grad_square=f.add(*(f.mul(f.diff(z,j),f.diff(z,j)) for z in w for j in range(3)))
    W=heat.scalar_pair(square,grad_square)
    require(not(value-2*G-4*W),
            'JPR2: integration by parts reconstructs the complete physical fourth-moment diffusion')
    return value


def joint_operators():
    _,v,s=incoming.fields()
    o=scale(-Q(1,2),[f.diff(z,0) for z in v])
    so=scale(-Q(1,2),[f.diff(z,0) for z in s])
    a=old.original(2,3,5)
    q=add(v,s,o,so);u=add(a,q);r=p.departure(q)
    require(not any(odd(a)),'JPR2: the original coupled heat parent is even')
    z=p.departure(rc.bilinear(u,u))
    nu=Q(2,7)
    rt=add(scale(nu,[f.lap(x) for x in r]),z)
    qt=add(old.rhs(u,nu),scale(-nu,[f.lap(x) for x in a]))
    rc.equal_vectors(rt,p.departure(qt),
                     'JPR2: the correction follows the actual complete original-heat tangent')
    rows=[]
    for w in (r,even(r),odd(r),add(v,s,o)):
        c.physical(w)
        e,o=even(w),odd(w)
        F,M=fourth(w),phase_cross(e,o)
        require(not(F-fourth(e)-fourth(o)-M),
                'JPR2: the full fourth moment retains the joint phase interaction')
        require(real(M)>=0 and 4*real(M)<=3*real(F),
                'JPR2: each complete fixture obeys the joint coercivity inequality')
        lap=[f.lap(x) for x in w]
        release=phase_derivative(w,lap)
        require(not(release+diffusion(w)-diffusion(e)-diffusion(o)),
                'JPR2: the complete heat release equals the three physical diffusion terms')
        require(all(real(diffusion(x))>=0 for x in (w,e,o)),
                'JPR2: every retained physical diffusion is nonnegative')
        phase_derivative(w,z)
        rows.append(dict(fourth=str(real(F)),phase_cross=str(real(M)),
                         heat_release_per_nu=str(real(release))))
    return dict(complete_joint_fixtures=rows,
                actual_nonlinear_tangent='R N(u), with u=heat(original u0)+q',
                fixture_scope='Complete operator states, not asserted as reached coupled-family seams.')


def scalar_consumer():
    x,y,z=sym.symbols('x y z',real=True)
    require(sym.expand(3*(x*x+y*y)-(2*x*y+4*z*z)
                       -3*(x-y)**2-4*(x*y-z*z))==0,
            'JPR3: pointwise Cauchy gives M<=3F/4 after parity integration')
    alpha=sym.Rational(1,8);coercive=1-3*alpha/4;gamma=(3*alpha/4)/coercive
    require(coercive==sym.Rational(29,32) and gamma==sym.Rational(3,29),
            'JPR3: the correction has a fixed coercivity and originally bounded extra discount')
    beta,k,M,F,Dr,De,Do,Pv,Z=sym.symbols('beta k M F Dr De Do Pv Z')
    S=sym.symbols('S')
    S_prime=beta*(Pv-3*Dr/16)
    M_prime=-Dr+De+Do+Z
    S_alpha_prime=sym.expand(S_prime-alpha*beta*(M_prime-k*M))
    residual=sym.expand(S_alpha_prime+beta*(Dr/16+(De+Do)/8)
                        -beta*(Pv-Z/8)-alpha*beta*k*M)
    require(residual==0,'JPR3: the corrected physical balance retains every nonlinear and heat defect')
    require(sym.expand(gamma*coercive-3*alpha/4)==0,
            'JPR3: coercivity absorbs the discount-growth term without new initial capital')
    require(1+gamma==sym.Rational(32,29) and 1/coercive==sym.Rational(32,29),
            'JPR3: the original discount cap and full-moment continuation constants agree')
    return dict(alpha=str(ALPHA),coercivity=str(coercive),extra_discount=str(gamma),
        joint_stock='M=2 integral |e|^2|o|^2+4 integral(e dot o)^2; e=even(r), o=odd(r)',
        reconstruction='F(r)=F(e)+F(o)+M; 0<=M<=3F(r)/4',
        heat_release='DM[r;nu Delta r]=-D_r+D_e+D_o',
        corrected_reserve='Sigma=rho(S_phys-beta_C M/8), rho=exp(-(3/29) integral k_C)',
        complete_weight='xi=rho beta_C=exp(-(32/29) integral k_C)',
        full_moment_control='Sigma>=(29/32)xi||r||4^4',
        initial_capital='B_C+R_P(0), because the actual original departure r(0)=0',
        retained_diffusion='D_r/16+(D_e+D_o)/8',
        complete_bill='B_phase=P(v)-DM[r;R N(u)]/8',
        all_prefix_balance='Sigma_prime+xi[D_r/16+(D_e+D_o)/8]<=xi B_phase',
        open_payment='ONE original finite R_phase>=0 and fixed theta_phase<1 pay EVERY same-datum prefix: integral xi B_phase<=R_phase+theta_phase integral xi[D_r/16+(D_e+D_o)/8].',
        conditional_continuation_bound='||r(T)||4^4<=(32/29)exp((32/29)K_C)[B_C+R_P(0)+R_phase]',
        trust='The universal balance and actual-prefix implication are analytic; scalar replay is not a Lean PDE certificate.')


def local_phase_pair():
    _,v,s=incoming.fields();rows=[]
    for sign in (1,-1):
        u=add(v,scale(sign,s));z=p.departure(rc.bilinear(u,u))
        require(not any(even(z)),'JPR4: the complete initial response is odd')
        J=sum(incoming.cp.profile(v,z)[1].values(),Q(0))
        m=real(phase_cross(v,z))
        slope=J-2*ALPHA*m
        require(m>0 and slope<0,
                'JPR4: the joint correction depletes both actual evolving-parent pressure slopes')
        require(not phase_derivative(v,z),
                'JPR4: the joint stock starts from zero but its derivative has the quadratic birth delay')
        rows.append(dict(parent_sign=sign,pressure_slope=str(J),
                         joint_phase_birth=str(m),corrected_bill_slope=str(slope)))
    return dict(histories=rows,
        actual_history='u_sigma(0)=L(v0+sigma s0), with the complete prior three-dimensional data and all L,nu>0.',
        local_law='M(Ru_sigma(t))=L^6 m_sigma t^2+O(t^3); B_phase=L^6[J_sigma-m_sigma/4]t+O(t^2)<0 locally.',
        retained_physics='Both evolving planar parents, full pressure and positive viscosity are retained. Heat release is O(t^2) here.',
        scope='Actual full-velocity zero-reference local histories, not reached original-heat departures or repeated-renewal prices.')


def coupled_birth():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    initial=add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),
                scale(C,old.original(0,0,1)))
    u=old.coefficient_jets(initial,nu,3)
    a=[scale((-nu)**n/Q(factorial(n)),initial) for n in range(4)]
    r=[p.departure(add(x,scale(-1,y))) for x,y in zip(u,a)]
    require(not any(r[0]) and not any(r[1]) and not any(odd(r[2])),
            'JPR5: the actual original departure begins in the even phase at degree two')
    r3o=odd(r[3]);require(any(r3o),'JPR5: the complete next original source creates odd departure')
    for n in (1,2):
        eta=add(scale(n+1,r[n+1]),scale(-nu,[f.lap(x) for x in r[n]]))
        expected=p.departure(add(*(rc.bilinear(u[j],u[n-j]) for j in range(n+1))))
        rc.equal_vectors(eta,expected,
                         'JPR5: complete original NS parents reconstruct each leading nonlinear tangent')
    m=phase_cross(r[2],r3o)
    expected=A**4*B**4*C**4*(1249*A**2+613*B**2+1306*C**2)/Q(13436928)
    require(not(m-expected),
            'JPR5: one strictly positive joint birth law retains every independent amplitude')
    w=add(r[2],r3o);z=add(scale(2,r[2]),scale(3,r3o))
    require(not(phase_derivative(w,z)-10*m),
            'JPR5: the complete first nonlinear phase derivative has coefficient ten times the joint birth')
    show=lambda x:str(sym.factor(ring.to_sympy(ring.convert(x))))
    numeric=[]
    for amps,v in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),
                   ((1,3,2),Q(2,7)),((2,-1,3),Q(2,7)),((0,2,3),Q(1,5))]:
        data=old.original(*amps)
        derivatives,_=heat.se.sp.cy.velocity_time_jets(data,v,3)
        uu=[scale(Q(1,factorial(n)),row) for n,row in enumerate(derivatives)]
        aa=[scale(Q((-v)**n,factorial(n)),data) for n in range(4)]
        rr=[p.departure(add(x,scale(-1,y))) for x,y in zip(uu,aa)]
        for n in range(4):
            for field in (uu[n],aa[n],rr[n]):c.physical(field)
        value=real(phase_cross(rr[2],odd(rr[3])))
        A0,B0,C0=map(Q,amps)
        target=A0**4*B0**4*C0**4*(1249*A0*A0+613*B0*B0+1306*C0*C0)/13436928
        require(value==target,
                'JPR6: five independent complete NS recurrences verify the joint physical coefficient')
        for n in (1,2):
            eta=add(scale(n+1,rr[n+1]),scale(-v,[f.lap(x) for x in rr[n]]))
            expected_eta=p.departure(add(*(rc.bilinear(uu[j],uu[n-j]) for j in range(n+1))))
            rc.equal_vectors(eta,expected_eta,
                             'JPR6: independent histories retain every leading original parent source')
        numeric.append(dict(amplitudes=list(amps),nu=str(v),joint_birth=str(value),
                            corrected_bill_leading_coefficient=str(-Q(5,4)*value)))
    return dict(joint_birth=show(m),joint_birth_degree=10,
        complete_nonlinear_phase_variation_degree=9,complete_nonlinear_phase_variation=show(10*m),
        corrected_bill_leading_coefficient=show(-Q(5,4)*m),
        complete_original_NS_depth=3,independent_histories=numeric,
        heat_order='DM[r;nu Delta r]=O(t^10); the full nonlinear derivative starts at t^9.',
        pressure_order='The accepted complete P(r) starts at t^13. For every fixed K, v=O(t^2), so P(v)=O(t^10), which is enough here.',
        physical_local_transfer='Original smooth local NS estimates control Taylor remainders. For each finite ABC nonzero, nu>0 and originally fixed K,H, B_phase=-(5/4)m t^9+O(t^10)<0 on one original short interval.',
        local_payment='The weighted B_phase integral is nonpositive on every prefix of that original short interval, with R_phase=0 and theta_phase=0.',
        degenerate_scope='The leading coefficient is zero if ABC=0. No later sign is inferred from this zero alone.',
        scope='An analytic original coupled-family local payment, not payment of the prescribed longer history or permission to reset capital.')


def invariant_odd_obstruction():
    w=odd(incoming.low.spatial_cover(incoming.cp.triad(),2))
    extra=scale(-Q(1,600),[f.diff(z,0) for z in c.cosine_vector((6,0,0),(0,1,0))])
    w=scale(-1,add(w,extra))
    def sine(k,polar):
        j=next(j for j,n in enumerate(k) if n)
        return scale(-Q(1,k[j]),[f.diff(z,j) for z in c.cosine_vector(k,polar)])
    explicit=add(scale(Q(4,3),sine((2,0,2),(1,2,-1))),
                 scale(Q(2,5),sine((0,2,2),(2,1,-1))),
                 scale(-Q(2,7),sine((2,2,4),(1,1,-1))),
                 scale(-Q(1,100),sine((6,0,0),(0,1,0))))
    rc.equal_vectors(w,explicit,'JPR7: the complete real sine formula reconstructs the actual odd datum')
    c.physical(w)
    require(not any(even(w)),'JPR7: the full three-dimensional velocity is odd')
    require(sym.Matrix([(2,0,2),(0,2,2),(6,0,0)]).det()==-24,
            'JPR7: the actual odd datum has three-dimensional Fourier support')
    require(not any(p.planar(w)) and not any(incoming.low.low(w,1)),
            'JPR7: the initial full velocity is the complete high departure observer')
    N=rc.bilinear(w,w)
    require(not any(even(N)) and any(N),
            'JPR7: the complete unforced nonlinearity preserves the odd sector and creates modes')
    for nu in (Q(1,7),Q(2,3)):
        require(not any(even(old.rhs(w,nu))),
                'JPR7: positive viscosity retains the actual invariant odd sector')
    require(not phase_cross(even(w),odd(w)) and not phase_derivative(w,N),
            'JPR7: this entire joint cross correction vanishes on the invariant odd sector')
    pressure=sum(incoming.cp.profile(w).values(),Q(0));D=real(diffusion(w))
    direct=real(-4*heat.vector_pair([f.mul(f.dot(w,w),z) for z in w],f.grad(old.pressure(w))))
    require(pressure==direct,'JPR7: independent physical and heat-profile pressure forms agree')
    require(pressure==Q(53696354,136434375)>0 and D>0,
            'JPR7: an exact smooth odd unforced datum has positive complete physical pressure')
    z0=p.departure(N);c.physical(z0)
    require(not any(even(z0)) and not any(incoming.low.low(z0,1)),
            'JPR7: the first actual original-heat departure remains in the high odd sector')
    i0=sum(incoming.cp.profile(z0).values(),Q(0));d0=real(diffusion(z0))
    require(i0==Q(8037199213838747281529584833269438,
                  320230271408046187711050604248046875)>0
            and d0==Q(1171893744040800114812,619328922802734375)>0,
            'JPR7: the actual original-heat departure has positive first pressure and retained diffusion')
    for nu in (Q(1,7),Q(2,3)):
        jets,_=heat.se.sp.cy.velocity_time_jets(w,nu,1)
        first=p.departure(add(jets[1],scale(-nu,[f.lap(x) for x in w])))
        rc.equal_vectors(first,z0,
                         'JPR7: independent full NS jets identify the actual original departure source')
    return dict(pressure=str(pressure),diffusion_per_nu=str(D),
        joint_correction='0',complete_nonlinear_phase_derivative='0',source_nonzero=True,
        actual_NS_invariant_odd_class_analytic=True,
        scaling='For full-velocity zero reference and u0=Lw, B_phase(0)=L^5 P(w)>0, whereas retained diffusion is (3/16)nu L^4 D(w).',
        rejected_claim='For every fixed theta<1, sufficiently large finite L refutes B_phase<=theta retained_diffusion with zero original allowance. This holds for every correction coefficient alpha because M and DM vanish.',
        retained_goal='A finite nonzero original-data allowance and complete signed history payment remain possible and OPEN.',
        actual_original_heat_pressure_birth=str(i0),actual_departure_diffusion_birth_per_nu=str(d0),
        original_departure_invariance='Odd initial u0 gives odd heat(u0), q=u-heat(u0) and r=Rq on the actual local NS history. Therefore M(r) and its complete variation remain identically zero.',
        actual_original_departure_law='For u0=Lw, r(t)=L^2 t R N(w)+O(t^2), P(r)=L^10 i0 t^5+O(t^6)>0 locally, and D_r=nu L^8 d0 t^4+O(t^5). The fixed K=1 observation has v=r on the preserved even-frequency lattice.',
        actual_reached_instantaneous_obstruction='Use tau=L t and epsilon=nu/L. Common original local Sobolev bounds for 0<epsilon<=1 give P(r_epsilon)>=i0 tau^5/2 and D_r_epsilon/epsilon<=2d0 tau^4 at one fixed small tau0. The actual bill-to-retained-diffusion ratio is at least 4L i0 tau0/(3nu d0), and exceeds every fixed theta<1 at sufficiently large finite L.',
        weighted_scope='This refutes instantaneous fractional diffusion payment on actual original-heat departures and permanent corrected-bill depletion for general data. It does not refute the weighted all-prefix price with a finite original allowance or establish a coupled-family seam.',
        scope='Actual smooth local unforced initial states and original-heat departures. Not asserted as reached states of the independent coupled family or as blowup solutions.')


def main(args):
    row=inputs()
    operators=joint_operators();consumer=scalar_consumer();pair=local_phase_pair()
    histories=coupled_birth();obstruction=invariant_odd_obstruction()
    dependencies=dict(row['dependencies_sha256'])
    for name in ('caloric_planar_phase_activation.py','caloric_planar_phase_activation_results.json'):
        dependencies[name]=c.digest(ROOT/name)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),complete_joint_operators=operators,
        analytic_all_prefix_consumer=consumer,actual_local_phase_pair=pair,
        actual_original_coupled_onset=histories,invariant_odd_obstruction=obstruction,
        local_coupled_phase_payment_analytic=True,complete_original_history_paid=False,
        complete_independent_family_paid=False,arbitrary_history_paid=False,
        whole_space_transfer_established=False,new_Lean_PDE_certificate=False)
    target=Path(__file__).with_name('physical_joint_phase_reserve_results.json')
    payload=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'JPR8: fresh complete physical phase replay agrees byte for byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        independent_original_NS_histories=len(histories['independent_histories']),
        coercivity=consumer['coercivity'],local_coupled_phase_payment_analytic=True,
        invariant_odd_instantaneous_price_refuted=True,complete_original_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
