#!/usr/bin/env python3
"""Original resources pay coarse receivers in complete fine phase work.

The physical reserve retains the full departure and shared phases. A new
analytic all-prefix price pays the exact receiver change before the bill
uses the fine field. Actual original coupled histories have positive
coarse receiver work and a negative first genuinely fine return. Complete
history remains open. No new Lean PDE certificate or NS evolution producer.
"""
import argparse,json
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import sympy as sym
import physical_phase_parent_payment as incoming

j=incoming.incoming
f,c,rc,heat,old,p=incoming.f,incoming.c,incoming.rc,incoming.heat,incoming.old,incoming.p
add,scale,require=incoming.add,incoming.scale,incoming.require
ROOT=Path(__file__).resolve().parent
INPUT_PIN='393a63aaf0acf4bec657ebf5d82a24ea3b64747a0fa28b0dd21569a6eb06c0b4'
ALPHA=Q(1,8)
EPSILON=Q(1,256)
ZERO=[{},{},{}]


def inputs():
    path=ROOT/'physical_phase_parent_payment_results.json'
    require(c.digest(path)==INPUT_PIN,'PCR1: the accepted full physical parent-source contract is retained')
    row=json.loads(path.read_text())
    require(c.digest(ROOT/'physical_phase_parent_payment.py')==row['source_sha256'],
            'PCR1: the original bank and full nonlinear receiver retain their source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'PCR1: every incoming complete physical source remains pinned')
    incoming.inputs()
    return row


def fine(r,cutoff):return add(r,scale(-1,incoming.low.low(r,cutoff)))


def intrinsic(v,cutoff):return fine(p.departure(rc.bilinear(v,v)),cutoff)


def cubic(w):return [f.mul(f.dot(w,w),z) for z in w]


def phase_gradient(w):return scale(4,add(cubic(w),scale(-1,cubic(j.even(w))),scale(-1,cubic(j.odd(w)))))


def pressure(w):
    pr=old.pressure(w);g=cubic(w)
    direct=-4*heat.vector_pair(g,f.grad(pr))
    scalar=4*heat.scalar_pair(pr,f.add(*(f.diff(g[i],i) for i in range(3))))
    require(not(direct-scalar),'PCR2: fine physical pressure retains its complete gradient and divergence pairing')
    return direct


def exact_receivers():
    seed=f.fixture();born=rc.bilinear(seed,seed);rows=[]
    for sign,cutoff in ((1,1),(-1,1),(1,2),(1,0)):
        r=p.departure(add(seed,scale(Q(sign,19),born)))
        v=fine(r,cutoff);eta=intrinsic(v,cutoff)
        for w in (r,v,eta):c.physical(w)
        diff=add(phase_gradient(r),scale(-1,phase_gradient(v)))
        projected=fine(p.departure(rc.project(diff)),cutoff)
        T=f.tensor(v,v)
        gradient=sum((heat.scalar_pair(f.diff(projected[i],k),T[i][k])
                      for i in range(3) for k in range(3)),f.ZERO)
        actual=j.phase_derivative(r,eta)-j.phase_derivative(v,eta)
        require(not(actual-gradient),
                'PCR2: coarse receiver work equals the full projected gradient tensor price')
        Jr=pressure(v)-ALPHA*j.phase_derivative(r,eta)
        Jv=pressure(v)-ALPHA*j.phase_derivative(v,eta)
        require(not(Jr-Jv+ALPHA*actual),
                'PCR2: the observer change preserves complete pressure and signed fine nonlinear work')
        if cutoff==0:require(not actual,'PCR2: no coarse receiver cost is invented at cutoff zero')
        rows.append(dict(parent_phase=sign,cutoff=cutoff,
                         coarse_receiver_DM=str(j.real(actual)),
                         full_receiver_bill=str(j.real(Jr)),fine_receiver_bill=str(j.real(Jv)),
                         source_modes=len(set().union(*(set(x) for x in eta))),
                         scope='Complete operator states, not asserted as later original coupled seams.'))
    return rows


def scalar_prices():
    alpha=sym.Rational(1,8);eps=sym.Rational(1,256)
    nu,B,L,F,G,Z=sym.symbols('nu B L F G Z',positive=True)
    C1=(96*alpha)**2/(8*eps*nu)
    k=C1*B**2+120*alpha*L+2*nu
    b=C1*B**6+(64*alpha)**2*B**4*G/(4*nu)+64*alpha*B**4*sym.sqrt(G)
    b+=(264*alpha)**2*L**2*B**4/(4*nu)+144*alpha*L*B**4
    split=(C1*(B**2*F+B**6)+nu*F+(64*alpha)**2*B**4*G/(4*nu)
           +64*alpha*B**4*sym.sqrt(G)+120*alpha*L*F
           +nu*F+(264*alpha)**2*L**2*B**4/(4*nu)+144*alpha*L*B**4)
    require(sym.expand(split-k*F-b)==0,'PCR3: every receiver-difference term has an explicit growth or bank price')
    x,a,d=sym.symbols('x a d',real=True)
    require(sym.expand(4*d*(d*x*x-a*x)+a*a-(2*d*x-a)**2)==0,
            'PCR3: all quadratic absorptions retain their exact Young defect')
    r=sym.Matrix(sym.symbols('r0:3'));v=sym.Matrix(sym.symbols('v0:3'));coarse=r-v
    eye=sym.eye(3)
    D=lambda z:(z.dot(z))*eye+2*z*z.T
    require(all(sym.expand(x)==0 for x in D(r)-D(v)
                -(2*r.dot(coarse)-coarse.dot(coarse))*eye
                -2*(r*coarse.T+coarse*r.T-coarse*coarse.T)),
            'PCR3: the complete cubic Jacobian difference retains every coarse receiver slot')
    E,B0,L0,H=sym.symbols('E B0 L0 H',positive=True)
    KR=C1*B0**2/(2*nu)+120*alpha*L0/nu+2*nu*H
    BR=C1*B0**6/(6*nu)+(64*alpha)**2*B0**4*E/(2*nu**2)
    BR+=32*alpha*B0**4*sym.sqrt(E)/nu
    BR+=(264*alpha)**2*L0**2*B0**4/(24*nu**2)+144*alpha*L0*B0**4/(5*nu)
    capped=(C1*B0**6/(6*nu)+(64*alpha)**2*B0**4/(4*nu)*(2*E/nu)
            +64*alpha*sym.sqrt(B0**8/(8*nu)*(2*E/nu))
            +(264*alpha)**2*L0**2*B0**4/(4*nu)/(6*nu)
            +144*alpha*L0*B0**4/(5*nu))
    require(sym.simplify(capped-BR)==0,'PCR4: all additive history costs have one finite original cap')
    Dr,De,Do=sym.symbols('Dr De Do',nonnegative=True)
    Drem=5*Dr/128+13*(De+Do)/128
    DR=Drem-eps*(Dr+De+Do)
    require(sym.expand(DR-9*Dr/256-25*(De+Do)/256)==0
            and sym.expand(DR-sym.Rational(9,10)*Drem)==(De+Do)/160,
            'PCR4: the complete receiver price leaves at least nine tenths of incoming diffusion')
    return dict(alpha=str(ALPHA),epsilon=str(EPSILON),
        complete_gradient_bound='48B sqrt(Z)+32B^2 sqrt(G)+60L sqrt(F)+72LB^2',
        tensor_bound='||v tensor v||2<=2(sqrt(F)+B^2)',
        C1='(96alpha)^2/(8epsilon nu)',growth=str(k),additive=str(b),
        original_coarse_bounds='B<=B0 exp(-nu t),L<=L0 exp(-nu t); B0=2sqrt(n_K E0),L0=sqrt(3)K B0',
        original_kinetic_cap='integral G<=2E0/nu',original_growth_cap=str(KR),
        original_additive_cap=str(BR),retained_diffusion='9D_r/256+25(D_e+D_o)/256 >=(9/10)Drem',
        trust='Universal spatial inequalities and actual-prefix resource caps are analytic; exact scalar checks are not a Lean PDE certificate.')


def original_jets(data,nu,independent=False):
    if independent:
        derivatives,_=heat.se.sp.cy.velocity_time_jets(data,nu,3)
        u=[scale(Q(1,factorial(n)),w) for n,w in enumerate(derivatives)]
    else:u=old.coefficient_jets(data,nu,3)
    a=[scale((-nu)**n/Q(factorial(n)),data) for n in range(4)]
    r=[p.departure(add(x,scale(-1,y))) for x,y in zip(u,a)]
    require(not any(r[0]) and not any(r[1]) and not any(j.odd(r[2])),
            'PCR5: actual original departure begins as an even degree-two field')
    require(not any(fine(r[2],1)) and not any(j.even(fine(r[3],1))),
            'PCR5: the complete fine departure begins as an odd degree-three field at cutoff one')
    return r


def original_fine_return():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    data=add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),scale(C,old.original(0,0,1)))
    r=original_jets(data,nu);v3=fine(r[3],1);eta6=intrinsic(v3,1)
    DM=j.phase_derivative(add(r[2],j.odd(r[3])),eta6)
    expected=-Q(1208227,372471644160)*A**6*B**6*C**6
    require(not(DM-expected),'PCR5: actual full receiver creates a positive degree-thirteen fine-source bill')
    require(not j.phase_derivative(v3,eta6),
            'PCR5: the entire earlier bill belongs to the priced coarse receiver difference')
    P=pressure(v3)
    expectedP=-A**6*B**6*C**6*(3382591*A**2+2623880*B**2+4907549*C**2)/Q(40226937569280)
    require(not(P-expectedP),'PCR5: every independent amplitude has a strictly negative first genuinely fine pressure return')
    show=lambda x:str(sym.factor(ring.to_sympy(ring.convert(x))))
    rows=[]
    for amps,viscosity in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),
                           ((1,3,2),Q(2,7)),((2,-1,3),Q(2,7))]:
        rr=original_jets(old.original(*amps),viscosity,True)
        vv=fine(rr[3],1);eta=intrinsic(vv,1)
        delta=j.real(j.phase_derivative(add(rr[2],j.odd(rr[3])),eta))
        current=j.real(pressure(vv));AA,BB,CC=map(Q,amps)
        require(delta==-Q(1208227,372471644160)*AA**6*BB**6*CC**6
                and current==-AA**6*BB**6*CC**6*(3382591*AA**2+2623880*BB**2+4907549*CC**2)/40226937569280,
                'PCR6: independent complete original NS derivatives verify both signed returns')
        require(not j.phase_derivative(vv,eta),'PCR6: independent physical fine receivers retain the phase delay')
        rows.append(dict(amplitudes=list(amps),nu=str(viscosity),coarse_receiver_bill=str(-ALPHA*delta),
                         genuinely_fine_pressure=str(current)))
    return dict(cutoff=1,full_receiver_degree13=str(show(-ALPHA*DM)),
        genuinely_fine_bill_degree15=str(show(P)),fine_source_modes=len(set().union(*(set(x) for x in eta6))),
        source_delay='v=t^3 v3_odd+O(t^4); eta_h=t^6 eta6_odd+O(t^7); even(v)=O(t^4), so DM[v;eta_h]=O(t^17).',
        local_actual_law='Jv=P(v)-DM[v;eta_h]/8=negative_degree15*t^15+O(t^16) on the actual original history, for all finite ABC nonzero and nu>0.',
        independent_original_NS_histories=rows,
        physical_scope='Full actual local unforced NS transfers use original Sobolev remainder bounds. The negative onset cannot be restarted at later seams or pay a prescribed longer horizon.')


def contract():
    return dict(actual_state='Same complete original heat parent, generated q, full departure r and fine v=(I-Q_K)r. Fine v is not an autonomous NS solution.',
        exact_observer_change='Jr-Jv=-[DM[r;eta_h]-DM[v;eta_h]]/8, eta_h=(I-Q_K)R N(v,v)',
        one_original_bank='R_R(0)=B_R,R_R_prime=-b_R; R_R>=0 before EVERY available same-datum prefix.',
        carried_weight='psi=exp(-(32/29)integral k_R),omega=psi zeta',
        original_capital='B_C+R_P(0)+B_a+B_l+B_R. Each original allowance assigned once, never refreshed at seams.',
        full_observer='W_R=psi W+R_R >=29omega||r||4^4/32',
        all_prefix_balance='W_R_prime+omega[9D_r/256+25(D_e+D_o)/256]<=omega Jv',
        complete_remaining_bill='Jv=P(v)-DM[v;eta_h]/8; complete fine pressure and projected transport remain.',
        open_history='ONE original finite Rv>=0 and fixed0<=theta<1 must pay EVERY same-datum prefix: integral omega Jv<=Rv+theta integral omega retained_diffusion.',
        conditional_moment_bound='(32/29)exp[(32/29)(K_C+K_parent+K_R)](B_C+R_P(0)+B_a+B_l+B_R+Rv)',
        scope='Analytic all-prefix coarse-receiver absorption, not complete family payment. Full fine history, exact Lean norm alignment, changing scales and R3 remain open; earlier K16 cost persists.')


def main(args):
    row=inputs();operators=exact_receivers();prices=scalar_prices()
    print('Complete coarse receiver sources and original scalar prices checked',flush=True)
    onset=original_fine_return()
    deps=dict(row['dependencies_sha256'])
    for name in ('physical_phase_parent_payment.py','physical_phase_parent_payment_results.json'):
        deps[name]=c.digest(ROOT/name)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(deps.items())),complete_operator_fixtures=operators,
        analytic_original_prices=prices,actual_original_coupled_return=onset,
        analytic_complete_prefix_consumer=contract(),coarse_receiver_history_absorbed_analytic=True,
        complete_original_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,whole_space_transfer_established=False,new_Lean_PDE_certificate=False)
    target=Path(__file__).with_name('physical_coarse_receiver_payment_results.json')
    payload=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'PCR7: fresh exact complete receiver and original resource replay matches every receipt byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(deps),
        full_receiver_return='positive degree13',genuinely_fine_return='negative degree15',
        original_NS_histories=4,complete_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
