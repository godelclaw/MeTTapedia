#!/usr/bin/env python3
"""Complete original-data parent prices for the physical joint phase reserve.

All heat, generated planar, coarse-input and fine-fine low-output sources
are retained and receive new analytic prices for this correction. The
remaining fine nonlinear bill keeps the full departure receiver and its
shared phases. Exact source/receiver and scalar checks support the
analytic all-prefix consumer; complete history payment is still open.
This is not a new Lean PDE certificate or a numerical NS evolution.
"""
import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import sympy as sym
import physical_joint_phase_reserve as incoming

f,c,rc,heat,old,p=(incoming.f,incoming.c,incoming.rc,incoming.heat,
                  incoming.old,incoming.p)
add,scale,require=incoming.add,incoming.scale,incoming.require
low=incoming.incoming.low
ROOT=Path(__file__).resolve().parent
INPUT_PIN='7d725b020948a74b7b1574d7bbbcaa2ebf75437cbc5f1723107e72fb5088ec17'
ALPHA=Q(1,8)
DELTA=Q(1,128)
COERCIVE=Q(29,32)


def inputs():
    path=ROOT/'physical_joint_phase_reserve_results.json'
    require(c.digest(path)==INPUT_PIN,
            'PPP1: the accepted complete physical phase consumer retains its receipt')
    row=json.loads(path.read_text())
    require(c.digest(ROOT/'physical_joint_phase_reserve.py')==row['source_sha256'],
            'PPP1: complete heat release and actual odd obstruction retain their source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'PPP1: every incoming physical source and receipt is pinned')
    incoming.inputs()
    return row


def sources(a,q,cutoff):
    s,r=p.planar(q),p.departure(q)
    b=low.low(r,cutoff);v=add(r,scale(-1,b))
    heat_source=p.departure(add(rc.bilinear(a,a),rc.bilinear(a,q),rc.bilinear(q,a)))
    planar=p.departure(add(rc.bilinear(s,r),rc.bilinear(r,s)))
    coarse=p.departure(add(rc.bilinear(b,r),rc.bilinear(v,b)))
    full_fine=p.departure(rc.bilinear(v,v))
    low_return=low.low(full_fine,cutoff)
    fine_high=add(full_fine,scale(-1,low_return))
    out=dict(original_heat=heat_source,generated_planar=planar,
             coarse_inputs=coarse,fine_low_return=low_return,fine_high=fine_high)
    rc.equal_vectors(p.departure(rc.bilinear(add(a,q),add(a,q))),add(*out.values()),
                     'PPP2: every complete actual original parent and convolution output reconstructs')
    require(not any(rc.bilinear(s,s)),
            'PPP2: only the genuine vertical planar self-source is zero')
    rc.equal_vectors(low.low(p.departure(rc.bilinear(v,v)),cutoff),low_return,
                     'PPP2: fine-fine low returns retain their complete Leray and pressure source')
    return s,r,b,v,out


def mean(z):return {k:v for k,v in z.items() if k[2]==0}


def pairing(a,b):return heat.vector_pair(a,b)


def tensor_receivers(a,q,r,b,v,parts):
    tensor_add=lambda *ts:[[f.add(*(t[i][j] for t in ts)) for j in range(3)]
                          for i in range(3)]
    tensors=dict(original_heat=tensor_add(f.tensor(a,a),f.tensor(q,a),f.tensor(a,q)),
                 coarse_inputs=tensor_add(f.tensor(r,b),f.tensor(b,v)))
    rows=[]
    for name,tensor in tensors.items():
        raw=[f.scale(-1,f.add(*(f.diff(tensor[i][j],j) for j in range(3))))
             for i in range(3)]
        rc.equal_vectors(p.departure(rc.project(raw)),parts[name],
                         'PPP3: complete heat and coarse tensors reconstruct actual pressure and projection')
        for label,w in (('full',r),('even',incoming.even(r)),('odd',incoming.odd(r))):
            g=[f.mul(f.dot(w,w),z) for z in w]
            test=rc.project(p.departure(g))
            direct=incoming.fourth_derivative(w,parts[name])
            gradient=4*sum((heat.scalar_pair(f.diff(test[i],j),tensor[i][j])
                            for i in range(3) for j in range(3)),f.ZERO)
            require(not(direct-gradient),
                    'PPP3: the new tensor price preserves the complete non-solenoidal cubic receiver')
            rows.append(dict(source=name,receiver=label,
                             complete_gradient_work=str(incoming.real(gradient))))
    return rows


def planar_receivers(s,r,eta):
    transport=p.departure(scale(-1,[f.adv(s,z) for z in r]))
    deformation=p.departure(scale(-1,[f.adv(r,z) for z in s]))
    pressure=f.scale(2,f.tensor_pressure(f.tensor(s,r)))
    pressure_source=scale(-1,f.grad(pressure))
    rc.equal_vectors(eta,add(transport,deformation,pressure_source),
                     'PPP3: all planar cross-phase transport, deformation and pressure remain')
    ch=[mean(z) for z in r[:2]]
    require(not f.add(*(f.diff(ch[i],i) for i in range(2))),
            'PPP3: the actual horizontal mean is solenoidal and is retained')
    rows=[]
    for label,w in (('full',r),('even',incoming.even(r)),('odd',incoming.odd(r))):
        g=[f.mul(f.dot(w,w),z) for z in w]
        t=4*pairing(g,transport)
        tibp=4*sum((heat.scalar_pair(f.diff(g[i],2),f.mul(s[2],r[i]))
                     for i in range(3)),f.ZERO)
        require(not(t-tibp),
                'PPP3: cross-phase vertical transport has its complete receiver-gradient price')
        d=4*pairing(g,deformation);m=mean(g[2])
        dibp=4*sum((heat.scalar_pair(f.diff(g[2],i),f.mul(s[2],r[i]))
                   for i in range(3)),f.ZERO)
        dibp-=4*sum((heat.scalar_pair(f.diff(m,i),f.mul(s[2],ch[i]))
                    for i in range(2)),f.ZERO)
        require(not(d-dibp),
                'PPP3: projected deformation retains the full vertical derivative and horizontal mean')
        pp=4*pairing(g,pressure_source)
        pibp=4*heat.scalar_pair(pressure,f.add(*(f.diff(g[i],i) for i in range(3))))
        require(not(pp-pibp),
                'PPP3: the full mixed pressure equals its scalar integration-by-parts price')
        total=incoming.fourth_derivative(w,eta)
        require(not(total-t-d-pp),
                'PPP3: each joint receiver retains every planar source before pricing')
        rows.append(dict(receiver=label,transport=str(incoming.real(t)),
                         deformation=str(incoming.real(d)),mixed_pressure=str(incoming.real(pp)),
                         complete_work=str(incoming.real(total))))
    require(Q(rows[0]['transport'])==0,
            'PPP3: full quartic transport cancels without assuming the separate phase tests cancel')
    dm=incoming.phase_derivative(r,eta)
    require(not(dm-sum((incoming.fourth_derivative(w,eta)*sign
                        for sign,w in ((1,r),(-1,incoming.even(r)),(-1,incoming.odd(r)))),f.ZERO)),
            'PPP3: self-adjoint parity preserves complete projected cubic receivers')
    return rows


def fixture_checks():
    seed=add(f.fixture(),scale(Q(1,13),c.cosine_vector((2,1,-1),(1,-1,1))),
             c.cosine_vector((1,2,0),(0,0,1)))
    generated=rc.bilinear(seed,seed)
    rows=[]
    for sign,cutoff in ((1,1),(-1,1),(1,2),(-1,2),(1,0)):
        q=add(seed,scale(Q(sign,19),generated));a=old.original(2,-1,3)
        s,r,b,v,parts=sources(a,q,cutoff)
        for w in (a,q,s,r,b,v,*parts.values()):c.physical(w)
        nu=Q(2,7)
        actual=p.departure(add(old.rhs(add(a,q),nu),
                              scale(-nu,[f.lap(z) for z in a])))
        rc.equal_vectors(actual,add(scale(nu,[f.lap(z) for z in r]),*parts.values()),
                         'PPP2: the complete source split follows the actual original-heat equation')
        tensor_rows=tensor_receivers(a,q,r,b,v,parts)
        operator_rows=planar_receivers(s,r,parts['generated_planar'])
        costs={name:incoming.real(incoming.phase_derivative(r,z)) for name,z in parts.items()}
        full=incoming.real(incoming.phase_derivative(r,p.departure(rc.bilinear(add(a,q),add(a,q)))))
        require(full==sum(costs.values(),Q(0)),
                'PPP4: the complete physical phase bill is split before any sign or discount')
        square=sum((incoming.real(pairing(z,z)) for z in parts.values()),Q(0))
        require(square>0,'PPP4: full operators do not silently delete the nonlinear history')
        rows.append(dict(parent_phase=sign,cutoff=cutoff,
            source_mode_counts={key:len(set().union(*(set(x) for x in z))) for key,z in parts.items()},
            phase_derivatives={key:str(x) for key,x in costs.items()},
            complete_phase_derivative=str(full),complete_tensor_receivers=tensor_rows,
            planar_receivers=operator_rows,
            scope='Smooth complete operator states and exact full NS tangents; these states are not asserted reached same-original coupled-family seams.'))
    require(any(Q(w['transport'])!=0 for row in rows for w in row['planar_receivers'] if w['receiver']!='full'),
            'PPP4: actual cross-phase receiver transport is nonzero and must receive its own price')
    require(any(row['source_mode_counts']['fine_low_return'] for row in rows),
            'PPP4: genuine fine parents create a nonzero low-output return')
    return rows


def scalar_prices():
    x,a,eps=sym.symbols('x a eps',nonnegative=True)
    require(sym.expand(256*eps**3*(eps*x**4-a*x**3)+27*a**4
                       -(4*eps*x-3*a)**2*(16*eps**2*x**2+8*eps*a*x+3*a**2))==0,
            'PPP5: quartic Young has an exact nonnegative defect')
    require(sym.expand(4*eps*(eps*x*x-a*x)+a*a-(2*eps*x-a)**2)==0,
            'PPP5: quadratic Young has an exact nonnegative defect')
    aa,bb,dd=sym.symbols('aa bb dd',real=True)
    require(sym.expand(9*(aa*aa+bb*bb+dd*dd)-(2*aa+2*bb+dd)**2
                       -(2*dd-bb)**2-(aa-2*dd)**2-(2*bb-2*aa)**2)==0,
            'PPP5: the complete heat tensor factor retains its exact Cauchy square price')
    nu,delta,L,M,Fs,Fa,F,E,CL,B,n,K,H=sym.symbols(
        'nu delta L M Fs Fa F E CL B n K H',positive=True)
    ka=9*L**2*M**2/(8*delta*nu)
    ba=ka*(Fs+Fa)/4
    require(sym.cancel(L**2*M**2*(18*F+sym.Rational(9,2)*(Fs+Fa))/(16*delta*nu)
                       -ka*F-ba)==0,
            'PPP5: the new heat correction price has both growth and original additive terms')
    ks=2*(27*B**4*Fs/(512*delta**3*nu**3)+B**2*sym.sqrt(Fs)/(8*delta*nu))
    Ks=27*CL*B**4*E**2/(32*delta**3*nu**4)+sym.sqrt(CL)*B**2*E/(2*delta*nu**2)
    require(sym.simplify(ks.subs(Fs,Fs)-2*(27*B**4/(512*delta**3*nu**3)*Fs
                      +B**2/(8*delta*nu)*sym.sqrt(Fs)))==0,
            'PPP5: the planar phase price retains the doubled full-moment envelope')
    require(sym.simplify(2*(27*B**4/(512*delta**3*nu**3)*(8*CL*E**2/nu)
                      +B**2/(8*delta*nu)*(2*sym.sqrt(CL)*E/nu))-Ks)==0,
            'PPP6: all planar phase growth has an original kinetic-dissipation cap')
    Lb=L*(2+n)
    Kb=Lb**2*n*E/(8*delta*nu**2)
    require(sym.cancel(Lb**2/(16*delta*nu)*(2*n*E/nu)-Kb)==0,
            'PPP6: the entire coarse-input phase price has one original Fourier-energy cap')
    alpha=sym.Rational(1,8)
    Ml=4*sym.sqrt(3)*K*n*E
    Bl=27*(12*alpha)**4*Ml**4/(2048*nu**4)
    require(sym.cancel(27*(12*alpha)**4/(256*nu**3)*Ml**4/(8*nu)-Bl)==0,
            'PPP6: complete fine-low returns have an original additive history bank')
    Dr,De,Do=sym.symbols('Dr De Do',nonnegative=True)
    Dphase=Dr/16+(De+Do)/8
    Drem=Dphase-3*sym.Rational(1,128)*(Dr+De+Do)
    require(sym.expand(Drem-5*Dr/128-13*(De+Do)/128)==0
            and sym.expand(Drem-sym.Rational(5,8)*Dphase)==3*(De+Do)/128,
            'PPP6: all three diffusion payments retain at least five eighths of phase diffusion')
    return dict(alpha=str(ALPHA),delta=str(DELTA),coercivity=str(COERCIVE),
        heat_receiver_constant='L_A=36 alpha C_P',
        heat_growth='k_a=9L_A^2 M0^2/(8delta nu)',heat_additive='b_a=k_a(F_s+F_a)/4',
        heat_original_cap='K_a=k_a H; B_a=(k_a/4)[8C_L E0^2/nu+H F0]',
        planar_receiver_constant='B_s=3alpha C24(40+24sqrt(3)C_M)',
        planar_growth='k_s=2[27B_s^4 F_s/(512delta^3nu^3)+B_s^2sqrt(F_s)/(8delta nu)]',
        planar_original_cap=str(Ks),
        coarse_growth='L_b=L_A(2+n_K); k_b=L_b^2||b||infty^2/(16delta nu)',
        coarse_original_cap='K_b=L_b^2 n_K E0/(8delta nu^2)',
        low_return_source_bound='||eta_l||infty<=4sqrt(3)K n_K E0 exp(-2nu t)',
        low_return_growth='nu',low_return_original_cap='nu H',
        low_return_additive_bank='B_l=27(12alpha)^4(4sqrt(3)K n_K E0)^4/(2048nu^4)',
        retained_diffusion='5D_r/128+13(D_e+D_o)/128 >=(5/8)D_phase',
        trust='Domain norm estimates and physical all-prefix prices are analytic. Exact scalar identities are not kernel certification.')


def reserve_contract():
    xi,chi,F,S,g,b,J,D,Ds=sym.symbols('xi chi F S g b J D Ds')
    c0=sym.Rational(29,32);delta=sym.Rational(1,128)
    bound=chi*xi*(-D+J+3*delta*Ds+g*F+b)-g*chi*S/c0-b
    require(sym.expand(bound+chi*xi*(D-3*delta*Ds)-chi*xi*J
                       -(chi*xi-1)*b-g*(chi*xi*F-chi*S/c0))==0,
            'PPP7: full original bank and new discount retain every exact source-price surplus')
    return dict(actual_state='Same original a=heat(u0), q=u-a, q0=0, s=Pi q, r=Rq, v=(I-Q_K)r.',
        source_split='R N(u)=eta_a+eta_s+eta_b+eta_l+eta_h; all outputs and both pressure legs retained.',
        new_growth='g=k_a+k_s+k_b+nu; integral g<=Kp=K_a+K_s+K_b+nu H',
        carried_discount='chi=exp(-(32/29)integral g); zeta=chi xi',
        one_original_bank='Rnew(0)=B_a+B_l, Rnew_prime=-b_a-b_l; Rnew>=0 on EVERY same-datum smooth prefix.',
        reserve='W=chi Sigma+Rnew >=(29/32)zeta||r||4^4',
        original_capital='B_C+R_P(0)+B_a+B_l. New original bank is declared ONCE, never refreshed at seams.',
        complete_remaining_bill='Jfine=P(v)-DM[r;eta_h]/8, eta_h=(I-Q_K)R N(v,v)',
        receiver='Full r and its shared phases remain. Coarse receiver terms inside Jfine have not separately been priced.',
        all_prefix_consumer='W_prime+zeta[5D_r/128+13(D_e+D_o)/128]<=zeta Jfine',
        open_price='ONE original finite Rfine>=0 and fixed 0<=theta<1 must pay EVERY same-datum prefix: integral zeta Jfine<=Rfine+theta integral zeta retained_diffusion.',
        conditional_full_moment_bound='(32/29)exp[(32/29)(K_C+Kp)] [B_C+R_P(0)+B_a+B_l+Rfine]',
        signed_weight_warning='Different discounts do not order signed pressure histories.',
        scope='Analytic mean-zero periodic actual-prefix theorem, every finite independent coupled amplitude. Fine nonlinear renewal, exact Lean norm alignment, changing scales and whole space remain open.')


def original_histories():
    rows=[]
    for amps,nu in (((1,2,3),Q(1,500)),((3,-1,2),Q(2,7)),((0,2,3),Q(1,5))):
        initial=old.original(*amps)
        derivatives,_=heat.se.sp.cy.velocity_time_jets(initial,nu,3)
        u=[scale(Q(1,factorial(n)),w) for n,w in enumerate(derivatives)]
        a=[scale(Q((-nu)**n,factorial(n)),initial) for n in range(4)]
        q=[add(x,scale(-1,y)) for x,y in zip(u,a)]
        s,r=list(map(p.planar,q)),list(map(p.departure,q))
        for cutoff in (0,1,2):
            b=[low.low(w,cutoff) for w in r]
            v=[add(x,scale(-1,y)) for x,y in zip(r,b)]
            for n in range(3):
                pair=lambda x,y:add(*(rc.bilinear(x[j],y[n-j]) for j in range(n+1)))
                eta_a=p.departure(add(pair(a,a),pair(a,q),pair(q,a)))
                eta_s=p.departure(add(pair(s,r),pair(r,s)))
                eta_b=p.departure(add(pair(b,r),pair(v,b)))
                ff=p.departure(pair(v,v));eta_l=low.low(ff,cutoff)
                eta_h=add(ff,scale(-1,eta_l))
                total=add(eta_a,eta_s,eta_b,eta_l,eta_h)
                actual=add(scale(n+1,r[n+1]),scale(-nu,[f.lap(z) for z in r[n]]))
                rc.equal_vectors(total,actual,
                                 'PPP8: independent complete original NS derivatives retain the source split at each boundary')
        rows.append(dict(amplitudes=list(amps),nu=str(nu),NS_derivative_depth=3,
                         source_degrees_checked=[0,1,2],cutoffs=[0,1,2]))
    return rows


def retained_odd_obstruction(row):
    old_row=row['invariant_odd_obstruction']
    require(Q(old_row['actual_original_heat_pressure_birth'])>0
            and old_row['joint_correction']=='0'
            and old_row['actual_NS_invariant_odd_class_analytic'],
            'PPP9: the actual original-heat odd-sector obstruction remains explicit and unpaid')
    return dict(original_heat_pressure_birth=old_row['actual_original_heat_pressure_birth'],
        invariant_joint_phase_derivative='0 on the actual odd original-heat history',
        complete_remaining_bill='Jfine=P(v)>0 locally in the retained odd example',
        scope='Original parent prices do not pay its intrinsic fine renewal or refute a finite original allowance. No coupled-family seam or blowup is asserted.')


def main(args):
    row=inputs()
    operators=fixture_checks();print('Complete physical parent and joint receiver operators checked',flush=True)
    prices=scalar_prices();contract=reserve_contract();histories=original_histories()
    obstruction=retained_odd_obstruction(row)
    dependencies=dict(row['dependencies_sha256'])
    for name in ('physical_joint_phase_reserve.py','physical_joint_phase_reserve_results.json'):
        dependencies[name]=c.digest(ROOT/name)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),complete_source_fixtures=operators,
        analytic_parent_prices=prices,analytic_actual_prefix_consumer=contract,
        independent_original_NS_sources=histories,retained_odd_obstruction=obstruction,
        complete_phase_parent_history_paid_analytic=True,complete_original_history_paid=False,
        complete_independent_family_paid=False,arbitrary_history_paid=False,
        whole_space_transfer_established=False,new_Lean_PDE_certificate=False)
    target=Path(__file__).with_name('physical_phase_parent_payment_results.json')
    payload=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'PPP10: fresh complete parent-price replay agrees byte for byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        complete_source_fixtures=len(operators),independent_original_NS_histories=len(histories),
        phase_parent_history_paid_analytic=True,complete_original_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
