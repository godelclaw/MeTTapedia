#!/usr/bin/env python3
"""One original heat parent and the complete generated-fluid history.

All explicit parent transport, deformation, mixed pressure and parent
self-source have one original-integrable growth price. The actual generated
fluid starts at zero and retains every nonlinear mode; its joint intrinsic
work and current-budget value variation still require a signed payment.
Physical PDE, stochastic, Bellman and continuation estimates are analytic.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import mixed_intrinsic_payment as accepted

f, c, rc, cc, heat, old = accepted.f, accepted.c, accepted.rc, accepted.cc, accepted.heat, accepted.old
current, add, scale, require = accepted.current, accepted.add, accepted.scale, accepted.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'b543343884333390e949af4f6249514863eb119b726415e934cb527403d29e78'
ZERO = [{}, {}, {}]


def inputs():
    path = ROOT/'mixed_intrinsic_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'HPH1: the complete accepted mixed-receiver receipt is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'mixed_intrinsic_payment.py') == row['source_sha256'],
            'HPH1: the accepted complete source retains its exact bytes')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'HPH1: every incoming complete mathematical source is pinned')
    accepted.inputs()


def explicit_sources(a, q):
    transport = scale(-1, [f.adv(a, row) for row in q])
    deformation = scale(-1, [f.adv(q, row) for row in a])
    crossp = f.tensor_pressure(accepted.tensor_add(f.tensor(a, q), f.tensor(q, a)))
    pressure = scale(-1, f.grad(crossp))
    born = rc.bilinear(a, a)
    raw = [f.adv(q, row) for row in a]
    rc.equal_vectors(pressure, scale(2, c.longitudinal(raw)),
            'HPH2: actual incompressibility retains the entire mixed-pressure Helmholtz identity')
    u = add(a, q)
    rc.equal_vectors(rc.bilinear(u, u), add(transport, rc.bilinear(q, q), deformation, pressure, born),
            'HPH2: full unforced nonlinearity reconstructs all generated and parent modes')
    f.equal(old.pressure(u), f.add(old.pressure(a), old.pressure(q), crossp),
            'HPH2: the canonical total pressure retains both parents and their full covariance')
    return dict(transport=transport, deformation=deformation, pressure=pressure, born=born)


def physical_fixture(a, q, nu):
    for w in (a, q, add(a, q)):
        c.physical(w)
    z = explicit_sources(a, q)
    tangent = add(old.rhs(add(a, q), nu), scale(-nu, [f.lap(v) for v in a]))
    reconstructed = add(scale(nu, [f.lap(v) for v in q]), z['transport'],
        rc.bilinear(q, q), z['deformation'], z['pressure'], z['born'])
    rc.equal_vectors(tangent, reconstructed,
            'HPH2: subtracting the actual heat parent keeps the full unforced positive-viscosity tangent')
    b, _ = heat.observer_fields(q)
    comm = current.d.pressure_commutator(a, f.tensor(q, q))
    work = heat.bh.rational(heat.vector_pair(heat.observer_gradient(q), z['transport']))
    require(work == heat.bh.rational(6*heat.scalar_pair(b, comm)),
            'HPH3: complete passive stock transport is the pressure commutator, not a discarded source')
    W1, Fq, Fa = c.wiener_upper(a, True), current.d.fourth_moment(q), current.d.fourth_moment(a)
    require(work*work <= 108*W1*W1*Fq*Fq,
            'HPH3: the full transport observer has its domain-fixed strain price')
    raw_deformation = [f.adv(q, row) for row in a]
    raw_born = [f.adv(a, row) for row in a]
    require(current.d.fourth_moment(raw_deformation) <= W1**4*Fq
            and current.d.fourth_moment(raw_born) <= W1**4*Fa,
            'HPH3: both complete products precede their fixed L4 pressure multipliers')
    return dict(nu=str(nu),heat_parent_modes=cc.mode_count(a),generated_modes=cc.mode_count(q),
        source_modes={name:cc.mode_count(w) for name,w in z.items()},
        full_generated_tangent_modes=cc.mode_count(tangent),pressure_transport_work=str(work),
        explicit_parent_self_work=str(heat.bh.rational(heat.vector_pair(heat.observer_gradient(q),z['born']))),
        scope='Full admissible operator fixtures, not a claim that these states are later seams of the original coupled history. All actual-original histories below are reconstructed separately.')


def stock_and_bank():
    x,y,Xi,spent,Cg = sym.symbols('x y Xi spent Cg',nonnegative=True)
    require(sym.expand(3*x**4+y**4-4*x**3*y-(x-y)**2*(3*x*x+2*x*y+y*y)) == 0,
            'HPH4: the original heat amplitude pays every parent-self source with an exact nonnegative Young remainder')
    c0 = 6*sym.sqrt(3)
    a = 4+12*Cg
    k0,slope = 4*c0+sym.Rational(640,3)*a, sym.Rational(128,3)*a*c0
    primitive = k0*spent+slope*(Xi*spent-spent*spent/2)
    cap = k0*Xi+slope*Xi*Xi/2
    require(sym.simplify(sym.diff(primitive,spent)-(k0+slope*(Xi-spent))) == 0
            and sym.expand(cap-primitive-(Xi-spent)*(k0+slope*(Xi-spent)/2)) == 0,
            'HPH4: one original finite growth primitive retains the actual spent strain and remaining budget')
    L,nu,H = sym.symbols('L nu H',positive=True)
    family_bank = L*(1-sym.exp(-nu*H))/nu
    require(sym.simplify(sym.diff(family_bank,H)-L*sym.exp(-nu*H)) == 0,
            'HPH4: the original coupled heat strain is integrated exactly for every amplitude')
    kappa,F = sym.symbols('kappa F',nonnegative=True)
    require(sym.expand(4*(F/4+kappa)-(F+kappa)-3*kappa)==0,
            'HPH4: all explicit sources charge one original shifted stock without consuming diffusion')
    return dict(original_scale='M=||u0||4, kappa=M^4/4; nonzero datum only, zero datum has zero bill',
        original_strain='Xi_a,H=sum_(k!=0)|u0hat(k)|(1-exp(-nu|k|^2H))/(nu|k|); continuum integral on R3 with its Fourier normalization.',
        all_time_parent_bank='Xi_a,infinity=sum_(k!=0)|u0hat(k)|/(nu|k|), or the whole-space integral. Finite under the stated original Fourier/Sobolev hypotheses.',
        independent_family='Xi_a,H=(|A|+|B|+|C|)(1-exp(-nu H))/nu; all-time=(|A|+|B|+|C|)/nu',
        parent_direction_price='||z_a||4<=W1(a)[(1+2Cg)||q||4+Cg M]; Cg>=1 bounds Leray and longitudinal L4 projections, fixed by the domain before data',
        uniform_value='0<=V_xi(q)<=Qxi Fq-Jq; Qxi=5/2+c0 xi, c0=6sqrt3; full passive policies and thermal cost',
        joint_receiver_price='Lstar=640/3+(128c0/3)xi; uniform stock plus one-sided current-value variation',
        growth='k_a(t)=[4c0+(4+12Cg)(640/3+(128c0/3)xi(t))]W1(a)',
        growth_primitive=str(primitive), original_growth_cap=str(cap),
        stock='Sigma_a=beta_a[Jq+V_xi(q)+kappa], beta_a=exp(-integral k_a)>=exp(-K_a)>0',
        exact_initial_stock='q0=0 and V_Xi(0)=0, so Sigma_a(0)=kappa, fixed by the full original datum',
        complete_balance='Sigma_a prime+beta_a Dfull(q)<=beta_a[DJ_q[N(q)]+Dminus_xi(q;N(q))]',
        still_open='ONE original finite RH and 0<=theta<1 must pay the ENTIRE joint same-state intrinsic history before ALL same-datum smooth prefixes.',
        full_fluid_continuation='Fu(T)<=8[F0+4exp(K_a)(kappa+max(RH,0))] under that OPEN payment. Reconstruction u=a+q retains every mode.',
        compatible_seam='Carry the actual original heat a(T), full generated q(T), remaining xi, original discount and stock. Continue a(T+s)=heat_s a(T); never reinitialize q=0 or replace original u0 at a seam.',
        forcing='External forcing adds DJ_q[P f]+Dminus_xi(q;P f). The heat-parent defect N(a) is retained and priced; it is not a freely prescribed fluid force.',
        stochastic='q(t,x)=E[integral_0^t (N(q)+z_a)(t-s,X_s)ds], dX_s=-a(t-s,X_s)ds+sqrt(2nu)dW_s, q0=0. Analytic on each actual smooth prefix.',
        domains='Analytic on the normalized torus and R3 under explicit original L4/Fourier integrability and smooth-prefix hypotheses. Whole-space official data/continuation identification is not newly Lean-certified.')


def joint_work(Qrows):
    ser=heat.se.Series(7)
    q=Qrows+[ZERO]*(8-len(Qrows))
    source=ser.bilinear(q,q)
    work=ser.variation(q,source)
    square,pressure=ser.dot(q,q),ser.pressure(q,q)
    head=[f.add(f.scale(Q(1,2),a),b) for a,b in zip(square,pressure)]
    adj=[heat.bh.adjoint(b) for b in head]
    receiver=[add(*([f.mul(f.add(square[i],f.scale(6,head[i])),row)
                    for row in q[n-i]] for i in range(n+1)),
                 *(scale(12,f.matvec(adj[i],q[n-i])) for i in range(n+1))) for n in range(6)]
    independent=[sum((heat.vector_pair(receiver[j],source[n-j])
        for j in range(min(5,n)+1)),f.ZERO) for n in range(8)]
    require(all(not (a-b) for a,b in zip(work,independent)),
            'HPH5: full actual generated work agrees with an independent pressure-adjoint receiver')
    return work


def generated_recurrences(a, q, nu):
    for n in range(len(q)-1):
        transport = add(*(scale(-1, [f.adv(a[j], row) for row in q[n-j]])
                          for j in range(n+1)))
        deformation = add(*(scale(-1, [f.adv(q[j], row) for row in a[n-j]])
                            for j in range(n+1)))
        crossp = f.add(*(f.tensor_pressure(accepted.tensor_add(
            f.tensor(a[j], q[n-j]), f.tensor(q[n-j], a[j]))) for j in range(n+1)))
        pressure = scale(-1, f.grad(crossp))
        born = add(*(rc.bilinear(a[j], a[n-j]) for j in range(n+1)))
        intrinsic = add(*(rc.bilinear(q[j], q[n-j]) for j in range(n+1)))
        rc.equal_vectors(pressure, scale(-2, c.longitudinal(deformation)),
            'HPH5: each actual generated coefficient retains the entire mixed pressure')
        rc.equal_vectors(scale(n+1, q[n+1]), add(
            scale(nu, [f.lap(row) for row in q[n]]), transport,
            deformation, pressure, born, intrinsic),
            'HPH5: the full heat-parent history satisfies every available actual generated recurrence')
        rc.equal_vectors(scale(n+1, a[n+1]), scale(nu, [f.lap(row) for row in a[n]]),
            'HPH5: the original heat field is not silently treated as a second NS solution')


def original_histories():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    u0=add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),scale(C,old.original(0,0,1)))
    u=old.coefficient_jets(u0,nu,3)
    a=[scale((-nu)**n/Q(factorial(n)),u0) for n in range(4)]
    q=[add(x,scale(-1,y)) for x,y in zip(u,a)]
    require(not any(q[0]),'HPH5: the full generated field starts at zero, without an inserted seed')
    generated_recurrences(a, q, nu)
    work=joint_work(q)
    show=lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    F0=heat.scalar_pair(f.dot(u0,u0),f.dot(u0,u0))
    expected=3*(A**4+B**4+C**4)/8+3*A*A*B*B/2+C*C*(A*A+B*B)/2
    require(not(F0-expected),'HPH5: the exact initial stock depends on the entire original datum')
    fixtures=[];variables=tuple(map(ring.to_sympy,ring.gens))
    for amps,viscosity in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),((1,3,1),Q(2,7)),
                           ((2,-1,3),Q(2,7)),((0,2,3),Q(1,5))]:
        derivatives,_=heat.se.sp.cy.velocity_time_jets(old.original(*amps),viscosity,3)
        uu=[scale(Q(1,factorial(n)),w) for n,w in enumerate(derivatives)]
        aa=[scale(Q((-viscosity)**n,factorial(n)),old.original(*amps)) for n in range(4)]
        qq=[add(x,scale(-1,y)) for x,y in zip(uu,aa)]
        for w in uu+aa+qq:c.physical(w)
        generated_recurrences(aa, qq, viscosity)
        actual=joint_work(qq);subs=dict(zip(variables,(*map(Q,amps),viscosity)))
        require(all(sym.expand(sym.sympify(show(x)).subs(subs)-heat.bh.rational(y))==0
                    for x,y in zip(work,actual)),
                'HPH5: independent complete original NS derivative histories reconstruct all generated work coefficients')
        fixtures.append(dict(amplitudes=list(amps),nu=str(viscosity),coefficients=list(map(str,actual)),
                             generated_modes=list(map(cc.mode_count,qq))))
    return dict(degrees=list(range(8)),formal_coefficients=list(map(show,work)),
        original_F=show(F0),original_kappa=show(F0/4),generated_modes=list(map(cc.mode_count,q)),
        independent_actual_histories=fixtures,
        generated_recurrence_orders=list(range(3)),
        scope='Actual original smooth unforced coupled-family histories, all spatial outputs retained. The displayed degree-zero-through-seven work coefficients do not determine later work or pay the Bellman variation. Local PDE transfer analytic.')


def main(args):
    inputs()
    a=old.original(2,-1,3)
    q=add(scale(Q(1,7),f.fixture()),scale(Q(1,11),old.original(1,2,-1)))
    fixtures=[physical_fixture(a,q,Q(2,7)),physical_fixture(scale(-1,a),scale(-1,q),Q(1,500))]
    require(Q(fixtures[0]['pressure_transport_work'])>0
            and Q(fixtures[0]['pressure_transport_work'])==-Q(fixtures[1]['pressure_transport_work']),
            'HPH3: the full transport price is checked on nonzero commutator work with both signs')
    prices=stock_and_bank()
    print('Heat-parent source identities and original bank formulas checked',flush=True)
    original=original_histories()
    result=dict(full_parent_sources=fixtures,analytic_stock_and_banks=prices,actual_original_history=original,
        input_receipt_sha256=INPUT_PIN,source_sha256=c.digest(Path(__file__)),
        complete_explicit_heat_parent_price_analytic=True,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        trust='Exact complete pressure/source operators, scalar prices and independent original NS coefficients. All-prefix heat/energy, stochastic/Bellman and continuation are analytic; joint generated self-history still OPEN.')
    result['dependencies_sha256']=dict(sorted((p.name,c.digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent==ROOT
        and p!=Path(__file__).resolve()))
    target=Path(__file__).with_name('heat_parent_history_results.json');encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(encoded)
    else:require(target.read_text()==encoded,'HPH6: fresh replay matches every accepted receipt byte')
    print(json.dumps(dict(status='Heat-parent identities and initial-history coefficients checked',source_sha256=result['source_sha256'],
        actual_histories=len(original['independent_actual_histories']),pure_coefficients=original['formal_coefficients'],
        complete_family_paid=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
