#!/usr/bin/env python3
"""A complete departure-pressure payment controls the actual periodic fluid.

The generated planar component is priced from original kinetic dissipation.
The full NS gradient equation is tested directly, retaining the entire
velocity in all differentiated slots. One carried original source allowance
and a signed departure self-pressure payment suffice for continuation.
The universal PDE inequalities and continuation transfer are analytic; the
remaining pressure history is an explicit open hypothesis.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import generated_planar_parent_payment as accepted

f, c, rc, cc, heat, old = accepted.f, accepted.c, accepted.rc, accepted.cc, accepted.heat, accepted.old
add, scale, require = accepted.add, accepted.scale, accepted.require
planar, departure = accepted.accepted.planar, accepted.accepted.departure
fourth, fourth_gradient = accepted.accepted.fourth, accepted.accepted.fourth_gradient
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'bb125b95534ffb2748ceb7b1f534e75720e93bf44a45a86c40b4e7eb3c42796b'
ZERO = [{}, {}, {}]
CR = Q(42**7, 8**8)


def inputs():
    path = ROOT/'generated_planar_parent_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'DPC1: the accepted complete generated-parent receipt is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'generated_planar_parent_payment.py') == row['source_sha256'],
            'DPC1: the actual incoming pressure and parent operators retain their bytes')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'DPC1: every incoming complete mathematical source is pinned')
    accepted.inputs()


def lap(w):
    return [f.lap(row) for row in w]


def gradient_pair(v, w):
    return sum((heat.scalar_pair(f.diff(v[i], j), f.diff(w[i], j))
                for i in range(3) for j in range(3)), f.ZERO)


def adv(v, w):
    return [f.adv(v, row) for row in w]


def complete_fixture(name, a, q, nu):
    s, r, u = planar(q), departure(q), add(a, q)
    for w in (a, q, s, r, u): c.physical(w)
    rc.equal_vectors(u, add(a, s, r),
                     'DPC2: the full velocity reconstructs all parents and departure modes')
    pu, lu, tangent = old.pressure(u), lap(u), old.rhs(u, nu)
    H = heat.vector_pair(lu, lu)
    hessian = sum((heat.scalar_pair(f.diff(f.diff(u[i], j), k),
                                   f.diff(f.diff(u[i], j), k))
                   for i in range(3) for j in range(3) for k in range(3)), f.ZERO)
    require(not(H-hessian) and not heat.vector_pair(f.grad(pu), lu),
            'DPC2: actual incompressibility cancels the complete pressure in the full gradient balance')
    slots = {key:adv(v, u) for key, v in dict(heat=a, planar=s, departure=r).items()}
    rc.equal_vectors(adv(u, u), add(*slots.values()),
                     'DPC2: only the undifferentiated advecting slot is decomposed')
    costs = {key:heat.vector_pair(row, lu) for key, row in slots.items()}
    Gdot = 2*gradient_pair(u, tangent)
    require(not(Gdot/2+nu*H-sum(costs.values(), f.ZERO)),
            'DPC2: the complete unforced NS gradient derivative equals all three actual advection costs')
    qdot = add(tangent, scale(-nu, lap(a)))
    g4 = fourth_gradient(r)
    Ds = heat.scalar_pair(f.dot(f.grad(f.dot(r, r)), f.grad(f.dot(r, r))),
                          {f.ORIGIN:f.QQ_I.one})
    Z = accepted.accepted.weighted_gradient_square(r)
    Dr = 4*nu*(Ds/2+Z)
    explicit = accepted.accepted.accepted.accepted.explicit_sources(a, q)
    source = accepted.physical_sources(q)
    source['transport'] = departure(explicit['transport'])
    source['explicit_source'] = departure(add(explicit['deformation'],
                                               explicit['pressure'], explicit['born']))
    prices = {key:heat.vector_pair(g4, z) for key, z in source.items()}
    Cdot = heat.vector_pair(g4, departure(qdot))
    require(not(Cdot+Dr-sum(prices.values(), f.ZERO)),
            'DPC3: the direct departure observer retains every pressure, birth, averaging and parent source')
    require(heat.bh.rational(fourth(q)) <= 8*heat.bh.rational(fourth(s)+fourth(r)),
            'DPC3: the finer component stock replaces the whole-state stock without erasing its planar part')
    return dict(name=name, nu=str(nu), full_modes=cc.mode_count(u),
        pressure_modes=len(pu), gradient_energy=str(gradient_pair(u, u)),
        complete_hessian_energy=str(H), full_gradient_derivative=str(Gdot),
        actual_advecting_slot_work={key:str(z) for key,z in costs.items()},
        departure_fourth_moment=str(fourth(r)), departure_diffusion=str(Dr),
        complete_departure_work={key:str(z) for key,z in prices.items()},
        complete_departure_derivative=str(Cdot),
        scope='Exact full unforced tangents of admissible initial fields with a selected heat tangent. These nonzero generated states are not asserted as later original-family seams.')


def complete_operators():
    seed = add(f.fixture(), scale(Q(1,13), c.cosine_vector((2,1,-1),(1,-1,1),1)),
               c.cosine_vector((1,2,0),(0,0,1)))
    a = old.original(Q(3,2), Q(5,3), Q(-2,3))
    rows = [complete_fixture('complete_joint_phase_'+str(sign), a,
                add(seed, scale(Q(sign,19), rc.bilinear(seed, seed))), Q(2,7))
            for sign in (0,1,-1)]
    require(all(row['pressure_modes'] > 0 for row in rows),
            'DPC2: complete pressure cancellation is exercised on nonzero canonical pressures')
    require(Q(rows[1]['complete_departure_work']['self_pressure'])
            *Q(rows[2]['complete_departure_work']['self_pressure']) < 0,
            'DPC3: the remaining actual pressure work retains both nonzero signs')
    require(any(Q(row['actual_advecting_slot_work']['planar']) != 0 for row in rows),
            'DPC2: generated planar work in the actual full-fluid balance is not silently set to zero')
    return rows


def scalar_prices():
    x,y,e,A = sym.symbols('x y e A', nonnegative=True)
    require(sym.expand(8*x**4+8*y**4-(x+y)**4)
            == sym.expand((x-y)**2*(7*x*x+10*x*y+7*y*y)),
            'DPC4: the exact quartic component inequality retains both stocks')
    for n in (4,8):
        defect = sym.expand(n**n*e**(n-1)*(e*x**n-A*x**(n-1))+(n-1)**(n-1)*A**n)
        quotient, remainder = sym.div(defect, (n*e*x-(n-1)*A)**2, x)
        require(remainder == 0 and all(z > 0 for z in sym.Poly(quotient,x,e,A).coeffs()),
                'DPC4: exact Young defect has a nonnegative polynomial factor for each diffusion exponent')
    nu,Cg,Fs,C,kappa,W,a2,kgen = sym.symbols('nu Cg Fs C kappa W a2 kgen', positive=True)
    transfer = 36*a2/nu*(8*(Fs+C)+C)
    source = W*((6+18*Cg)*C+(2+4*Cg)*8*(Fs+C)+8*Cg*kappa)
    kC = 324*a2/nu+(22+50*Cg)*W+kgen
    bC = (288*a2/nu+(16+32*Cg)*W)*Fs+8*Cg*kappa*W
    require(sym.expand(transfer+source+kgen*C-kC*C-bC) == 0
            and Q(1)-Q(1,2)-Q(1,8)-Q(1,8) == Q(1,4),
            'DPC4: all fine component prices reconstruct the complete balance and leave one quarter of diffusion')
    require(1/(4*Q(1,6)) == Q(3,2)
            and 27/(256*Q(1,12)**3) == Q(729,4)
            and 1/(4*Q(1,12)) == Q(3)
            and Q(7**7,8**8)/Q(1,6)**7 == CR
            and 3*Q(1,6) == Q(1,2),
            'DPC5: all three actual gradient costs use exactly their assigned viscosity fractions')
    require(Q(1,4)+Q(1,2)+Q(1,4) == 1
            and Q(1,8)+Q(3,8)+Q(1,2) == 1,
            'DPC5: the planar mixed Holder and full departure GN exponents close without a future derivative norm')
    E0,CL,C24,C34,L0,Xi,Kgen,H,M = sym.symbols('E0 CL C24 C34 L0 Xi Kgen H M', positive=True)
    Fbank,rootbank = 8*CL*E0**2/nu,2*sym.sqrt(CL)*E0/nu
    KC = 162*L0*L0/nu**2+(22+50*Cg)*Xi+Kgen
    BC = (288*L0*L0/nu+(16+32*Cg)*L0)*Fbank+8*Cg*kappa*Xi
    require(sym.expand(324/nu*(L0*L0/(2*nu))+(22+50*Cg)*Xi+Kgen-KC) == 0,
            'DPC6: the direct departure discount has one original finite kinetic and heat cap')
    growth = Q(3,2)/nu*L0*L0/(2*nu)+Q(729,4)*C24**4/nu**3*Fbank+3*C24*C24/nu*rootbank+sym.Rational(CR.numerator,CR.denominator)*C34**8*H*M*M/nu**7
    cap = Q(3,4)*L0*L0/nu**2+1458*CL*C24**4*E0**2/nu**4+6*sym.sqrt(CL)*C24*C24*E0/nu**2+sym.Rational(CR.numerator,CR.denominator)*C34**8*H*M*M/nu**7
    require(sym.expand(growth-cap) == 0,
            'DPC6: the full actual-gradient growth cap uses only original resources and the supplied departure payment')
    beta,dC,b,I,D,B,k = sym.symbols('beta dC b I D B k')
    stock_derivative = beta*(dC-k*C)-beta*b
    require(sym.expand(stock_derivative+beta*D/4-beta*I)
            == sym.expand(beta*(dC+D/4-k*C-b-I)),
            'DPC6: the carried source allowance is spent once and reconstructs the exact discounted observer balance')
    return dict(constants='Cg,CL,C24,C26,CM,C34>=1 fixed by the normalized domain and norm exponents, never fitted to a flow',
        departure_growth='kC=324||a||infty^2/nu+(22+50Cg)W1(a)+kgen',
        departure_source='bC=[288||a||infty^2/nu+(16+32Cg)W1(a)]Fs+8Cg kappa W1(a)',
        complete_departure_balance='C prime+Dr/4<=kC C+bC+Iselfp',
        original_discount_cap=str(KC), original_source_cap=str(BC),
        gradient_cost='kH=3||a||infty^2/(2nu)+(729/4)C24^4 Fs/nu^3+3C24^2 sqrt(Fs)/nu+cR C34^8 C^2/nu^7',
        cR=str(CR), original_gradient_cap=str(cap),
        gradient_balance='G_u prime+nu||Delta u||2^2<=2kH G_u',
        slice_input='W(x,y)=||grad u(x,y,.)||Lz2; ||grad_xy W||2<=||D^2u||2. Non-mean-zero T2 GN retains its ||W||2 term.',
        spatial_input='For v=grad u, every component has zero mean; T3 L2/L6 interpolation and Poincare give ||grad u||4<=C34 G_u^(1/8)||Delta u||2^(3/4).',
        trust='Exact source and scalar coefficients; Hilbert slice GN, physical all-prefix energy payment, Gronwall and continuation transfer analytic.')


def pair_series(x,y,order):
    return [sum((heat.vector_pair(x[j],y[n-j]) for j in range(n+1)),f.ZERO)
            for n in range(order+1)]


def original_histories():
    rows=[]
    for amps,viscosity in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),
                           ((1,3,2),Q(2,7)),((2,-1,3),Q(2,7)),((0,2,3),Q(1,5))]:
        initial=old.original(*amps)
        derivatives,_=heat.se.sp.cy.velocity_time_jets(initial,viscosity,3)
        u=[scale(Q(1,factorial(n)),z) for n,z in enumerate(derivatives)]
        independent=old.coefficient_jets(initial,viscosity,3)
        for x,y in zip(u,independent):
            rc.equal_vectors(x,y,'DPC7: independent projected and canonical-pressure NS recurrences retain every spatial output')
        a=[scale(Q((-viscosity)**n,factorial(n)),initial) for n in range(4)]
        q=[add(x,scale(-1,y)) for x,y in zip(u,a)]
        s,r=list(map(planar,q)),list(map(departure,q))
        require(not any(q[0]),'DPC7: both generated components begin at zero in the actual original fluid')
        for n in range(4):
            rc.equal_vectors(u[n],add(a[n],s[n],r[n]),
                    'DPC7: evolving original histories reconstruct changing planar and departure geometry')
            for w in (u[n],a[n],q[n],s[n],r[n]): c.physical(w)
        G=[sum((gradient_pair(u[j],u[n-j]) for j in range(n+1)),f.ZERO) for n in range(4)]
        lu=list(map(lap,u))
        Hess=pair_series(lu,lu,2)
        slots={key:[add(*(adv(v[j],u[n-j]) for j in range(n+1))) for n in range(3)]
               for key,v in dict(heat=a,planar=s,departure=r).items()}
        costs={key:pair_series(v,lu,2) for key,v in slots.items()}
        pressure=heat.se.Series(2).pressure(u,u)
        require(all(not(z) for z in pair_series(list(map(f.grad,pressure)),lu,2)),
                'DPC7: the full actual-original pressure cancels in every checked gradient-history coefficient')
        require(all(not((n+1)*G[n+1]/2+viscosity*Hess[n]
                        -sum((cost[n] for cost in costs.values()),f.ZERO)) for n in range(3)),
                'DPC7: each complete original NS history satisfies the actual full-fluid gradient balance')
        rows.append(dict(amplitudes=list(amps),nu=str(viscosity), complete_NS_depth=3,
            gradient_energy_coefficients=list(map(str,G)), hessian_energy_coefficients=list(map(str,Hess)),
            actual_advecting_slot_work={key:list(map(str,v)) for key,v in costs.items()},
            scope='Full spatial convolutions; time coefficients through order3 only. Local actual smooth histories transfer analytically; no later sign or pressure payment assigned.'))
        print('Independent actual full-fluid gradient history checked: '+str(amps),flush=True)
    return rows


def physical_consumer():
    return dict(actual_state='u=a+s+r, a=heat(original u0), q=u-a, s=(0,0,average_z q3), r=q-s; all pressure, shared phases and generated modes retained',
        scope='Smooth unforced mean-zero normalized periodic fluid; includes every finite independent coupled-family amplitude. No smallness or autonomous generated-parent decay.',
        original_banks='E0=||u0||2^2, kappa=||u0||4^4/4, L0=|A|+|B|+|C|, Xi=int_0^H W1(a); KC,BC are finite from original data, viscosity and fixed constants before the unknown continuation.',
        discount='betaC=exp(-int_0^t kC), exp(-KC)<=betaC<=1; kC is causal and its complete integral is original-capped.',
        reserve='U=betaC C+BC-int_0^t betaC bC>=0, U(0)=BC; the remaining source allowance is carried and spent once, never refilled.',
        actual_reserve_balance='U prime+betaC Dr/4<=betaC Iselfp, Iselfp=-4<|r|^2r,grad p(r)>; complete canonical pressure of r, not a closed projected PDE.',
        OPEN_payment='ONE RH>=0 and 0<=theta<1, fixed from original u0,nu,H, must bound int_0^T betaC Iselfp<=RH+theta int_0^T betaC Dr/4 before EVERY same-original smooth prefix T<=H.',
        conditional_departure='U+(1-theta)int betaC Dr/4<=BC+RH; C<=MC:=exp(KC)(BC+RH) uniformly before all prefixes.',
        actual_gradient_consumer='Test the FULL actual unforced NS equation against -Delta u. Pressure cancels by incompressibility. Decompose ONLY the undifferentiated advecting slot into a,s,r. Then G_u prime+nu||Delta u||2^2<=2kH G_u.',
        conditional_continuation='G_u(t)<=G_u(0)exp(2LH), int_0^T||Delta u||2^2<=G_u(0)exp(2LH)/nu, where LH is the original gradient-growth cap with MC supplied by the OPEN payment. This contradicts a finite maximal periodic lifespan by the existing Leray order-one rate.',
        existing_Lean_consumer='Mettapedia.FluidDynamics.NavierStokes.FourierLerayRate.one_le_lerayRate; bounded original kinetic energy plus this gradient bound controls its Fourier order-one energy. Fixed period conversion must be retained.',
        observer_meaning='This is a separately derived physical contract. No comparison between signed discounts, transfer from V(q) to V(r), or erasure of the previously retained whole-state P_a is asserted.',
        seams='Carry the actual a,q,s,r,full pressure,original u0,nu,H,betaC and spent kC/bC and kinetic resources. Pattern labels or equal marginal stocks alone cannot reconstruct a continuation.',
        forcing='An applied fluid force adds both kinetic and observer work. Passive stochastic controls are auxiliary; none is identified with arbitrary physical forcing.',
        domain_boundary='Periodic averaging and the spectral energy banks have no asserted whole-space counterpart. General mean-zero smooth periodic data can use finite ORIGINAL W0,W1 heat suprema/integrals instead of the coupled-family L0 bound.',
        trust='Universal analytic full-equation estimate and conditional continuation, supported by exact operators, scalar prices and five independent original histories. No new Lean PDE certificate, Bellman history bound or complete family proof.')


def main(args):
    inputs()
    operators,prices=complete_operators(),scalar_prices()
    print('Complete actual-fluid operators and original continuation prices checked',flush=True)
    histories=original_histories()
    result=dict(input_receipt_sha256=INPUT_PIN,source_sha256=c.digest(Path(__file__)),
        complete_operators=operators,scalar_prices=prices,actual_original_histories=histories,
        analytic_conditional_consumer=physical_consumer(),
        direct_departure_consumer_analytic=True,complete_pressure_history_paid=False,
        complete_independent_family_paid=False,arbitrary_history_paid=False,new_Lean_PDE_certificate=False)
    result['dependencies_sha256']=dict(sorted((path.name,c.digest(path)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (path:=Path(name).resolve()).parent==ROOT
        and path!=Path(__file__).resolve()))
    target=Path(__file__).with_name('departure_pressure_continuation_results.json')
    encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results: target.write_text(encoded)
    else: require(target.read_text()==encoded,'DPC8: fresh replay matches every exact accepted receipt byte')
    print(json.dumps(dict(status='Actual departure-pressure continuation consumer checked',
        source_sha256=result['source_sha256'],independent_histories=len(histories),
        direct_departure_consumer_analytic=True,complete_pressure_history_paid=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
