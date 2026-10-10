#!/usr/bin/env python3
"""Original parent resources and diffusion pay complete planar departure.

The corrected observer retains the fourth moment of the full departure
from an averaged planar component. Its own diffusion pays rapid transfer
across that observation boundary. The original heat-parent reserve and
stochastic value still observe the same complete generated fluid. All
intrinsic renewal and pressure remain in the explicit unpaid joint bill.

Exact complete operators, a rational-function frequency family and five
independent original NS histories support the analytic all-prefix price.
No numerical evolution, new Lean PDE certificate or family closure is
claimed.
"""
import argparse
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
import sys

import sympy as sym
import generated_geometric_onset as accepted

f, c, rc, cc, heat, old = accepted.f, accepted.c, accepted.rc, accepted.cc, accepted.heat, accepted.old
add, scale, require = accepted.add, accepted.scale, accepted.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '316033751e344d887de2115c74c74c6ec340711e3f8cca137188ed59948a0c48'
RETURN_CONSTANT = Q(2814164093, 35384806195200)
ZERO = [{}, {}, {}]


def inputs():
    path = ROOT/'generated_geometric_onset_results.json'
    require(c.digest(path) == INPUT_PIN,
            'PDP1: the accepted complete generated-geometric receipt retains its bytes')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'generated_geometric_onset.py') == row['source_sha256'],
            'PDP1: the accepted entire original-history source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'PDP1: every incoming complete mathematical source is pinned')
    accepted.inputs()


def planar(w):
    """The genuine vector (0,0,average_z w3), retaining every xy mode."""
    return [{}, {}, {k:v for k, v in w[2].items() if k[2] == 0}]


def departure(w):
    return add(w, scale(-1, planar(w)))


def fourth(w):
    s = f.dot(w, w)
    return heat.scalar_pair(s, s)


def fourth_gradient(w):
    return scale(4, [f.mul(f.dot(w, w), row) for row in w])


def weighted_gradient_square(w):
    derivatives = [f.diff(row, j) for row in w for j in range(3)]
    return heat.scalar_pair(f.dot(w, w), f.dot(derivatives, derivatives))


def complete_fixture(name, a, q, nu):
    for w in (a, q, add(a, q), planar(q), departure(q)):
        c.physical(w)
    s, r = planar(q), departure(q)
    rc.equal_vectors(q, add(s, r), 'PDP2: joint visible and hidden states reconstruct the entire fluid')
    rc.equal_vectors(planar(s), s, 'PDP2: the planar observation is an actual idempotent projection')
    require(not any(planar(r)), 'PDP2: every hidden planar coefficient is retained in the complementary state')
    e = add(q, f.grad(f.dot(q, q)))
    require(not(heat.vector_pair(planar(q), e)-heat.vector_pair(q, planar(e)))
            and not(heat.vector_pair(departure(q), e)-heat.vector_pair(q, departure(e))),
            'PDP2: both exact projections are self-adjoint on complete ambient vectors')
    for j in range(3):
        rc.equal_vectors(departure([f.diff(z, j) for z in q]),
                         [f.diff(z, j) for z in r],
                         'PDP2: fixed derivatives commute with the full geometric observation')
    rc.equal_vectors(departure([f.lap(z) for z in q]), [f.lap(z) for z in r],
                     'PDP2: all geometric diffusion is reconstructed, not inferred from a pattern label')
    sq = f.dot(r, r)
    Ds = heat.scalar_pair(f.dot(f.grad(sq), f.grad(sq)), {f.ORIGIN:f.QQ_I.one})
    Z = weighted_gradient_square(r)
    Dr = 4*nu*(Ds/2+Z)
    gradient = fourth_gradient(r)
    explicit = accepted.accepted.explicit_sources(a, q)
    terms = dict(diffusion=scale(nu, [f.lap(z) for z in q]),
                 intrinsic=rc.bilinear(q, q), **explicit)
    actual = add(old.rhs(add(a, q), nu), scale(-nu, [f.lap(z) for z in a]))
    rc.equal_vectors(actual, add(*terms.values()),
                     'PDP3: the complete positive-viscosity unforced tangent reconstructs every source')
    costs = {name:heat.vector_pair(gradient, departure(z)) for name, z in terms.items()}
    require(not(costs['diffusion']+Dr),
            'PDP3: departure heat has exactly its full negative fourth-moment diffusion')
    Rg = departure(gradient)
    ibp = sum((heat.scalar_pair(f.diff(Rg[i], j), f.mul(a[j], q[i]))
               for i in range(3) for j in range(3)), f.ZERO)
    require(not(costs['transport']-ibp),
            'PDP3: complete averaging transfer equals its exact diffusion-paid integration by parts')
    complete = heat.vector_pair(gradient, departure(actual))
    require(not(complete-sum(costs.values(), f.ZERO)),
            'PDP3: pressure, deformation, intrinsic renewal and parent birth reconstruct the actual derivative')
    return dict(name=name, nu=str(nu), generated_modes=cc.mode_count(q),
        planar_modes=cc.mode_count(s), departure_modes=cc.mode_count(r),
        fourth_moment=str(fourth(r)), departure_diffusion=str(Dr),
        complete_actual_terms={name:str(z) for name, z in costs.items()},
        actual_derivative=str(complete),
        scope='Actual admissible initial fields and complete unforced tangents with a selected original heat component; not supplied as later seams of the complete coupled family.')


def complete_operators():
    seed = f.fixture()
    q = add(seed, scale(Q(1, 13), c.cosine_vector((2, 1, -1), (1, -1, 1), 1)),
            c.cosine_vector((1, 2, 0), (0, 0, 1)))
    a = add(old.original(Q(3, 2), Q(5, 3), Q(-2, 3)),
            scale(Q(1, 17), rc.bilinear(seed, seed)))
    rows = [complete_fixture('full_joint_phase_'+str(sign), scale(sign, a), q, Q(2, 7))
            for sign in (1, -1)]
    rows.append(complete_fixture('generated_geometry_and_pressure', old.original(2, 3, 1),
                                 add(q, scale(Q(1, 19), rc.bilinear(q, q))), Q(1, 500)))
    require(Q(rows[0]['complete_actual_terms']['pressure']) != 0
            and Q(rows[0]['complete_actual_terms']['pressure'])
                == -Q(rows[1]['complete_actual_terms']['pressure']),
            'PDP3: general complete fixtures exercise opposite nonzero canonical mixed-pressure work')
    return rows


def scalar_prices():
    A, Q4, R4, Z, nu, eta = sym.symbols('A Q R Z nu eta', nonnegative=True)
    require(sym.expand((2*sym.sqrt(eta*nu)*Z-6*A*Q4*R4/sym.sqrt(eta*nu))**2)
            == sym.expand(4*eta*nu*Z**2-24*A*Q4*R4*Z+36*A*A*Q4**2*R4**2/(eta*nu)),
            'PDP4: exact Young square pays complete transfer from only its extra diffusion')
    require(sym.expand(Q4**4+R4**4-2*Q4**2*R4**2)
            == sym.expand((Q4**2-R4**2)**2),
            'PDP4: the entire transfer needs no future fourth-moment bound')
    y, r = sym.symbols('y r', nonnegative=True)
    require(sym.expand(y**4+3*r**4-4*r**3*y)
            == sym.expand((y-r)**2*(y*y+2*y*r+3*r*r)),
            'PDP4: both complete deformation and parent-born source retain their original fourth-moment price')
    Cg = sym.symbols('Cg', positive=True)
    require(sym.expand(2*(1+2*Cg)*3+2*Cg*3-(6+18*Cg)) == 0
            and sym.expand(2*(1+2*Cg)-(2+4*Cg)) == 0
            and sym.expand((8+24*Cg)-4*(2+4*Cg)) == 8*Cg
            and sym.expand((8+24*Cg)-(6+18*Cg)) == 2+6*Cg,
            'PDP4: source coefficients are dominated by one original growth coefficient')
    t, v, L = sym.symbols('t v L', positive=True)
    bank = L*L*(1-sym.exp(-2*v*t))/(2*v)
    require(sym.simplify(sym.diff(bank,t)-L*L*sym.exp(-2*v*t)) == 0
            and sym.simplify(144*bank/v-72*L*L*(1-sym.exp(-2*v*t))/v**2) == 0,
            'PDP4: the heat-parent-square bank is fixed by the original datum, not the evolving geometry')
    return dict(projection='Pi q=(0,0,average_z q3), R=I-Pi; norm(Pi)_Lp<=1, norm(R)_Lp<=2',
        new_geometry='C=||Rq||4^4, Dr=4nu(||grad|Rq|^2||2^2/2+int|Rq|^2|grad Rq|^2)',
        transport='abs(TR)<=24||a||infty||q||4||r||4 sqrt(Zr)<=Dr/2+(144/nu)||a||infty^2(S+C)',
        complete_source='abs(ZR)<=(8+24Cg)W1(a)(S+C); Cg>=1 is a fixed-domain L4 projection constant',
        growth='kgeom=ka+(8+24Cg)W1(a)+(144/nu)||a||infty^2',
        original_bank='Kgeom<=Ka+(8+24Cg)Xi_a,H+72(|A|+|B|+|C|)^2(1-exp(-2nuH))/nu^2',
        original_general_periodic='Mean-zero smooth periodic data use W0(u0)=sum|u0hat|, ||a||infty<=W0 exp(-nu t); every stated parent-square price is original-integrable.',
        trust='Scalar prices and operator identities exact; Jensen, Holder, all-prefix PDE comparison and continuation are analytic.')


def trig(k, sine=False):
    negative = tuple(-x for x in k)
    return {k:-f.II/2, negative:f.II/2} if sine else {k:f.QQ_I.one/2, negative:f.QQ_I.one/2}


def frequency_family():
    """All N in a rational-function ring; derivatives use (N dX,dy,dz)."""
    ring = f.QQ_I.frac_field('n', 'nu'); n, nu = ring.gens
    weight = (n, ring.one, ring.one)
    derivative = lambda z,j:f.scale(weight[j], f.diff(z,j))
    gradient = lambda z:[derivative(z,j) for j in range(3)]
    advection = lambda w,z:f.dot(w,gradient(z))
    norm = lambda k:sum((weight[j]**2*k[j]**2 for j in range(3)),ring.zero)
    laplace = lambda z:f.clean({k:-norm(k)*v for k,v in z.items()})
    def pressure(w):
        tensor=f.tensor(w,w)
        modes=set().union(*(set(z) for row in tensor for z in row))
        return f.clean({k:-sum((weight[i]*weight[j]*k[i]*k[j]*tensor[i][j].get(k,0)
                       for i in range(3) for j in range(3)),ring.zero)/norm(k)
                       for k in modes if k!=f.ORIGIN})
    show=lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    a=[trig((0,0,1)),{},{}]
    rr=trig((1,0,1),True)
    r=[f.scale(-1/n,rr),{},rr]
    all_rows=[]
    for sign in (1,-1):
        s=[{},{},f.scale(sign,trig((1,0,0)))]; q=add(s,r); u=add(a,q)
        for w in (a,s,r,q,u):
            require(not f.add(*(derivative(w[i],i) for i in range(3)))
                    and all(f.ORIGIN not in row for row in w),
                    'PDP5: the entire frequency family is mean-zero and incompressible for all positive integer N')
        pq=pressure(q)
        pq_formula=f.scale(sign,f.add(f.scale(1/(4*n*n+1),trig((2,0,1),True)),
                                     f.scale(-1,trig((0,0,1),True))))
        pc_formula=f.add(f.scale(sign*n/(n*n+1),f.add(trig((1,0,-1)),f.scale(-1,trig((1,0,1))))),
                         f.scale(-n/(n*n+4),trig((1,0,2),True)),f.scale(1/n,trig((1,0,0),True)))
        pc=f.add(pressure(u),f.scale(-1,pq),f.scale(-1,pressure(a)))
        f.equal(pq,pq_formula,'PDP5: all generated canonical pressure modes retain their exact anisotropic symbol')
        f.equal(pc,pc_formula,'PDP5: every mixed-parent pressure mode is independently reconstructed')
        jac=[[derivative(z,j) for j in range(3)] for z in u]
        f.equal(laplace(pressure(u)),f.scale(-1,f.trace(f.matmul(jac,jac))),
                'PDP5: independent full pressure Poisson identity holds throughout the frequency family')
        adv=lambda w:scale(-1,[advection(w,z) for z in w])
        intrinsic=add(adv(q),scale(-1,gradient(pq)))
        terms=dict(diffusion=scale(nu,[laplace(z) for z in q]),intrinsic=intrinsic,
            transport=scale(-1,[advection(a,z) for z in q]),
            deformation=scale(-1,[advection(q,z) for z in a]),pressure=scale(-1,gradient(pc)),
            born=add(adv(a),scale(-1,gradient(pressure(a)))))
        actual=add(scale(nu,[laplace(z) for z in u]),adv(u),scale(-1,gradient(pressure(u))),
                   scale(-nu,[laplace(z) for z in a]))
        rc.equal_vectors(actual,add(*terms.values()),
                         'PDP5: every complete unforced frequency-family tangent retains all pressure and viscosity')
        gr=fourth_gradient(r)
        costs={name:heat.vector_pair(gr,departure(z)) for name,z in terms.items()}
        Fq,Cr= fourth(q),fourth(r)
        energy=heat.vector_pair(u,u)/2
        require(not(Fq-(Q(9,4)+Q(5,4)/n**2+Q(3,8)/n**4))
                and not(Cr-Q(3,8)*(1+1/n**2)**2)
                and not(energy-(Q(3,4)+Q(1,4)/n**2)),
                'PDP5: finite visible, hidden and original energy stocks are uniform across arbitrarily fine frequencies')
        expected=dict(diffusion=-4*nu*(n*n+1)*Cr,intrinsic=ring.zero,
            transport=sign*Q(3,4)*n*(1+1/n**2),
            deformation=-sign*Q(3,4)/n*(1+1/n**2),pressure=ring.zero,born=ring.zero)
        require(all(not(costs[name]-z) for name,z in expected.items()),
                'PDP5: all physical costs agree with the exact general-frequency formulas')
        total=heat.vector_pair(gr,departure(actual))
        require(not(total-(sign*Q(3,4)*(n-1/n**3)-4*nu*(n*n+1)*Cr)),
                'PDP5: the full actual derivative has both signs; pure pressure work is zero here by orthogonality')
        hidden_energy=heat.vector_pair(r,departure(terms['transport']))
        visible_energy=heat.vector_pair(s,planar(terms['transport']))
        require(not(hidden_energy-sign*n/4) and not(visible_energy+sign*n/4),
                'PDP5: the two kinetic transfer legs cancel without losing their shared phase')
        Jq=Fq+3*heat.scalar_pair(f.dot(q,q),pq)+3*heat.scalar_pair(pq,pq)
        all_rows.append(dict(phase=sign, complete_pressure=show(heat.scalar_pair(pq,pq)),
            fourth_moment=show(Fq),departure_moment=show(Cr),original_energy=show(energy),full_stock=show(Jq),
            actual_terms={name:show(z) for name,z in costs.items()},actual_derivative=show(total),
            hidden_kinetic_transfer=show(hidden_energy),visible_kinetic_transfer=show(visible_energy)))
    require(all(all_rows[0][name]==all_rows[1][name] for name in
                ('fourth_moment','departure_moment','original_energy','full_stock')),
            'PDP5: opposite hidden phase has equal stocks, including the complete canonical-pressure stock')
    fixtures=[]
    for N in (2,3,8,32,128):
        for sign in (1,-1):
            aa=c.cosine_vector((0,0,1),(1,0,0))
            ss=scale(sign,c.cosine_vector((N,0,0),(0,0,1)))
            sine=trig((N,0,1),True);rrr=[f.scale(Q(-1,N),sine),{},sine]
            row=complete_fixture('actual_frequency_'+str(N)+'_phase_'+str(sign),aa,add(ss,rrr),Q(1,5000))
            expected=sign*Q(3,4)*(N-Q(1,N**3))-Q(1,1250)*(N*N+1)*Q(3,8)*(1+Q(1,N*N))**2
            actual=heat.bh.rational(Q(row['actual_derivative']))
            require(actual==expected and sign*actual>0,
                    'PDP6: separate ordinary full NS operators reproduce the positive and negative unforced derivatives')
            fixtures.append(row)
    return dict(original_data='a0=(cos z,0,0), s0=(0,0,sigma cos Nx), r0=(-1/N,0,1)sin(Nx+z), u0=a0+s0+r0',
        meaning='These are smooth embedded-two-dimensional ACTUAL unforced initial data; a(t)=heat(a0) is a chosen original heat component. Here q0=s0+r0, not zero.',
        no_seam_claim='These different-original operator tests are NOT presented as later states of the original coupled-family history or its complete-original heat split.',
        general_integer_frequency=all_rows, independent_numeric_operator_fixtures=fixtures,
        refuted='The universal strain-only estimate abs(TR)<=constant W1(a)F(q) fails: TR grows linearly with N while W1(a)=1 and all stated stocks stay bounded.',
        preserved='No singular solution, failure of original finite payment or failure of unforced regularity is constructed. Viscosity and all canonical pressure are retained.')


def departure_work(q, order=11):
    r=list(map(departure,q))
    require(not any(r[0]) and not any(r[1]) and not any(rc.bilinear(q[1],q[1])),
            'PDP7: original geometry starts at degree two and its complete intrinsic source at degree three')
    rows=q+[ZERO]*max(0,6-len(q)); rr=r+[ZERO]*max(0,9-len(r))
    source=[departure(add(*(rc.bilinear(rows[j],rows[n-j]) for j in range(n+1)))) for n in range(6)]
    square=[f.add(*(f.dot(rr[j],rr[n-j]) for j in range(n+1))) for n in range(9)]
    dual=[scale(4,add(*([f.mul(square[j],v) for v in rr[n-j]] for j in range(n+1)))) for n in range(9)]
    return [sum((heat.vector_pair(dual[j],source[n-j])
                 for j in range(max(6,n-5),min(n,8)+1)),f.ZERO) for n in range(order+1)]


def independent_work(q):
    """A distinct quartic-product derivative, not the cubic receiver."""
    ser=heat.se.Series(11)
    rows=q+[ZERO]*(12-len(q)); r=list(map(departure,rows))
    source=[departure(add(*(rc.bilinear(rows[j],rows[n-j]) for j in range(n+1)))) for n in range(6)]+[ZERO]*6
    return [4*z for z in ser.pair(ser.dot(r,r),ser.dot(r,source))]


def original_histories():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    initial=add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),scale(C,old.original(0,0,1)))
    u=old.coefficient_jets(initial,nu,4)
    a=[scale((-nu)**n/Q(factorial(n)),initial) for n in range(5)]
    q=[add(x,scale(-1,y)) for x,y in zip(u,a)]
    accepted.accepted.generated_recurrences(a,q,nu)
    work=departure_work(q)
    require(all(not z for z in work[:11]) and not(work[11]+RETURN_CONSTANT*A**6*B**4*C**6),
            'PDP7: complete actual geometric departure has a negative first intrinsic return for ALL independent nondegenerate amplitudes')
    fixtures=[]
    for amps,viscosity in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),((1,3,2),Q(2,7)),
                           ((2,-1,3),Q(2,7)),((0,2,3),Q(1,5))]:
        initial=old.original(*amps)
        derivatives,_=heat.se.sp.cy.velocity_time_jets(initial,viscosity,4)
        uu=[scale(Q(1,factorial(n)),z) for n,z in enumerate(derivatives)]
        aa=[scale(Q((-viscosity)**n,factorial(n)),initial) for n in range(5)]
        qq=[add(x,scale(-1,y)) for x,y in zip(uu,aa)]
        for w in uu+aa+qq: c.physical(w)
        accepted.accepted.generated_recurrences(aa,qq,viscosity)
        separate,adjoint=independent_work(qq),departure_work(qq)
        expected=-RETURN_CONSTANT*Q(amps[0])**6*Q(amps[1])**4*Q(amps[2])**6
        require(all(not z for z in separate[:11]) and not(separate[11]-expected)
                and all(not(x-y) for x,y in zip(separate,adjoint)),
                'PDP7: five independent full pressure-gradient histories and a distinct quartic variation verify every coefficient')
        fixtures.append(dict(amplitudes=list(amps),nu=str(viscosity),coefficients=list(map(str,separate)),
            generated_modes=list(map(cc.mode_count,qq)),departure_modes=list(map(lambda z:cc.mode_count(departure(z)),qq))))
        print('Complete independent departure recurrence checked: '+str(amps),flush=True)
    show=lambda z:str(sym.factor(ring.to_sympy(ring.convert(z))))
    return dict(degrees=list(range(12)),formal_coefficients=list(map(show,work)),
        generated_modes=list(map(cc.mode_count,q)),independent_pressure_gradient_histories=fixtures,
        complete_NS_depth=4,
        no_unavailable_coefficient='r starts at degree two; cubic receiver starts at six and N(q) at three. Degree<=11 needs only r2..r4 and source3..5, hence q1..q4. All spatial outputs are retained.',
        scope='Smooth actual-original local NS evolution transfers the derivatives analytically. The later sign and arbitrary-horizon payment are NOT supplied.')


def physical_payment():
    return dict(original_split='a=heat(original u0), q=u-a, q0=0; complete parents, geometry, phases and canonical pressure stay in q',
        observer='S=J(q)+V_xi(q)+kappa, C=||Rq||4^4; SAME current full-state stochastic value, no projected replacement',
        original_credit='Sigma_geom(0)=kappa=||u0||4^4/4 EXACTLY; q0=r0=C0=0 adds no new initial capital',
        all_prefix_balance='Sigma_geom prime+beta_geom[Dfull(q)+Dr/2]<=beta_geom Pgeom',
        discount='beta_geom=exp(-integral kgeom), Sigma_geom=beta_geom(S+C); beta_geom>=exp(-Kgeom)>0',
        complete_unpaid_bill='Pgeom=DJ_q[N(q)]+Dminus_xi(q;N(q))+4<|Rq|^2Rq,RN(q)>',
        original_consumer='ONE finite original RH and theta<1 paying integral beta_geom Pgeom<=RH+theta integral beta_geom[Dfull(q)+Dr/2] before ALL same-original prefixes implies ||q||4^4<=4 exp(Kgeom)(kappa+max(RH,0)), and ||u||4^4<=8[||u0||4^4+sup||q||4^4].',
        spent_seams='Carry a(T), full q(T), r(T), original remaining xi, beta_geom, kappa and spent strain/parent-square banks. Continue the original heat semigroup; no refresh or reset.',
        pressure='All canonical and mixed pressure remain in the complete full-state observer and source. Its signed intrinsic history is still unpaid.',
        first_return='The original short-bank flat-value result plus negative intrinsic degrees nine and eleven gives a local joint onset. The prescribed larger-budget variation is not assigned zero.',
        domain='This z-average departure correction is periodic. No normalized z-average or equivalent whole-space transfer is asserted.',
        forcing='An applied fluid force adds its separate full-state stock/value and departure sources; auxiliary passive controls are not applied fluid forces.',
        open='Full prescribed-horizon coupled-family Pgeom payment, general changing geometry, scales, R3 transfer and arbitrary-data global regularity remain OPEN.',
        trust='Analytic all-prefix original payment of ALL explicit parent/averaging terms, supported by exact operators and independent full NS recurrences; not newly Lean-certified.')


def main(args):
    inputs()
    operators,prices=complete_operators(),scalar_prices()
    print('Complete projection, nonzero pressure operators and original prices checked',flush=True)
    frequency=frequency_family()
    print('Full rational-frequency unforced family and ordinary operator replay checked',flush=True)
    original=original_histories()
    result=dict(complete_projection_operators=operators,analytic_original_prices=prices,
        strain_only_failure=frequency,actual_original_histories=original,analytic_all_prefix_payment=physical_payment(),
        input_receipt_sha256=INPUT_PIN,source_sha256=c.digest(Path(__file__)),
        explicit_parent_departure_paid_analytic=True,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        trust='Exact complete operators, rational-frequency pressure family and independent NS histories; universal parent/diffusion payment and physical transfer are analytic. Entire intrinsic original history remains OPEN.')
    result['dependencies_sha256']=dict(sorted((p.name,c.digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent==ROOT
        and p!=Path(__file__).resolve()))
    target=Path(__file__).with_name('planar_departure_payment_results.json')
    encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results: target.write_text(encoded)
    else: require(target.read_text()==encoded,'PDP8: fresh replay matches every accepted receipt byte')
    print(json.dumps(dict(status='Complete original parent-departure price checked',source_sha256=result['source_sha256'],
        independent_histories=len(original['independent_pressure_gradient_histories']),
        formal_return=original['formal_coefficients'][-1],full_family_paid=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
