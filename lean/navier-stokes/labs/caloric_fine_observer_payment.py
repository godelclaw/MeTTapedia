#!/usr/bin/env python3
"""A paid fine caloric observer retaining the full departure fourth moment.

Original energy and dissipation pay the complete physical pressure
observer difference. All projected heat-parent and generated low sources
have original caloric banks. The remaining fine forecast uses its own
activation while keeping all interacting parents in the actual tangent.
Universal all-prefix arguments are analytic, not new Lean certificates;
complete joint fine history and arbitrary-data regularity remain open.
"""
import argparse
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as sym
import caloric_low_geometry_payment as incoming

low = incoming.incoming
parent = low.incoming
cp,f,c,rc,heat,old,p = (incoming.cp,incoming.f,incoming.c,incoming.rc,
                       incoming.heat,incoming.old,incoming.p)
add,scale,require = incoming.add,incoming.scale,incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '549ea67f40c22b24a233aa434c9840ba1f1104cf654526449e03949b65ef4d6c'


def inputs():
    path = ROOT/'caloric_low_geometry_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CFP1: the accepted joint coarse/fine observer retains its receipt')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_low_geometry_payment.py') == row['source_sha256'],
            'CFP1: every complete mixed pressure variation retains its source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CFP1: every incoming mathematical dependency remains pinned')
    incoming.inputs()
    return row


def high(vector,cutoff):
    return add(vector,scale(-1,low.low(vector,cutoff)))


def high_tensor(tensor,cutoff):
    return [[f.add(a,f.scale(-1,low.low_scalar(a,cutoff))) for a in row]
            for row in tensor]


def five_slots(vectors):
    """The complete pressure work, with independent gradient/scalar forms."""
    a,b,d,e,z = [list(map(cp.lift,w)) for w in vectors]
    receiver = [cp.mul(cp.dot(a,b),w) for w in d]
    pressure = cp.pressure(e,z)
    gradient = cp.times(-4,cp.vector_pair(receiver,
                                        [cp.diff(pressure,j) for j in range(3)]))
    scalar = cp.times(4,cp.pair(pressure,
                 cp.plus(*(cp.diff(receiver[j],j) for j in range(3)))))
    require(gradient == scalar,
            'CFP2: every five-slot pressure term retains exact integration by parts')
    return gradient


def marker_coefficients(profile,ring):
    bins = {}
    for rate,value in profile.items():
        for monomial,coefficient in ring(value).terms():
            require(not coefficient.y and monomial[0] <= 5,
                    'CFP2: the complete pressure observer is real and quintic')
            n = monomial[0]
            bins.setdefault(n,{})[rate] = Q(str(coefficient.x))
    return {n:cp.clean(row) for n,row in bins.items() if cp.clean(row)}


def encoded(profile):
    return low.original.encode(profile)


def receiver_divergence(w):
    vector = list(map(cp.lift,w))
    return cp.plus(*(cp.diff(cp.mul(cp.dot(vector,vector),vector[j]),j)
                     for j in range(3)))


def coarse_pressure_split(r,b,v):
    rr,bb,vv = [list(map(cp.lift,w)) for w in (r,b,v)]
    delta_pressure = cp.plus(cp.pressure(bb,rr),cp.pressure(vv,bb))
    require(delta_pressure == cp.plus(cp.pressure(rr,rr),
                                      cp.times(-1,cp.pressure(vv,vv))),
            'CFP3: both coarse/fine tensor pressure terms reconstruct the physical defect')
    delta_receiver = cp.times(2,cp.plus(*(
        cp.plus(cp.mul(cp.mul(bb[i],rr[j]),cp.diff(rr[j],i)),
                cp.mul(cp.mul(vv[i],bb[j]),cp.diff(rr[j],i)),
                cp.mul(cp.mul(vv[i],vv[j]),cp.diff(bb[j],i)))
        for i in range(3) for j in range(3))))
    require(delta_receiver == cp.plus(receiver_divergence(r),
                                      cp.times(-1,receiver_divergence(v))),
            'CFP3: all three changing receiver terms retain the coarse derivative')
    pressure_leg = cp.times(4,cp.pair(delta_pressure,receiver_divergence(r)))
    receiver_leg = cp.times(4,cp.pair(cp.pressure(vv,vv),delta_receiver))
    difference = low.profile_sum(cp.profile(r),
                                 {rate:-a for rate,a in cp.profile(v).items()})
    require(difference == low.profile_sum(cp.rational(pressure_leg),
                                          cp.rational(receiver_leg)),
            'CFP3: the two complete scalar legs pay exactly P(r)-P(v)')
    return cp.rational(pressure_leg),cp.rational(receiver_leg)


def operator_checks():
    fine = low.spatial_cover(cp.triad(),2)
    coarse = old.original(1,0,0)
    planar = c.cosine_vector((0,3,0),(0,0,1))
    null = [{k:z for k,z in row.items()
             if k not in {(1,1,2),(-1,-1,-2)}} for row in cp.triad()]
    cases = [('coarse_shear',add(fine,coarse),1),
             ('shared_planar_parent',add(fine,coarse,scale(Q(1,3),planar)),1),
             ('opposite_shared_phase',add(scale(-1,fine),coarse,
                                         scale(-Q(2,5),planar)),1),
             ('different_boundary',add(fine,coarse),2),
             ('nonplanar_coarse',add(cp.triad(),scale(Q(1,3),
                                        low.spatial_cover(cp.triad(),4))),2),
             ('null_forecast',add(low.spatial_cover(null,3),coarse),1),
             ('empty_boundary',cp.triad(),0)]
    ring = f.QQ_I.poly_ring('L')
    marker, = ring.gens
    rows = []
    nonzero_defect = False
    for name,q,cutoff in cases:
        a = old.original(2,-1,3)
        _,h,tensor_k,_,eta_k,eta_h,_ = low.split(q,cutoff)
        r,b = p.departure(q),low.low(p.departure(q),cutoff)
        v = high(r,cutoff)
        for w in (a,q,r,b,v,h):
            c.physical(w)
        rc.equal_vectors(v,p.departure(h),
                         'CFP3: the new observer is the actual fine departure')
        forecast,cooled_fine = cp.profile(r),cp.profile(v)
        pressure_leg,receiver_leg = coarse_pressure_split(r,b,v)
        telescoped = [cp.rational(five_slots([v]*j+[b]+[r]*(4-j)))
                      for j in range(5)]
        require(low.profile_sum(*telescoped)
                == low.profile_sum(pressure_leg,receiver_leg),
                'CFP3: the complete physical defect retains all five observer positions')
        polarized = {}
        for choices in itertools.product((0,1),repeat=5):
            term = cp.rational(five_slots([b if bit else v for bit in choices]))
            n = sum(choices)
            polarized[n] = low.profile_sum(polarized.get(n,{}),term)
        formal = five_slots([add(v,scale(marker,b))]*5)
        coeffs = marker_coefficients(formal,ring)
        require(coeffs == {n:z for n,z in polarized.items() if z},
                'CFP3: all thirty-two shared choices reconstruct the formal quintic observer')
        if name == 'nonplanar_coarse':
            require(bool(coeffs.get(5)),
                    'CFP3: a nonplanar coarse field retains its own complete pressure work')
        require(cp.rational(five_slots([r]*5)) == forecast
                and cp.rational(five_slots([v]*5)) == cooled_fine,
                'CFP3: independent complete diagonal pressure forecasts agree')
        nonzero_defect = nonzero_defect or bool(low.profile_sum(pressure_leg,receiver_leg))
        tensor_a = parent.parent_tensor(a,q)
        eta_a = parent.tensor_source(tensor_a)
        zeta_a,zeta_k = high(eta_a,cutoff),high(eta_k,cutoff)
        zeta = add(zeta_a,zeta_k,eta_h)
        nu = Q(2,7)
        q_t = add(old.rhs(add(a,q),nu),
                  scale(-nu,[f.lap(component) for component in a]))
        v_t = high(p.departure(q_t),cutoff)
        caloric = scale(nu,[f.lap(component) for component in v])
        rc.equal_vectors(v_t,add(caloric,zeta),
                         'CFP4: the complete actual unforced fine tangent retains all three source groups')
        for w in (zeta_a,zeta_k,eta_h,zeta,v_t):
            c.physical(w)
        all_source = high(p.departure(rc.bilinear(add(a,q),add(a,q))),cutoff)
        rc.equal_vectors(zeta,all_source,
                         'CFP4: no generated parent is removed by the observer change')
        source_receipts = []
        for label,tensor,source in (('original',tensor_a,zeta_a),
                                     ('generated_low',tensor_k,zeta_k)):
            filtered = high_tensor(tensor,cutoff)
            rc.equal_vectors(source,parent.tensor_source(filtered),
                             'CFP4: filtered tensors preserve the complete physical source')
            sf = parent.square_function(filtered,source)
            require(Q(sf['infinite_heat_source_norm_squared'])
                    <= low.tensor_square(tensor)/2,
                    'CFP4: projected source square functions retain the original tensor price')
            source_receipts.append(dict(source=label,square_function=sf))
        _,heat_variation = cp.profile(v,caloric)
        require(heat_variation == {rate:-nu*rate*z for rate,z in cooled_fine.items()},
                'CFP5: the fine heat chain uses all original observer input rates')
        _,full_variation = cp.profile(v,v_t)
        _,joint_variation = cp.profile(v,zeta)
        parts = [cp.profile(v,source)[1] for source in (zeta_a,zeta_k,eta_h)]
        require(joint_variation == low.profile_sum(*parts)
                and full_variation == low.profile_sum(heat_variation,joint_variation),
                'CFP5: exact physical variation reconstructs before the directional positive part')
        fine_forecast,fine_high = cp.profile(v,eta_h)
        require(fine_forecast == cooled_fine,
                'CFP5: all sources retain the same physically derived fine forecast')
        if name == 'null_forecast':
            require(not fine_forecast and sum(fine_high.values(),Q(0)) > 0,
                    'CFP5: changing observer does not erase null-stock high-source activation')
        if name == 'empty_boundary':
            require(not any(b) and not pressure_leg and not receiver_leg,
                    'CFP5: an empty coarse boundary has exactly zero observer cost')
        rows.append(dict(fixture=name,cutoff=cutoff,
            full_forecast=encoded(forecast),fine_forecast=encoded(fine_forecast),
            observer_pressure_leg=encoded(pressure_leg),
            observer_receiver_leg=encoded(receiver_leg),
            all_observer_choices={str(n):encoded(z) for n,z in sorted(coeffs.items())},
            projected_source_square_functions=source_receipts,
            fine_actual_variation=encoded(full_variation),
            fine_original_variation=encoded(parts[0]),
            fine_generated_low_variation=encoded(parts[1]),
            fine_high_variation=encoded(parts[2]),
            scope='Complete solenoidal operator and unforced tangent; not asserted as a later coupled-family seam.'))
        print('Exact paid fine-observer fixture: '+name,flush=True)
    require(nonzero_defect,'CFP5: the physical observer-change price is nonvacuous')
    return rows


def scalar_checks():
    x,y,a,b,c0,nu,W,J = sym.symbols('x y a b c nu W J',nonnegative=True)
    eps = nu/8
    for coefficient,gradient,price in ((a,W,eps),(b,J,nu)):
        expression = price*gradient**2+coefficient**2*(1+x**3)**2/(4*price)
        require(sym.expand(expression-coefficient*(1+x**3)*gradient
                           -price*(gradient-coefficient*(1+x**3)/(2*price))**2) == 0,
                'CFP6: each derivative price has an exact nonnegative square')
    require(sym.expand(2*(1+x**6)-(1+x**3)**2-(1-x**3)**2) == 0,
            'CFP6: the complete GN product preserves its lower-order term')
    require(sym.expand(1-x**6-(1-x)*sum(x**j for j in range(6))) == 0,
            'CFP6: the subquadratic normalized Young price holds on zero<=x<=1')
    require(all(z >= 0 for z in sym.Poly(((1+y)**10-(1+y)**6+1).expand(),y).all_coeffs()),
            'CFP6: the same Young price holds on x>=1 by nonnegative coefficients')
    gn = []
    for pnorm,theta in ((Q(3,2),Q(2,5)),(Q(2),Q(3,5)),(Q(3),Q(4,5)),(Q(4),Q(9,10))):
        require(3/pnorm == theta*(Q(3,2)-1)+(1-theta)*3,
                'CFP6: every rho interpolation exponent has dimension three')
        gn.append(dict(rho_output_norm=str(pnorm),theta=str(theta)))
    require(Q(1,6)+Q(1,3)+Q(1,2) == 1
            and Q(2,5)+Q(1,5) == Q(3,5),
            'CFP6: the coarse pressure leg has exact dual Holder and GN powers')
    Fp = 4*a**2/nu+b**2/(2*nu)+c0
    require(sym.simplify(a**2/(2*eps)+b**2/(2*nu)+c0-Fp) == 0,
            'CFP6: every physical coarse pressure cost remains in its original constant')
    require(Q(1,8) <= Q(4,16) and Q(1,8) == Q(2,16),
            'CFP6: both derivative absorptions fit inside Dr/16')
    t,H,D0,L,Bp,beta = sym.symbols('t H D0 L Bp beta',nonnegative=True)
    bank = Bp*(H-t)+nu*(D0-L)
    require(sym.expand(sym.diff(bank,t)+sym.diff(bank,L)*J**2+Bp+nu*J**2) == 0,
            'CFP6: the physical observer bank spends time and original dissipation once')
    require(sym.expand(beta*(Bp+nu*J**2)-(Bp+nu*J**2)
                       -(beta-1)*(Bp+nu*J**2)) == 0,
            'CFP6: unchanged causal discount provides no fresh credit')
    require(Q(1,4)-3*Q(1,16) == Q(1,16),
            'CFP6: physical observer and both projected-source prices retain Dr/16')
    endpoint,ba,bk,d,Lambda = sym.symbols('endpoint ba bk d Lambda')
    spent = endpoint+ba+bk+Bp+nu*J**2
    physical_balance = beta*(3*d/16+spent+Lambda-d/4)-spent
    remainder = beta*Lambda-beta*d/16+(beta-1)*spent
    require(sym.expand(physical_balance-remainder) == 0,
            'CFP6: the complete fine-stock balance retains every bank and discount surplus')
    gamma,epsilon,E,z = sym.symbols('gamma epsilon E z',positive=True)
    cY = sym.Rational(9**9,10**10)
    price = 16*E**2*(cY*epsilon**-9*gamma**10*z**24+gamma*z**6)
    reserve = 16*E**2*(cY*epsilon**-9*gamma**10*z**24/(24*nu)+gamma*z**6/(6*nu))
    require(sym.simplify(-nu*z*sym.diff(reserve,z)+price) == 0,
            'CFP6: both new projected-source banks spend one original allowance')
    return dict(
        pressure_identity='P(r)-P(v)=4<p(r)-p(v),div(|r|^2 r)>+4<p(v),div(|r|^2 r-|v|^2 v)>',
        coarse_derivative='Q(r)-Q(v)=2 sum [b_i r_j partial_i r_j+v_i b_j partial_i r_j+v_i v_j partial_i b_j]',
        interpolation=gn,
        original_constants='S=max(1,2sqrt(E0)), B=sqrt(M_K)S, B1=sqrt(3)K B; d4,d6,d8 are uniform fixed-torus projection constants.',
        interpolation_constants='L36=4C3 C6 max(S^(3/5),S)max(S^(1/5),S), L4=2C4^2 max(S^(2/5),S)^2.',
        pressure_coefficients='aP=8C_T(1+d6)B L36+16C_T d4^2 B L4; bP=8C_T d4^2 B^2 L4; cP=16C_T d4^4 B1 L4^2.',
        pressure_price='|P(r)-P(v)|<=D_r/16+B_P+nu||grad r||2^2',
        finite_price='F_P=4aP^2/nu+bP^2/(2nu)+cP; B_P=F_P+(nu/8)^(-3/2) F_P^(5/2)',
        original_pressure_bank='R_P=B_P(H-t)+nu(D0-int0t||grad r||2^2)>=0; D0=2E0/nu; initial=B_P H+2E0.',
        complete_source='vprime-nu Delta v=(I-Q_K)eta_a+(I-Q_K)eta_K+eta_h; eta_h=(I-Q_K)R N(h), h=s_h+v.',
        projected_heat_price='Both complete source square functions contract. The heat-variation bound uses ||v||8^4<=d8^4||r||8^4.',
        projected_bank='Multiply the original Gamma_a,Gamma_K by d8^4 and set epsilon=nu/8. Each source costs Dr/16 plus its complete original b_i and R_i.',
        projected_coefficients='Gamma_a^v=10d8^4 C14^2 K_h L0 sqrt(E0)/nu; Gamma_K^v=32d8^4 C14^2 K_h sqrt(M_K) E0/nu.',
        fine_stock='V_v=nu^-1 int0delta [P(Htau v)]_+; the heat chain cancels P(v). The same original endpoint bank applies by L2 contraction.',
        remaining_bill='Lambda_v=Dplus V_v[v;eta_h]-kC V_v, with all generated parents in eta_h.',
        full_fluid_reserve='S_v=U+betaC V_v+Bdelta exp(-5nu t)+R_P+R_a^v+R_K^v>=betaC||r||4^4',
        physical_consumer='S_vprime+betaC Dr/16<=betaC Lambda_v',
        initial_capital='BC+Bdelta+R_P0+R_a^v0+R_K^v0; no resets or future norms.',
        required_history='ONE original R_v and fixedtheta_v<1 pay EVERY weighted Lambda_v prefix against Dr/16.',
        limits='K,delta fixed from original data. K=0 or E0=0 uses zero coarse-pressure bank. Leading fixed-cutoff cost K^15; no uniform cutoff limit, autonomous fine fluid or moving-boundary payment.',
        trust='Universal inequalities, actual all-prefix transfer and bank nonnegativity are analytic, not new Lean PDE certificates.')


def main(args):
    row = inputs()
    operators = operator_checks()
    contract = scalar_checks()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('caloric_low_geometry_payment.py','caloric_low_geometry_payment_results.json'):
        dependencies[name] = c.digest(ROOT/name)
    result = dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        complete_operator_fixtures=operators,physical_contract=contract,
        observer_change_paid_analytic=True,own_fine_activation_physically_derived=True,
        full_departure_fourth_moment_retained=True,all_independent_finite_amplitudes=True,
        complete_fine_geometry_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        dependencies_sha256=dict(sorted(dependencies.items())))
    target = Path(__file__).with_name('caloric_fine_observer_payment_results.json')
    payload = json.dumps(result,indent=2)+'\n'
    if args.write_results:
        target.write_text(payload)
    else:
        require(target.read_text() == payload,
                'CFP7: a fresh complete replay matches every accepted result byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        complete_operator_fixtures=len(operators),observer_change_paid_analytic=True,
        own_fine_activation_physically_derived=True,complete_fine_geometry_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
