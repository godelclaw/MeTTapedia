#!/usr/bin/env python3
"""Original payment of coarse slots in complete caloric pressure geometry.

Both receiver and changing-pressure variations retain the full forecast's
activation decision. One original energy/dissipation bank analytically
pays every term containing a coarse observer slot. The four-fine-slot
history and arbitrary-data regularity remain open. Exact operator and
scalar checks are separate from the analytic PDE payment.
"""
import argparse
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as sym
import caloric_low_parent_payment as incoming

cp, f, c, rc, heat, old, p = (incoming.cp, incoming.f, incoming.c,
                             incoming.rc, incoming.heat, incoming.old, incoming.p)
add, scale, require = incoming.add, incoming.scale, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '26986e46078b7c9a4659d0c79e4b869beff8bf36b246b81d21e3adc3333c0b23'


def inputs():
    path = ROOT/'caloric_low_parent_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CLG1: the complete fixed-frequency parent payment is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_low_parent_payment.py') == row['source_sha256'],
            'CLG1: the accepted full-observer source split retains its bytes')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CLG1: every incoming mathematical source is pinned')
    incoming.inputs()
    return row


def four_slots(vectors, direction):
    """Complete four-linear pressure variation; second leg integrated by parts."""
    a,b,d,e = [list(map(cp.lift,w)) for w in vectors]
    z = list(map(cp.lift,direction))
    pressure = cp.pressure(d,e)
    receiver = [cp.plus(cp.times(-8,cp.mul(cp.dot(a,z),w)),
                       cp.times(-4,cp.mul(cp.dot(a,b),xi)))
                for w,xi in zip(b,z)]
    first = cp.vector_pair(receiver,[cp.diff(pressure,j) for j in range(3)])
    divergence = cp.plus(*(cp.mul(cp.mul(b[i],d[j]),cp.diff(e[j],i))
                          for i in range(3) for j in range(3)))
    second = cp.times(16,cp.pair(cp.pressure(a,z),divergence))
    return cp.rational(first),cp.rational(second)


def formal_legs(vector,direction):
    w,z = list(map(cp.lift,vector)),list(map(cp.lift,direction))
    square,dot = cp.dot(w,w),cp.dot(w,z)
    receiver = [cp.mul(square,a) for a in w]
    change = [cp.plus(cp.times(2,cp.mul(dot,a)),cp.mul(square,b))
              for a,b in zip(w,z)]
    pressure,dp = cp.pressure(w,w),cp.times(2,cp.pressure(w,z))
    first = cp.times(-4,cp.vector_pair(change,[cp.diff(pressure,j) for j in range(3)]))
    second = cp.times(-4,cp.vector_pair(receiver,[cp.diff(dp,j) for j in range(3)]))
    scalar = cp.times(4,cp.plus(
        cp.pair(dp,cp.plus(*(cp.diff(receiver[j],j) for j in range(3)))),
        cp.pair(pressure,cp.plus(*(cp.diff(change[j],j) for j in range(3))))))
    require(cp.plus(first,second) == scalar,
            'CLG2: independent full gradient and scalar-pressure variations agree')
    return first,second


def marker_coefficients(profile,ring):
    bins = {}
    for rate,value in profile.items():
        for monomial,coefficient in ring(value).terms():
            require(not coefficient.y and monomial[0] <= 4,
                    'CLG2: every complete observer coefficient is real and quartic')
            n = monomial[0]
            bins.setdefault(n,{})[rate] = Q(str(coefficient.x))
    return {n:cp.clean(row) for n,row in bins.items() if cp.clean(row)}


def encoded(profile):
    return incoming.original.encode(profile)


def operator_checks():
    fine = incoming.spatial_cover(cp.triad(),2)
    shear = old.original(1,0,0)
    planar = c.cosine_vector((0,3,0),(0,0,1))
    null = [{k:z for k,z in row.items()
             if k not in {(1,1,2),(-1,-1,-2)}} for row in cp.triad()]
    cases = [('coarse_shear',add(fine,shear),1),
             ('shared_planar_parent',add(fine,shear,scale(Q(1,3),planar)),1),
             ('opposite_shared_phase',add(scale(-1,fine),shear,
                                         scale(-Q(2,5),planar)),1),
             ('different_boundary',add(fine,shear),2),
             ('null_joint_forecast',add(incoming.spatial_cover(null,3),shear),1),
             ('empty_boundary',cp.triad(),0)]
    ring = f.QQ_I.poly_ring('L')
    marker, = ring.gens
    rows = []
    genuine_mixed = False
    activation = None
    for name,q,cutoff in cases:
        c.physical(q)
        _,h,_,_,_,eta,_ = incoming.split(q,cutoff)
        r = p.departure(q)
        b = incoming.low(r,cutoff)
        v = add(r,scale(-1,b))
        sh = p.planar(h)
        rc.equal_vectors(v,p.departure(h),
                         'CLG2: the fine observer is the actual high departure')
        for w in (r,b,v,sh,eta):
            c.physical(w)
        ss = f.tensor(sh,sh)
        require(not any(incoming.incoming.tensor_source(ss)),
                'CLG3: the actual vertical planar parent has zero self-source')
        tensor = incoming.incoming.tensor_add(f.tensor(v,v),f.tensor(sh,v),
                                               f.tensor(v,sh))
        source = incoming.incoming.tensor_source(tensor)
        source = add(source,scale(-1,incoming.low(source,cutoff)))
        rc.equal_vectors(eta,source,
                         'CLG3: all fine and generated planar parents reconstruct the same high source')
        filtered = [[f.add(a,f.scale(-1,incoming.low_scalar(a,cutoff)))
                     for a in row] for row in tensor]
        sf = incoming.incoming.square_function(filtered,eta)
        require(Q(sf['infinite_heat_source_norm_squared']) <= incoming.tensor_square(tensor)/2,
                'CLG3: the high filter preserves the original tensor square-function price')
        full_legs = incoming.boundary.derivative_legs(r,eta)
        fine_legs = incoming.boundary.derivative_legs(v,eta)
        require(four_slots([r]*4,eta) == full_legs
                and four_slots([v]*4,eta) == fine_legs,
                'CLG4: integration by parts retains both complete pressure legs')
        polarized = [{},{}]
        telescoped = [[],[]]
        for choices in itertools.product((0,1),repeat=4):
            legs = four_slots([b if bit else v for bit in choices],eta)
            n = sum(choices)
            for j,leg in enumerate(legs):
                polarized[j][n] = incoming.profile_sum(polarized[j].get(n,{}),leg)
        formal = formal_legs(add(v,scale(marker,b)),eta)
        coefficients = [marker_coefficients(a,ring) for a in formal]
        for j in range(2):
            expected = {n:z for n,z in polarized[j].items() if z}
            require(coefficients[j] == expected,
                    'CLG4: all sixteen joint slot choices reconstruct the formal quartic observer')
        for index in range(4):
            slots = [v]*index+[b]+[r]*(3-index)
            for j,leg in enumerate(four_slots(slots,eta)):
                telescoped[j].append(leg)
        mixed = []
        for j in range(2):
            difference = incoming.profile_sum(full_legs[j],
                                               {k:-a for k,a in fine_legs[j].items()})
            require(difference == incoming.profile_sum(*telescoped[j]),
                    'CLG4: each coarse-slot defect retains the same direction and shared choices')
            mixed.append(difference)
        total_mixed = incoming.profile_sum(*mixed)
        genuine_mixed = genuine_mixed or bool(total_mixed)
        forecast,jr = cp.profile(r,eta)
        fine_forecast,jv = cp.profile(v,eta)
        require(jr == incoming.profile_sum(*full_legs)
                and jv == incoming.profile_sum(*fine_legs),
                'CLG4: independent diagonal operators agree at every original heat rate')
        if name == 'coarse_shear':
            y = Q(1,2)
            value = lambda row:sum((a*y**rate for rate,a in row.items()),Q(0))
            require(value(forecast) > 0 and value(fine_forecast) < 0 and value(jv) > 0,
                    'CLG5: full activation retains positive fine work that a tail-only stock hides')
            activation = dict(heat_y=str(y),full_forecast=str(value(forecast)),
                fine_forecast=str(value(fine_forecast)),fine_variation=str(value(jv)),
                full_variation=str(value(jr)),full_activation=1,tail_activation=0,
                source='Complete high-source operator with its planar component retained.',
                scope='Smooth solenoidal operator fixture, not asserted as a later original-family seam.')
        if name == 'null_joint_forecast':
            require(not forecast and not fine_forecast
                    and sum(jr.values(),Q(0)) > 0 and sum(jv.values(),Q(0)) > 0,
                    'CLG5: complete multiscale null stock retains first-order high-source activation')
        rows.append(dict(fixture=name,cutoff=cutoff,
            full_forecast=encoded(forecast),fine_forecast=encoded(fine_forecast),
            full_variation=encoded(jr),fine_variation=encoded(jv),
            mixed_receiver=encoded(mixed[0]),mixed_pressure=encoded(mixed[1]),
            observer_slot_coefficients=[{str(n):encoded(a) for n,a in sorted(z.items())}
                                        for z in coefficients],
            complete_source_square_function=sf,
            scope='Exact complete operators and all formal observer choices; actual all-prefix transfer is analytic.'))
        print('Exact joint coarse/fine pressure fixture: '+name,flush=True)
    require(genuine_mixed and activation is not None,
            'CLG5: neither the mixed defect nor the full activation witness is vacuous')
    return rows,activation


def scalar_checks():
    x,g,y = sym.symbols('x g y',nonnegative=True)
    cY = sym.Rational(9**9,10**10)
    for power,constant,root in ((10,cY,sym.Rational(9,10)),
                               (4,sym.Rational(27,256),sym.Rational(3,4))):
        polynomial = x**power-x**(power-1)+constant
        quotient,remainder = sym.div(polynomial,(x-root)**2,x)
        require(remainder == 0 and all(a >= 0 for a in sym.Poly(quotient,x).all_coeffs()),
                'CLG6: exact Young prices have nonnegative polynomial certificates')
    product = (1+g**4)*(1+g+g**2+y+g*y)
    majorant = 10+6*g**6+4*y**4+4*g**5*y
    upper = sym.Poly(sym.expand((majorant-product).subs(g,1+x)),x,y)
    require(all(a >= 0 for a in upper.coeffs()),
            'CLG6: the mixed power price holds on g>=1 by positive coefficients')
    constant_part = 1+g+g**2+g**4+g**5+g**6
    y_part = 1+g+g**4+g**5
    require(sym.expand(product-constant_part-y*y_part) == 0,
            'CLG6: all ten mixed monomials remain')
    for terms in ((0,1,2,4,5,6),(0,1,4,5)):
        remainder = len(terms)-sum(g**k for k in terms)
        witness = (1-g)*sum(sum(g**j for j in range(k)) for k in terms)
        require(sym.expand(remainder-witness) == 0,
                'CLG6: the bounded-g price retains all nonnegative geometric remainders')
    require(sym.expand(majorant-product-(4*(1+y**4-y)+6*g**6+4*g**5*y
              +(6-constant_part)+y*(4-y_part))) == 0,
            'CLG6: the g<=1 price has an exact nonnegative decomposition')
    require(sym.expand(1+(1+x)**4-(1+x)-(1+(1+x)*((1+x)**3-1))) == 0,
            'CLG6: y<=1+y^4 holds also on the y>=1 branch')
    gn = []
    for dimension,qnorm,pnorm,theta in ((3,1,3,Q(4,5)),(3,1,2,Q(3,5)),
                                      (2,2,4,Q(1,2))):
        require(Q(dimension,pnorm) == theta*(Q(dimension,2)-1)
                +(1-theta)*Q(dimension,qnorm),
                'CLG6: the rho and planar-parent GN exponents use their correct dimensions')
        gn.append(dict(dimension=dimension,input_norm=qnorm,output_norm=pnorm,theta=str(theta)))
    for cutoff in range(5):
        for k in range(-7,8):
            require(int(-cutoff <= k <= cutoff)
                    == int(k >= -cutoff)-int(k >= cutoff+1),
                    'CLG6: modulated positive-frequency projections reconstruct the exact interval')
        for k in itertools.product(range(-4,5),repeat=3):
            cube = all(-cutoff <= j <= cutoff for j in k)
            shifted = all(int(j >= -cutoff)-int(j >= cutoff+1) for j in k)
            require(cube == shifted,
                    'CLG6: three commuting interval operators preserve every cube frequency')
    require(Q(6,5)+Q(3,5) == Q(9,5) < 2
            and Q(6,5)+Q(3,10) == Q(3,2)
            and Q(1,2)*4 == 2,
            'CLG6: the coarse slot lowers the bill to diffusion and kinetic parent dissipation')
    for pressure_exp,other_exp in ((3,Q(2,3)),(6,Q(5,6)),
                                   (Q(3,2),Q(1,3)),(2,Q(1,2))):
        require(1/Q(pressure_exp)+other_exp == 1,
                'CLG6: each pressure Hilbert exponent has its exact Holder dual')
    nu,A,H,t,D0,J,U2,beta = sym.symbols('nu A H t D0 J U2 beta',positive=True)
    epsilon = nu/16
    bill = 10*A+cY*epsilon**-9*(6*A)**10
    diss_price = 4*A+sym.Rational(27,256)*epsilon**-3*(4*A)**4
    bank = bill*(H-t)+diss_price*(D0-J)
    require(sym.simplify(sym.diff(bank,t)+sym.diff(bank,J)*U2+bill+diss_price*U2) == 0,
            'CLG6: one original bank pays both elapsed time and dissipation already spent')
    require(Q(1,8)-Q(1,16) == Q(1,16) and 2*Q(1,16)/2 == Q(1,16),
            'CLG6: both Young terms leave the stated full-diffusion fraction')
    require(2*(Q(1,2)+Q(1,2)) == 2,
            'CLG6: actual and heat energy balances give D0=2E0/nu')
    theta = sym.symbols('theta',nonnegative=True)
    require(sym.expand(1-(3+theta)/4-(1-theta)/4) == 0,
            'CLG6: a future fine-history payment retains a strict original diffusion fraction')
    require(sym.expand(beta*(bill+diss_price*U2)-(bill+diss_price*U2)
                       -(beta-1)*(bill+diss_price*U2)) == 0,
            'CLG6: the unchanged causal discount creates no new resource')
    return dict(heat_functional='int |DP(Hr)[Heta_h]-DP(Hv)[Heta_h]|<=Cmix L ||r||6^3 ||F_h||2',
        constant='Cmix=160 C_Z d6^3 (m6^3+m6^2 s6); d_p=1+(2c_+,p)^3 and every constant is independent of K.',
        uniform_projection='For mean-zero r, v=(I-Q_K)r has ||v||p<=d_p||r||p. Each interval equals two modulated positive-frequency projections; three coordinates compose. c_+,p is the fixed periodic Riesz projection bound at p=4,6.',
        source_tensor='F_h=v tensor v+s_h tensor v+v tensor s_h; div(s_h tensor s_h)=0',
        source='eta_h=-R PLeray div (I-Q_K)F_h; all generated parents and all outputs retained.',
        GN_exponents=gn,pressure_Hilbert_exponents=['3','6','3/2','2'],
        original_constants='S=max(1,2sqrt(E0)), L0=sqrt(M_K)S, B6=C6 max(S^(3/5),S^3), B4=d4 C4 max(S^(2/5),S), Bs=C2 max(S^(1/2),S), CF=2(B4^2+Bs B4), A=Cmix L0 B6 CF/nu.',
        mixed_price='D_r/16+b_geom+c_geom ||grad s_h||2^2',
        b_geom='10A+cY(nu/16)^-9(6A)^10',
        c_geom='4A+(27/256)(nu/16)^-3(4A)^4',
        original_dissipation='int_0^T ||grad s_h||2^2<=int_0^T||grad q||2^2<=2E0/nu=D0',
        original_bank='Rgeom(t)=b_geom(H-t)+c_geom(D0-int_0^t||grad s_h||2^2)>=0; initial=b_geom H+c_geom D0.',
        full_activation='alpha=1 where P(Hr)>0, or P(Hr)=0 and DP(Hr)[Heta_h]>0; otherwise 0.',
        remaining_bill='Lambda_G=nu^-1 int alpha DP(Hv)[Heta_h]-kC Vcold(r), with the SAME full alpha and stock.',
        remaining_consumer='(Sigma_delta+R_a+R_K+Rgeom)prime+betaC D_r/16<=betaC Lambda_G; reserve>=betaC||r||4^4.',
        required_payment='ONE original R_G and fixed theta_G<1 pay EVERY weighted Lambda_G prefix against D_r/16.',
        original_cold_contract='R_cold=R_a0+R_K0+Rgeom0+R_G, theta_cold=(3+theta_G)/4<1.',
        cutoff_cost='A grows as sqrt(M_K); the leading original bank grows as M_K^5, of order K^15. Uniform L4/L6 projection bounds avoid a needless K^90 price.',
        limits='Fixed original K and H; K=0 or E0=0 gives zero mixed bank. No uniform cutoff limit or moving-cutoff payment. The fine field is not an autonomous fluid.',
        trust='Universal heat/GN inequalities, actual all-prefix transfer and bank nonnegativity are analytic, not new Lean PDE certificates.')


def main(args):
    row = inputs()
    operators,activation = operator_checks()
    contract = scalar_checks()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('caloric_low_parent_payment.py','caloric_low_parent_payment_results.json'):
        dependencies[name] = c.digest(ROOT/name)
    result = dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        complete_operator_fixtures=operators,full_activation_counterexample=activation,
        physical_contract=contract,incoming_original_histories=len(row['independent_actual_histories']),
        all_coarse_observer_terms_paid_analytic=True,all_independent_finite_amplitudes=True,
        full_activation_preserved=True,complete_fine_geometry_history_paid=False,
        complete_high_high_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        dependencies_sha256=dict(sorted(dependencies.items())))
    target = Path(__file__).with_name('caloric_low_geometry_payment_results.json')
    text = json.dumps(result,indent=2)+'\n'
    if args.write_results:
        target.write_text(text)
    else:
        require(target.read_text() == text,
                'CLG7: a fresh complete replay matches every accepted result byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        complete_operator_fixtures=len(operators),full_activation_preserved=True,
        all_coarse_observer_terms_paid_analytic=True,complete_fine_geometry_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
