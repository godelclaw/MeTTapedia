#!/usr/bin/env python3
"""Complete unforced pressure activation can be positive in every frame.

An exact periodic seed has zero directional pressure work but a positive
trace of its complete physical derivative. A positive two-orbit rotation
average makes that derivative isotropic. Even solenoidal localization and
separation of rotated copies transfer the calculation analytically to one
whole-space unforced local evolution. Pressure activation then persists
in every component frame. Localization, separation and PDE remainders are
analytic, not numerical enclosures or new Lean certificates. A finite
original-data history allowance and arbitrary-data regularity remain open.
"""
import argparse
import json
from itertools import permutations, product
from pathlib import Path

import sympy as sym
import physical_joint_pressure_frame as incoming

f, rc, heat, base = incoming.f, incoming.rc, incoming.heat, incoming.base
Q, add, scale, require = incoming.Q, incoming.add, incoming.scale, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '149e10a76d6af531e3e76719cd936ae7b6c5c7979a20edf61f0f186bdd99c069'
NORMAL = sym.Matrix(sym.symbols('n0:3', real=True))
MIXED_FRAME = sym.Matrix([[-sym.Rational(2,3), sym.Rational(2,15), sym.Rational(11,15)],
                        [sym.Rational(2,3), -sym.Rational(1,3), sym.Rational(2,3)],
                        [sym.Rational(1,3), sym.Rational(14,15), sym.Rational(2,15)]])


def inputs():
    path = ROOT/'physical_joint_pressure_frame_results.json'
    require(incoming.incoming.c.digest(path) == INPUT_PIN,
            'IPA1: the causal joint frame and its physical remainder retain their receipt')
    row = json.loads(path.read_text())
    require(incoming.incoming.c.digest(ROOT/'physical_joint_pressure_frame.py') == row['source_sha256'],
            'IPA1: the complete directional pressure calculus retains its source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and incoming.incoming.c.digest(ROOT/name) == pin,
                'IPA1: every incoming physical source and receipt is unchanged')
    incoming.inputs()
    return row


def encoded(table):
    return {str(k):incoming.show(v) for k,v in sorted(table.items())}


def form(table):
    return sym.expand(sum(sym.Rational(incoming.show(value))*sym.prod(NORMAL[i]**powers[i]
                         for i in range(3)) for powers,value in table.items()))


def diagonal_sum(poly):
    result = sym.Poly(poly,*NORMAL)
    return sum(result.coeff_monomial(NORMAL[i]**4) for i in range(3))


def double_trace(poly):
    result = sym.Poly(poly,*NORMAL)
    return diagonal_sum(poly)+sum(result.coeff_monomial(NORMAL[i]**2*NORMAL[j]**2)/3
                                 for i in range(3) for j in range(i+1,3))


def rotated(poly,rotation):
    return sym.expand(poly.subs(dict(zip(NORMAL,rotation.T*NORMAL)),simultaneous=True))


def cubic_rotations():
    result = []
    for permutation in permutations(range(3)):
        for signs in product((-1,1),repeat=3):
            matrix = sym.zeros(3)
            for i in range(3): matrix[i,permutation[i]] = signs[i]
            if matrix.det() == 1: result.append(matrix)
    require(len(result) == 24 and all(g.T*g == sym.eye(3) for g in result),
            'IPA3: the physical cubic orbit has twenty-four proper rotations')
    return result


def cubic_average(poly,group):
    return sym.expand(sum(rotated(poly,g) for g in group)/len(group))


def cubic_law(group):
    fourth = sum(n**4 for n in NORMAL)
    mixed = sum(NORMAL[i]**2*NORMAL[j]**2 for i in range(3) for j in range(i+1,3))
    for powers in product(range(5),repeat=3):
        if sum(powers) != 4: continue
        monomial = sym.prod(NORMAL[i]**powers[i] for i in range(3))
        S,K = diagonal_sum(monomial),double_trace(monomial)
        require(sym.expand(cubic_average(monomial,group)-S*fourth/3-(K-S)*mixed) == 0,
                'IPA3: every quartic tensor has the exact same cubic-orbit reduction')
    return dict(universal_law='average_G R(G^T n)=(S(R)/3)sum n_i^4+(trace(R)-S(R))sum_(i<j)n_i^2 n_j^2',
                group_size=24,meaning='Physical whole-space rotations after localization; no arbitrary periodic lattice rotation is asserted.')


def periodic_seed():
    w = add(incoming.incoming.c.cosine_vector((1,0,1),(1,2,-1)),
            incoming.incoming.c.cosine_vector((0,2,1),(3,1,-2)))
    incoming.incoming.c.physical(w)
    inverted = [{tuple(-x for x in k):value for k,value in row.items()} for row in w]
    rc.equal_vectors(w,inverted,'IPA2: spatial inversion preserves the complete initial velocity')
    require(not incoming.pressure_tensor(w),
            'IPA2: every directional pressure work vanishes at this actual datum')
    ring_heat=f.QQ_I.poly_ring('y');y=ring_heat.gens[0]
    cooled=[{k:value*y**sum(x*x for x in k) for k,value in row.items()} for row in w]
    require(not incoming.pressure_tensor(cooled),
            'IPA2: every heat time and direction retain the full null pressure forecast')
    imaginary = f.QQ_I.dtype(0,1)
    potential = [dict() for _ in range(3)]
    for k in set().union(*(row.keys() for row in w)):
        vector = [row.get(k,f.ZERO) for row in w]
        cross = [k[1]*vector[2]-k[2]*vector[1],k[2]*vector[0]-k[0]*vector[2],
                 k[0]*vector[1]-k[1]*vector[0]]
        norm = sum(x*x for x in k)
        for i,value in enumerate(cross):
            if value: potential[i][k] = imaginary*value/norm
    rc.equal_vectors(f.curl(potential),w,
                     'IPA2: the actual seed has an explicit odd vector potential for solenoidal localization')
    opposite = [{tuple(-x for x in k):value for k,value in row.items()} for row in potential]
    rc.equal_vectors(opposite,scale(-1,potential),
                     'IPA2: an even envelope preserves the required localization parity')
    nonlinear = rc.bilinear(w,w)
    R,receiver,source = incoming.pressure_tangent(w,nonlinear)
    thermal,_,_ = incoming.pressure_tangent(w,[f.lap(row) for row in w])
    require(not thermal,'IPA2: viscosity preserves the zero-work parity at the initial time')
    require(receiver and source,'IPA2: both physical pressure variations remain nonzero')
    for nu in (Q(1,5000),Q(2,7)):
        actual = base.old.rhs(w,nu)
        rc.equal_vectors(actual,add(nonlinear,scale(nu,[f.lap(row) for row in w])),
                         'IPA2: independent canonical-pressure NS retains the complete viscous tangent')
        jets,_ = heat.se.sp.cy.velocity_time_jets(w,nu,1)
        rc.equal_vectors(jets[1],actual,'IPA2: a separate original NS recurrence retains the same derivative')
        full,_,_ = incoming.pressure_tangent(w,actual)
        incoming.equal_tables(R,full,'IPA2: the physical pressure activation is independent of positive viscosity')
    ring=f.QQ_I.poly_ring('epsilon');epsilon=ring.gens[0]
    varied=incoming.pressure_tensor(add(w,scale(epsilon,nonlinear)))
    coefficient={powers:value.get((1,),f.ZERO) for powers,value in varied.items() if value.get((1,),f.ZERO)}
    incoming.equal_tables(coefficient,R,'IPA2: full polynomial pressure differentiation reconstructs every activation coefficient')
    poly=form(R);K=double_trace(poly)
    require(K==sym.Rational(631123,49725)>0,
            'IPA2: the complete physical activation retains its positive full trace')
    return poly,dict(velocity='(1,2,-1)cos(x+z)+(3,1,-2)cos(2y+z)',
        directional_pressure_initial='0',all_heat_directional_pressure_forecasts='0 by spatial inversion parity',
        pressure_activation=encoded(R),receiver_leg=encoded(receiver),
        pressure_source_leg=encoded(source),full_pressure_activation=str(K),
        positive_viscosities=['1/5000','2/7'],vector_potential='A_hat(k)=i(k cross u_hat(k))/|k|^2, curl A=w, A(-x)=-A(x)',
        actual_scope='The seed and complete tangents are periodic exact algebra. Whole-space localization and the local PDE transfer are analytic.')


def isotropic_design(poly,group):
    require(MIXED_FRAME.T*MIXED_FRAME==sym.eye(3) and MIXED_FRAME.det()==1,
            'IPA4: the mixing rotation is an exact proper frame')
    K=double_trace(poly);S0=diagonal_sum(poly);S1=diagonal_sum(rotated(poly,MIXED_FRAME))
    weight=sym.factor((S1-3*K/5)/(S1-S0))
    require(S0== -sym.Rational(357481,33150) and S1==sym.Rational(986639449,43031250),
            'IPA4: both orbit observations retain the exact full source')
    require(weight==sym.Rational(778748417,1714436792) and 0<weight<1,
            'IPA4: the isotropic source uses only positive physical packet weights')
    combined=sym.expand(weight*cubic_average(poly,group)+(1-weight)*cubic_average(rotated(poly,MIXED_FRAME),group))
    target=sym.Rational(631123,248625)*NORMAL.dot(NORMAL)**2
    require(sym.expand(combined-target)==0,
            'IPA4: the complete pressure-activation tensor is isotropic and positive in every direction')
    require(double_trace(combined)==K,
            'IPA4: isotropization retains the complete invariant pressure trace')
    return dict(mixing_rotation=[[str(value) for value in row] for row in MIXED_FRAME.tolist()],
        weight_unrotated=str(weight),weight_mixed=str(1-weight),isotropic_coefficient='631123/248625',
        tensor='average_activation(n)=(631123/248625)|n|^4',
        physical_packet_recipe='Two cubic orbits, twenty-four orientations each, and equal-sign inversion pairs:96 localized packets. Their amplitudes have sixth powers weight/48 and (1-weight)/48.',
        pressure_trace='631123/49725',observer_component_slope='(5-2alpha)(631123/248625)>0 for every 0<=alpha<1 and every O in SO3')


def scalar_prices():
    alpha,kappa,epsilon=sym.symbols('alpha kappa epsilon',real=True)
    require(sym.expand((1-alpha)*(5*kappa-epsilon)+alpha*(3*kappa-3*epsilon)
                       -((5-2*alpha)*kappa-(1+2*alpha)*epsilon))==0,
            'IPA5: the same approximation error pays the invariant and every component frame jointly')
    x=sym.Matrix(sym.symbols('x0:3',real=True));z=sym.Matrix(sym.symbols('z0:3',real=True))
    F=x.dot(x)**2;S=sum(t**4 for t in x)
    hF=(z.T*sym.hessian(F,x)*z)[0];hS=(z.T*sym.hessian(S,x)*z)[0]
    remainder=12*sum(x[i]**2*z[j]**2 for i in range(3) for j in range(3) if i!=j)+24*x.dot(z)**2
    require(sym.expand(3*hF-hS-remainder)==0,
            'IPA5: complete partial diffusion has a uniform upper bound in every component frame')
    lam,nu=sym.symbols('lambda nu',positive=True)
    amplitude=lam**sym.Rational(3,2);jacobian=lam**-3;clock=amplitude*lam
    require(sym.simplify(amplitude**2*jacobian)==1,
            'IPA5: whole-space concentration preserves unit original kinetic energy')
    require(sym.simplify(amplitude**4*jacobian-lam**3)==0,
            'IPA5: the full original fourth moment retains the concentration resource')
    require(sym.simplify(amplitude**5*lam*jacobian/clock-lam**3)==0,
            'IPA5: every-frame integrated actual pressure retains its complete volume and time scaling')
    require(sym.simplify(nu*amplitude**4*lam**2*jacobian/clock-nu*lam**sym.Rational(5,2))==0,
            'IPA5: complete integrated diffusion retains the same original clock and volume')
    return dict(uniform_error='For coefficient l1 error<=epsilon, R_alpha>=(5-2alpha)kappa-(1+2alpha)epsilon>=3(kappa-epsilon) for 0<=alpha<=1.',
        retained_diffusion='(1-alpha)D_full<=D_alpha<=3D_full for 0<=alpha<1',
        scale='u_lambda(t)=lambda v_(nu/lambda)(lambda t): P_alpha scales lambda^5 and D_alpha scales nu lambda^4.',
        integrated_scale='On one original rescaled short interval: every-frame integral P_alpha>=c lambda^4, every-frame integral D_alpha<=C nu lambda^3.',
        failed_price='For any fixed theta>=0, sufficiently large finite lambda rejects an unweighted zero-allowance integrated pressure price for every global component frame.',
        unit_energy_concentration='For ||W||2^2=1, U0_lambda(x)=lambda^(3/2)W(lambda x). The effective viscosity is nu/sqrt(lambda) and the original clock is lambda^(5/2).',
        unit_energy_integrated_price='Every-frame integral P_alpha>=c lambda^3, while every-frame integral D_alpha<=C nu lambda^(5/2), on one actual original short interval. The full original fourth moment scales lambda^3.',
        energy_only_failed_price='For any prescribed nu,H>0, fixed theta>=0 and finite B>=0, sufficiently large finite concentration refutes integral P_alpha<=B+theta integral D_alpha with unit initial energy, simultaneously for all global component frames and 0<=alpha<1.',
        scope='The original datum changes with lambda. A finite allowance depending on that full datum, complete family payment, and regularity remain possible.')


def analytic_transfer():
    return dict(localization='Choose a nonzero even nonnegative Schwartz envelope with compact Fourier support. Set w_R=curl(phi(x/R) A_per(x)), which is real, solenoidal and even.',
        leading_limit='R^(-3) T_prime_Euler[w_R](n) -> (integral phi^6) R_per(n). Finite packet kernels use degree-one pressure-gradient and Leray-divergence symbols continuous even at zero.',
        separation='Rotate w_R physically, form inversion pairs at mutually separated centers, and use the positive sixth-power weights. Complete pressure interactions are retained; their cross terms tend to zero in the fixed finite construction.',
        actual_field='For sufficiently large finite R and separation, the resulting one Schwartz datum U0 is solenoidal and even, T[U0](n)=0 exactly and its complete physical pressure activation is uniformly positive for every unit n.',
        heat_forecast='Heat preserves even velocity and odd pressure gradient, so T[H_tau U0](n)=0 for every heat time and every direction. The full-fluid positive caloric pressure stock starts at zero.',
        viscosity='The initial heat variation vanishes by parity for every nu>0. The nonlinear source and both pressure variations remain.',
        history='Actual smooth unforced local NS evolution gives T(t,n)=t R_U0(n)+o(t), uniformly on the unit sphere. Thus P_alpha(O(t);u(t))>0 on one original interval for every component frame, regardless of orientation history.',
        scaling='Uniform original local Sobolev estimates for effective viscosities0<delta<=nu justify the common short-time bounds used in the integrated scaling price.',
        concentration='Normalize the one fixed Schwartz datum to unit energy, then concentrate it. Uniform small-positive-viscosity local bounds transfer the same every-direction pressure birth; the volume/time scalings retain both complete physical costs.',
        trust='Localization, separation, Sobolev construction and Taylor transfer are analytic arguments. The exact rotation calculation is not a whole-space PDE enclosure or a new Lean certificate.',
        open='One finite full-original-datum payment for complete pressure regeneration, repeated renewal and arbitrary-data continuation remains OPEN.')


def main(args):
    row=inputs();poly,seed=periodic_seed()
    print('Complete actual pressure activation and both physical variations checked',flush=True)
    group=cubic_rotations();law=cubic_law(group);design=isotropic_design(poly,group)
    prices=scalar_prices()
    print('Positive isotropic source and every-frame observer/diffusion algebra checked',flush=True)
    dependencies=dict(row['dependencies_sha256'])
    for name in ('physical_joint_pressure_frame.py','physical_joint_pressure_frame_results.json'):
        dependencies[name]=incoming.incoming.c.digest(ROOT/name)
    result=dict(source_sha256=incoming.incoming.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),actual_periodic_seed=seed,
        universal_cubic_law=law,positive_isotropic_activation_design=design,
        original_local_scaling_price=prices,analytic_whole_space_transfer=analytic_transfer(),
        every_frame_positive_pressure_activation_analytic=True,
        zero_allowance_unweighted_history_price_refuted_analytic=True,
        unit_energy_every_frame_pressure_allowance_refuted_analytic=True,
        complete_signed_pressure_history_paid=False,complete_independent_coupled_family_paid=False,
        arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    payload=json.dumps(result,indent=2)+chr(10)
    target=ROOT/'physical_isotropic_pressure_activation_results.json'
    if args.write:target.write_text(payload)
    else:require(target.read_text()==payload,'IPA6: fresh exact replay agrees with every source and receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),cubic_orbits=2,localized_packet_count_analytic=96,
        complete_physical_pressure_variation=True,every_frame_activation_analytic=True,
        complete_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
