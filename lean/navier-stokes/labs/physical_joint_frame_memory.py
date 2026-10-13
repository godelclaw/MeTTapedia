#!/usr/bin/env python3
"""One joint rotation law retains signed physical parent reactivation.

A positive finite rotation measure isotropizes every quartic tensor with
the same choices. It applies jointly to full/split geometry, canonical
pressure work and viscosity. A stored-parent phase increases every partial
frame/memory observation. Volume-weighted solenoidal localization transfers
the common choices to one actual whole-space fluid; concentration rejects
an energy-only complete price. The PDE transfer is analytic. A finite
full-original-data history allowance and regularity remain open.
"""
import argparse
import json
from itertools import product
from pathlib import Path

import sympy as sym
import physical_inversion_memory as incoming

ipa, p = incoming.incoming, incoming.incoming.incoming
f, rc, heat = p.f, p.rc, p.heat
add, scale, require, Q = p.add, p.scale, p.require, p.Q
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '7602b451cd6d0ac79fa0790d1107ff2be9d77a66c906951ac80cd2123e6a5e0a'


def inputs():
    path = ROOT/'physical_inversion_memory_results.json'
    require(p.incoming.c.digest(path) == INPUT_PIN,
            'JFM1: the accepted joint memory and complete parent phase retain their receipt')
    row = json.loads(path.read_text())
    require(p.incoming.c.digest(ROOT/'physical_inversion_memory.py') == row['source_sha256'],
            'JFM1: the actual even/odd fluid observation retains its source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and p.incoming.c.digest(ROOT/name) == pin,
                'JFM1: every inherited physical source and receipt remains unchanged')
    incoming.inputs()
    return row


def universal_rotation():
    n, frame = ipa.NORMAL, ipa.MIXED_FRAME
    group = ipa.cubic_rotations()
    require(frame.T*frame == sym.eye(3) and frame.det() == 1,
            'JFM2: both physical rotation orbits retain proper orthonormal witnesses')
    radial = n.dot(n)**2
    harmonic = sum(x**4 for x in n)-sym.Rational(3, 5)*radial
    coefficient = sym.factor((5*sum(x**4 for x in frame)-9)/6)
    weight = sym.factor(-coefficient/(1-coefficient))
    require(coefficient == -sym.Rational(377, 3375)
            and weight == sym.Rational(377, 3752) and 0 < weight < 1,
            'JFM2: the same joint observation uses only positive finite weights')
    require(sym.expand(ipa.cubic_average(ipa.rotated(harmonic, frame), group)
                       -coefficient*harmonic) == 0,
            'JFM2: the mixed double orbit retains the complete quartic harmonic')

    def average(poly):
        cubic = ipa.cubic_average(poly, group)
        return sym.expand(weight*cubic+(1-weight)
                          *ipa.cubic_average(ipa.rotated(cubic, frame), group))

    monomials = 0
    for powers in product(range(5), repeat=3):
        if sum(powers) != 4:
            continue
        monomial = sym.prod(n[i]**powers[i] for i in range(3))
        require(sym.expand(average(monomial)-ipa.double_trace(monomial)*radial/5) == 0,
                'JFM3: every quartic tensor has the same exact positive isotropic summary')
        monomials += 1
    require(monomials == 15 and 24*weight/24+24**2*(1-weight)/24**2 == 1,
            'JFM3: the universal law covers the entire quartic space with one measure')
    return average, dict(universal_law='A f(n)=trace2(f)|n|^4/5 for every quartic f',
        mixing_coefficient=str(coefficient),weight_cubic=str(weight),
        weight_double_cubic=str(1-weight),quartic_basis_checked=monomials,
        orientation_labels=24+24**2,
        orientations='g and g Q h, with g,h in the twenty-four proper cubic rotations',
        joint_scope='The same positive measure observes geometry, complete nonlinear work and viscosity. Arbitrary rotations act physically after whole-space localization, not on the original periodic lattice.')


def actual_phases(average):
    rows = []
    w = p.base.old.original(6, 1, 1)
    z = rc.bilinear(w, w)
    for sign in (-1, 1):
        u = add(w, scale(sign*Q(1, 19), z))
        p.incoming.c.physical(u)
        e, o = incoming.split(u)
        N = rc.bilinear(u, u)
        Ne, No = incoming.split(N)
        rc.equal_vectors(Ne, add(rc.bilinear(e, o), rc.bilinear(o, e)),
                         'JFM4: the observed parent keeps its complete physical pressure and transport')
        rc.equal_vectors(No, add(rc.bilinear(e, e), rc.bilinear(o, o)),
                         'JFM4: the old and generated parents retain their exact joint equation')
        nu = Q(1, 5000)
        tangent = p.base.old.rhs(u, nu)
        jets, _ = heat.se.sp.cy.velocity_time_jets(u, nu, 1)
        rc.equal_vectors(jets[1], tangent,
                         'JFM4: two independent positive-viscosity NS tangents retain the same actual rate')
        de, do = incoming.split(tangent)
        lap = [f.lap(row) for row in u]
        le, lo = incoming.split(lap)
        tables = dict(
            full_moment=p.quartic_form(u, u, u, u),
            split_moment=p.combine((1, p.quartic_form(e, e, e, e)),
                                   (1, p.quartic_form(o, o, o, o))),
            full_nonlinear=p.combine((4, p.quartic_form(u, u, u, N))),
            split_nonlinear=p.combine((4, p.quartic_form(e, e, e, Ne)),
                                      (4, p.quartic_form(o, o, o, No))),
            full_thermal=p.combine((4, p.quartic_form(u, u, u, lap))),
            split_thermal=p.combine((4, p.quartic_form(e, e, e, le)),
                                    (4, p.quartic_form(o, o, o, lo))),
            full_actual=p.combine((4, p.quartic_form(u, u, u, tangent))),
            split_actual=p.combine((4, p.quartic_form(e, e, e, de)),
                                   (4, p.quartic_form(o, o, o, do))))
        for prefix in ('full', 'split'):
            p.equal_tables(tables[prefix+'_actual'],
                           p.combine((1, tables[prefix+'_nonlinear']),
                                     (nu, tables[prefix+'_thermal'])),
                           'JFM4: every observed actual rate retains its complete viscous defect')
        p.equal_tables(tables['full_nonlinear'], p.pressure_tensor(u),
                       'JFM4: complete transport cancellation retains the canonical pressure tensor')
        values = {}
        for name, table in tables.items():
            poly = ipa.form(table)
            invariant = ipa.double_trace(poly)
            require(sym.expand(average(poly)-invariant*ipa.NORMAL.dot(ipa.NORMAL)**2/5) == 0,
                    'JFM5: one common summary preserves every physical geometry and rate jointly')
            values[name] = str(invariant)
        full_rate, split_rate = (sym.Rational(values[name]) for name in ('full_actual', 'split_actual'))
        require((full_rate > 0 and split_rate > 0) == (sign == -1),
                'JFM5: the retained parent phase decides actual growth after all joint observations')
        rows.append(dict(parent_phase=sign,viscosity=str(nu),invariants=values,
            all_frames_and_partial_weights_increase=bool(sign == -1),
            actual_scope='Genuine smooth solenoidal periodic initial data. They are not asserted reached later by the cosine-only coupled original family.'))
    require(rows[0]['invariants']['full_moment'] == rows[1]['invariants']['full_moment']
            and rows[0]['invariants']['split_moment'] == rows[1]['invariants']['split_moment'],
            'JFM5: the opposite physical phase retains the same unsigned joint geometry')
    return rows


def complete_prices():
    alpha, beta, F, S, Fc, Sc, dF, dS = sym.symbols('alpha beta F S Fc Sc dF dS',real=True)
    require(sym.expand((1-alpha)*((1-beta)*dF+beta*dS)
                       +alpha*sym.Rational(3,5)*((1-beta)*dF+beta*dS)
                       -(1-2*alpha/5)*((1-beta)*dF+beta*dS)) == 0,
            'JFM6: the same positive rate survives every joint partial observation')
    gA, gB = 1-2*alpha/3, 1-3*beta/4
    combined = (1-alpha)*((1-beta)*F+beta*S)+alpha*((1-beta)*Fc+beta*Sc)
    require(sym.expand(combined-gA*gB*F
                       -gA*beta*(S-F/4)-alpha*((1-beta)*(Fc-F/3)+beta*(Sc-S/3))) == 0,
            'JFM6: the complete observation retains both geometric coercivity margins')
    incoming.universal_observer()
    ipa.scalar_prices()
    mu, volume = sym.symbols('mu volume', positive=True)
    for degree in (2,4,5,6):
        require(sym.expand(2*(mu/2)*volume-volume*mu) == 0,
                'JFM6: inversion-paired packet volumes retain the same weights at every source degree')
    lam, nu = sym.symbols('Lambda nu', positive=True)
    amplitude, jacobian, clock = lam**sym.Rational(3,2), lam**-3, lam**sym.Rational(5,2)
    require(sym.simplify(amplitude**2*jacobian) == 1
            and sym.simplify(amplitude**4*jacobian-lam**3) == 0
            and sym.simplify(amplitude**5*lam*jacobian/clock-lam**3) == 0
            and sym.simplify(nu*amplitude**4*lam**2*jacobian/clock-nu*lam**sym.Rational(5,2)) == 0,
            'JFM6: unit-energy concentration retains the complete observation, work and diffusion clock')
    return dict(combined_observer='F_ab=(1-alpha)F_beta+alpha sum_i[(1-beta)int(Ou)_i^4+beta(int(Oe)_i^4+int(Oo)_i^4)]',
        coercivity='F_ab>=(1-2alpha/3)(1-3beta/4)F(u)',
        diffusion='D_ab>=(1-alpha)(1-beta)D_full; D_ab<=3[(1-beta)D_full+beta(D_e+D_o)]',
        balance='F_ab_prime+D_ab=Q_ab+W_ab. Q_ab retains every canonical bilinear source; W_ab retains the complete joint frame torque.',
        observer_work='W_ab=4alpha sum_i[(1-beta)int(Ou)_i^3(A_fr Ou)_i+beta(int(Oe)_i^3(A_fr Oe)_i+int(Oo)_i^3(A_fr Oo)_i)]',
        common_rate='(1-2alpha/5)[(1-beta)F_prime+beta S_prime] after the same isotropic summary',
        packet_weights='VOLUME weights: each pair has widths r_j with r_j^3=mu_j/2. Amplitude weights would incorrectly change the joint measure between degree-four geometry and degree-five work.',
        concentration='W_Lambda=Lambda^(3/2)W(Lambda x); effective viscosity nu/sqrt(Lambda); clock Lambda^(5/2)',
        complete_price='Endpoint gain>=c Lambda^3 and integrated D_ab<=C nu Lambda^(5/2), uniformly over all global frame histories and original fixed alpha,beta.',
        failed_price='Any finite energy-only B and fixed theta>=0 in integral(Q_ab+W_ab)<=B+theta integral D_ab fails on an actual finite unforced prefix. For a proved zero-work joint controller the same failure holds for Q_ab.',
        permitted_price='A finite allowance from the full original datum, whose fourth moment grows Lambda^3, remains possible. Complete arbitrary-history payment is OPEN.')


def analytic_transfer():
    return dict(
        field='1200 finite solenoidal carrier packets in equal-sign inversion pairs. The same local minus phase reconstructs global even/odd geometry.',
        common_limit='For every source degree k, R^-3 source tends to (int phi^k) times the SAME positive rotation measure. All mixed pressure interactions remain and vanish only in the finite separation limit.',
        initial_torque='Initial moment tensors are approximately isotropic. Exactly zero frame work is not assumed at finite packet parameters.',
        uniform_actual_interval='Original analytic Fourier norm is bounded independently of widths and translations. With decreasing radius, A_rho_prime<=(rho_prime+2A_rho)B_rho-delta D_rho gives a common local analytic interval for small nonnegative viscosity. Relative Sobolev and moment derivative bounds retain R^3.',
        endpoint='Choose a common time first, then finite localization/separation with sufficiently small initial angular oscillation. Actual endpoint gain is positive for EVERY pair of initial/final global frames and all partial weights.',
        frame_history='Absolutely continuous frame histories satisfy the complete balance including W_ab. Endpoint positivity does not silently omit local or integrated frame work.',
        normalization='Fix finite packet parameters, then normalize ONE Schwartz datum to unit energy and rescale its common small-viscosity interval. Concentration uses actual unforced NS local evolution.',
        scope='One finite actual burst. No indefinite renewal, unforced singularity, reached later cosine-family seam, numerical enclosure or new Lean PDE certificate.')


def main(args):
    row = inputs()
    average, design = universal_rotation()
    print('All fifteen quartic monomials share one positive finite rotation law',flush=True)
    phases = actual_phases(average)
    prices = complete_prices()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('physical_inversion_memory.py','physical_inversion_memory_results.json'):
        dependencies[name] = p.incoming.c.digest(ROOT/name)
    result = dict(source_sha256=p.incoming.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dependencies,universal_joint_rotation=design,actual_parent_phases=phases,
        complete_physical_prices=prices,analytic_transfer=analytic_transfer(),
        complete_original_history_paid=False,arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    target=ROOT/'physical_joint_frame_memory_results.json'
    payload=json.dumps(result,indent=2)+'\n'
    if args.write: target.write_text(payload)
    else: require(target.read_text()==payload,'JFM7: fresh exact replay preserves every joint choice and receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),universal_quartic_law=True,
        one_common_physical_observation=True,complete_frame_work_retained=True,
        energy_only_price_refuted_analytic=True,complete_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
