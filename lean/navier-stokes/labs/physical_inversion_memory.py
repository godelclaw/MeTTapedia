#!/usr/bin/env python3
"""Joint inversion memory retains depletion and signed parent return.

The fourth moment of an actual unforced fluid splits into the even and
odd geometries and a nonnegative joint memory. The independent coupled
family depletes its first complete parent return after that memory is
retained. Stored parents of opposite phase reverse the corrected work,
even with positive viscosity and identical unsigned resources. Complete
original-data history payment and new Lean PDE certification remain open.
"""
import argparse
import json
from pathlib import Path
import sympy as sym
import physical_isotropic_pressure_activation as incoming
import physical_reflection_average as reflection

p = incoming.incoming
f, rc, heat, Q = p.f, p.rc, p.heat, p.Q
add, scale, require = p.add, p.scale, p.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '14ec88a886684aa10e59c89750bb7f92c4d1c6677a5b82a89cc0a7246e25ea4a'


def inputs():
    path = ROOT/'physical_isotropic_pressure_activation_results.json'
    require(p.incoming.c.digest(path) == INPUT_PIN,
            'INV1: every-frame pressure activation retains its accepted receipt')
    row = json.loads(path.read_text())
    require(p.incoming.c.digest(ROOT/'physical_isotropic_pressure_activation.py') == row['source_sha256'],
            'INV1: the incoming full pressure calculation retains its source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and p.incoming.c.digest(ROOT/name) == pin,
                'INV1: every inherited physical source and receipt is unchanged')
    incoming.inputs()
    return row


def dot(u, v): return f.add(*(f.mul(a, b) for a, b in zip(u, v)))
def pair(a, b): return heat.scalar_pair(a, b)
def fourth(u): return pair(dot(u, u), dot(u, u))
def derivative(u, z): return 4*pair(dot(u, u), dot(u, z))
def invert(u): return [{tuple(-a for a in k):v for k, v in row.items()} for row in u]


def split(u):
    back = invert(u)
    return (add(scale(Q(1, 2), u), scale(Q(1, 2), back)),
            add(scale(Q(1, 2), u), scale(-Q(1, 2), back)))


def joint_memory(e, o):
    return 2*pair(dot(e, e), dot(o, o))+4*pair(dot(e, o), dot(e, o))


def universal_observer():
    # Reuse the established two-point joint contrast, without averaging phases.
    reflection.universal_observer()
    e = sym.Matrix(sym.symbols('e0:3', real=True))
    o = sym.Matrix(sym.symbols('o0:3', real=True))
    Fe, Fo = e.dot(e)**2, o.dot(o)**2
    M = 2*e.dot(e)*o.dot(o)+4*e.dot(o)**2
    square = 3*(e.dot(e)-o.dot(o))**2+4*(e.dot(e)*o.dot(o)-e.dot(o)**2)
    require(sym.expand(3*(Fe+Fo)-M-square) == 0,
            'INV2: the joint memory has a complete Cauchy-square coercivity certificate')
    beta, F, S = sym.symbols('beta F S', real=True)
    require(sym.expand((1-beta)*F+beta*S-(1-sym.Rational(3,4)*beta)*F
                       -beta*(S-F/4)) == 0,
            'INV2: partial joint memory retains the full physical fourth moment')
    return dict(memory='M=2 integral|e|^2|o|^2+4 integral(e dot o)^2>=0; F=F(e)+F(o)+M',
        observer='F_beta=F-beta M=(1-beta)F+beta(F(e)+F(o))',
        coercivity='F_beta>=(1-3beta/4)F for 0<=beta<=1',
        diffusion='D_beta=(1-beta)D_full+beta(D_e+D_o)>=(1-beta)D_full for 0<=beta<1',
        all_time_equations='e_t=nu Lap e+B(e,o)+B(o,e); o_t=nu Lap o+B(e,e)+B(o,o); B(v,w)=-P(v dot grad w)',
        complete_bill='Q_beta=(1-beta)P_full+beta[DF(e)(B(e,o)+B(o,e))+DF(o)(B(e,e)+B(o,o))]',
        physical_balance='F_beta_prime+D_beta=Q_beta. Full pressure and interacting parents remain.',
        original_prefix_consumer='ONE original B0>=0 and 0<=theta<1 paying every prefix integral Q_beta<=B0+theta integral D_beta would give F<=(F_beta(0)+B0)/(1-3beta/4). The payment is OPEN.',
        scope='Inversion is a spatial observation of the same fluid, not a physical symmetry assumed preserved in time or a new independent unforced solution.')


def formal_coupled_return():
    ring = f.QQ_I.poly_ring('A', 'B', 'C')
    A, B, C = ring.gens
    w = add(scale(A, p.base.old.original(1, 0, 0)), scale(B, p.base.old.original(0, 1, 0)),
            scale(C, p.base.old.original(0, 0, 1)))
    z = rc.bilinear(w, w)
    rc.equal_vectors(invert(w),w,'INV3: the original independent geometry is exactly even')
    rc.equal_vectors(invert(z),scale(-1,z),'INV3: its complete generated parent is exactly odd')
    rc.equal_vectors(z, p.base.old.rhs(w, Q(0)),
                     'INV3: the formal parent retains the complete canonical Euler tangent')
    e2 = add(rc.bilinear(w, z), rc.bilinear(z, w))
    H = 4*pair(dot(w, w), dot(z, z))+8*pair(dot(w, z), dot(w, z))
    R, receiver, source = p.pressure_tangent(w, z)
    returned = derivative(w, e2)
    require(not(returned+H-p.double_trace(R)),
            'INV3: both pressure variations split into joint generated geometry and actual parent return')
    require(not(p.double_trace(R)+A*A*B*B*C*C/3)
            and not(H-A*A*C*C*(3*A*A+2*B*B+3*C*C)/4)
            and not(returned+A*A*C*C*(9*A*A+10*B*B+9*C*C)/12),
            'INV3: every independent finite amplitude retains the exact complete signed return')
    return dict(pressure_activation=p.show(p.double_trace(R)),
        generated_joint_hessian=p.show(H),complete_parent_return=p.show(returned),
        retained_receiver_trace=p.show(p.double_trace(receiver)),
        retained_pressure_source_trace=p.show(p.double_trace(source)),
        actual_short_time='For initial even w, S(t)-F(exp(nu t Lap)w)=complete_parent_return*t^2/2+O(t^3). It is strictly negative if AC!=0, at every finite B and nu>0.',
        scope='An actual original local comparison, not a later-time invariant or complete coupled-family payment.')


def incoming_pressure_birth():
    w=add(p.incoming.c.cosine_vector((1,0,1),(1,2,-1)),
          p.incoming.c.cosine_vector((0,2,1),(3,1,-2)))
    p.incoming.c.physical(w);z=rc.bilinear(w,w)
    R,_,_=p.pressure_tangent(w,z)
    H=4*pair(dot(w,w),dot(z,z))+8*pair(dot(w,z),dot(w,z))
    e2=add(rc.bilinear(w,z),rc.bilinear(z,w))
    require(not(p.double_trace(R)-Q(631123,49725)) and not(H-Q(24023,9))
            and not(derivative(w,e2)+H-p.double_trace(R)),
            'INV3: the incoming pressure birth retains its entire generated joint memory')
    beta=Q(1,8);corrected=p.double_trace(R)-beta*H
    require(p.j.real(corrected)<0,
            'INV3: one partially retained memory depletes the complete initial pressure bill')
    return dict(full_pressure_activation=p.show(p.double_trace(R)),generated_joint_hessian=p.show(H),
        beta=str(beta),corrected_bill_activation=p.show(corrected),coercivity='29/32',diffusion_fraction='7/8',
        actual_scope='The complete degree-six source localizes and separates by the incoming finite-packet argument. The same whole-space datum has positive pressure in every global component frame but a negative first corrected bill at beta=1/8.',
        local_payment='One original actual short interval has Q_beta<0 and no intrinsic allowance, retaining changing geometry, all parents and diffusion. Later returns and the prescribed longer horizon remain OPEN.',
        trust='The whole-space transfer and local payment are analytic; exact seed arithmetic is not a new Lean certificate or a whole-space enclosure.')


def actual_parent_phases():
    rows = []
    for amplitudes in ((6, 1, 1), (1, 3, 2)):
        w = p.base.old.original(*amplitudes)
        z = rc.bilinear(w, w)
        phase_rows, fields = [], []
        for sign in (-1, 1):
            epsilon, nu = Q(1, 19), Q(1, 5000)
            u = add(w, scale(sign*epsilon, z)); p.incoming.c.physical(u)
            e, o = split(u); fields.append(u)
            rc.equal_vectors(e, w, 'INV4: both phases retain the same actual even parent')
            rc.equal_vectors(o, scale(sign*epsilon, z), 'INV4: the signed odd parent is retained explicitly')
            N = rc.bilinear(u, u); Ne, No = split(N)
            e_source = add(rc.bilinear(e, o), rc.bilinear(o, e))
            o_source = add(rc.bilinear(e, e), rc.bilinear(o, o))
            rc.equal_vectors(Ne, e_source, 'INV4: the even equation retains full transport and canonical pressure')
            rc.equal_vectors(No, o_source, 'INV4: the odd equation retains every old and newly generated parent')
            for _, signs, shifts in reflection.GROUP:
                rc.equal_vectors(u, reflection.physical_transform(u, signs, shifts),
                                 'INV4: the actual datum stays within the preserved coupled symmetry class')
            F, S, M = fourth(u), fourth(e)+fourth(o), joint_memory(e, o)
            require(not(F-S-M), 'INV4: actual joint reconstruction retains its nonnegative memory')
            Ee, Eo = dot(e, e).get(f.ORIGIN, f.ZERO), dot(o, o).get(f.ORIGIN, f.ZERO)
            exchange_e = 2*dot(e, e_source).get(f.ORIGIN, f.ZERO)
            exchange_o = 2*dot(o, o_source).get(f.ORIGIN, f.ZERO)
            require(not(exchange_e+exchange_o), 'INV4: parent exchange is internal to one original energy reserve')
            P, Qs = derivative(u, N), derivative(e, e_source)+derivative(o, o_source)
            lap_u, lap_e, lap_o = ([f.lap(x) for x in row] for row in (u, e, o))
            Dfull, Ds = -nu*derivative(u, lap_u), -nu*(derivative(e, lap_e)+derivative(o, lap_o))
            actual = p.base.old.rhs(u, nu)
            rc.equal_vectors(actual, add(N, scale(nu, lap_u)),
                             'INV5: a separately reconstructed pressure tangent retains positive viscosity')
            jets, _ = heat.se.sp.cy.velocity_time_jets(u, nu, 1)
            rc.equal_vectors(jets[1], actual, 'INV5: a second original NS recurrence retains the actual tangent')
            e_dot, o_dot = split(actual)
            Fprime, Sprime = derivative(u, actual), derivative(e, e_dot)+derivative(o, o_dot)
            require(not(Fprime-P+Dfull) and not(Sprime-Qs+Ds),
                    'INV5: both actual geometric observations retain their complete physical diffusion')
            require(not(P-p.double_trace(p.pressure_tensor(u))),
                    'INV5: transport cancellation reconstructs the full physical pressure work')
            require(all(p.j.real(v)>=0 for v in (Dfull, Ds, M)),
                    'INV5: the original joint stock and retained diffusions are nonnegative')
            positive = p.j.real(Fprime)>0 and p.j.real(Sprime)>0
            require(positive == (sign == -1),
                    'INV5: opposite stored phases distinguish actual growth for every partial memory weight')
            phase_rows.append(dict(parent_phase=sign,epsilon=str(epsilon),nu=str(nu),
                original_kinetic_energy=p.show(Ee+Eo),initial_full_fourth_moment=p.show(F),
                initial_joint_memory=p.show(M),full_pressure=p.show(P),complete_split_work=p.show(Qs),
                full_diffusion=p.show(Dfull),split_diffusion=p.show(Ds),
                full_fourth_rate=p.show(Fprime),split_fourth_rate=p.show(Sprime),
                signed_energy_exchange_even=p.show(exchange_e),signed_energy_exchange_odd=p.show(exchange_o),
                all_partial_memory_weights_increase=bool(positive)))
        rc.equal_vectors(invert(fields[0]),fields[1], 'INV6: the unsigned geometry agrees through one actual inversion')
        p.equal_tables(p.quartic_form(*([fields[0]]*4)),p.quartic_form(*([fields[1]]*4)),
                       'INV6: every global component frame has identical initial fourth moments')
        p.equal_tables(p.pressure_tensor(fields[0]), p.combine((-1,p.pressure_tensor(fields[1]))),
                       'INV6: the full directional pressure tensor retains the opposite stored phase')
        for key in ('original_kinetic_energy','initial_full_fourth_moment','initial_joint_memory','full_diffusion','split_diffusion'):
            require(phase_rows[0][key]==phase_rows[1][key], 'INV6: unsigned resources cannot decide signed parent return')
        rows.append(dict(amplitudes=list(amplitudes),phases=phase_rows,
            actual_scope='Explicit admissible original periodic NS data in the preserved coupled symmetry class. They are not asserted reached later by the cosine-only original family.'))
    return rows


def main(args):
    row=inputs(); observer=universal_observer(); returned=formal_coupled_return()
    birth=incoming_pressure_birth()
    print('Complete joint memory and all-amplitude physical parent return checked',flush=True)
    phases=actual_parent_phases()
    print('Positive-viscosity opposite-phase histories retain equal unsigned resources',flush=True)
    dependencies=dict(row['dependencies_sha256'])
    for name in ('physical_isotropic_pressure_activation.py','physical_isotropic_pressure_activation_results.json'):
        dependencies[name]=p.incoming.c.digest(ROOT/name)
    result=dict(source_sha256=p.incoming.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dependencies,physical_observer=observer,first_complete_coupled_return=returned,
        incoming_pressure_birth_paid_locally=birth,
        complete_actual_phase_comparisons=phases,
        failed_assertion='A partial nonnegative joint-memory correction does not universally make the actual fourth moment nonincreasing, even within the coupled symmetry class.',
        actual_PDE_transfer='The strict positive NS derivatives yield one common actual local interval of increase for every fixed beta in [0,1]. Local PDE transfer and the all-prefix observer identity are analytic.',
        complete_original_history_paid=False,arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    target=ROOT/'physical_inversion_memory_results.json';payload=json.dumps(result,indent=2)+'\n'
    if args.write:target.write_text(payload)
    else:require(target.read_text()==payload,'INV7: fresh exact replay retains every source and receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),complete_physical_parent_equations=True,
        independent_coupled_first_return_depletes=True,all_partial_memory_weights_can_grow=True,
        incoming_every_frame_pressure_birth_paid_locally_analytic=True,
        complete_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
