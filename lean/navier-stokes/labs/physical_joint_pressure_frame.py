#!/usr/bin/env python3
"""A causal component frame reduces pressure without quartic observer work.

The control retains the moment and pressure tensors of one actual unforced
fluid. It moves along the current quartic observer's level set, has an
original bounded angular speed, and contributes a nonpositive pressure
derivative. The physical pressure derivative retains both nonlinear legs.
Actual coupled histories activate the control; reflection-symmetric
comparison flows exhibit a stationary sector with positive pressure.
Complete signed history payment and new Lean PDE certification remain open.
"""
import argparse
import json
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sympy as sym
from sympy.polys.rings import PolyElement
import physical_component_pressure as incoming

f, heat, j, base = incoming.f, incoming.heat, incoming.j, incoming.base
rc, add, scale, require = incoming.rc, incoming.add, incoming.scale, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'f19d26c9f29b96138313c481ad88bb95828ca308f5aa38607b82270d8f7a89a5'
PAIRS = ((0, 1), (0, 2), (1, 2))
FRAME = ((Q(3, 5), Q(4, 5), Q(0)),
         (-Q(4, 13), Q(3, 13), Q(12, 13)),
         (Q(48, 65), -Q(36, 65), Q(5, 13)))


def inputs():
    path = ROOT/'physical_component_pressure_results.json'
    require(incoming.c.digest(path) == INPUT_PIN,
            'JPF1: the complete physical frame balance retains its accepted receipt')
    row = json.loads(path.read_text())
    require(incoming.c.digest(ROOT/'physical_component_pressure.py') == row['source_sha256'],
            'JPF1: the actual fluid, pressure and frame price retain their source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and incoming.c.digest(ROOT/name) == pin,
                'JPF1: every incoming physical source and receipt remains unchanged')
    incoming.inputs()
    return row


def show(value):
    if isinstance(value, PolyElement):
        require(all(not coefficient.y for coefficient in value.values()),
                'JPF2: directional tensor coefficients retain real parameters')
        return str(sym.factor(value.as_expr()))
    return str(j.real(value))


def quartic_form(*fields):
    """All coefficients of integral product_a (n dot fields[a])."""
    result = defaultdict(lambda: f.ZERO)
    triples = {}
    for indices in product(range(3), repeat=3):
        triples[indices] = f.mul(f.mul(fields[0][indices[0]], fields[1][indices[1]]),
                                fields[2][indices[2]])
    for indices in product(range(3), repeat=4):
        value = heat.scalar_pair(triples[indices[:3]], fields[3][indices[3]])
        if value:
            powers = tuple(indices.count(i) for i in range(3))
            result[powers] += value
    return {powers:value for powers, value in result.items() if value}


def combine(*terms):
    result = defaultdict(lambda: f.ZERO)
    for factor, table in terms:
        for powers, value in table.items():
            result[powers] += factor*value
    return {powers:value for powers, value in result.items() if value}


def equal_tables(left, right, label):
    require(all(not(left.get(k, 0)-right.get(k, 0)) for k in left.keys() | right.keys()), label)


def evaluate(table, n):
    return sum((value*Q(n[0])**powers[0]*Q(n[1])**powers[1]*Q(n[2])**powers[2]
                for powers, value in table.items()), f.ZERO)


def gradient(table, n):
    result = []
    for i in range(3):
        result.append(sum((powers[i]*value*sym.prod(Q(n[k])**(powers[k]-(k == i))
                            for k in range(3)) for powers, value in table.items() if powers[i]), f.ZERO))
    return result


def tensor_torque(table, frame):
    gradients = [gradient(table, row) for row in frame]
    return [sum((gradients[i][k]*frame[l][k]-gradients[l][k]*frame[i][k]
                 for k in range(3)), f.ZERO) for i, l in PAIRS]


def double_trace(table):
    return sum((value*(1 if max(powers) == 4 else Q(1, 3))
                for powers, value in table.items()
                if all(power % 2 == 0 for power in powers)), f.ZERO)


def rotate(frame, w):
    return [f.add(*(f.scale(frame[i][k], w[k]) for k in range(3))) for i in range(3)]


def pressure_tensor(u):
    return combine((-4, quartic_form(u, u, u, f.grad(base.old.pressure(u)))))


def pressure_tangent(u, z):
    p_dot = f.tensor_pressure([[f.add(f.mul(u[i], z[k]), f.mul(z[i], u[k]))
                               for k in range(3)] for i in range(3)])
    f.equal(p_dot, f.add(base.old.pressure(add(u, z)),
                        f.scale(-1, base.old.pressure(u)), f.scale(-1, base.old.pressure(z))),
            'JPF4: the pressure source derivative retains both complete cross tensors')
    receiver = combine((-12, quartic_form(u, u, z, f.grad(base.old.pressure(u)))))
    source = combine((-4, quartic_form(u, u, u, f.grad(p_dot))))
    return combine((1, receiver), (1, source)), receiver, source


def torques(frame, u):
    c = rotate(frame, u)
    d = rotate(frame, f.grad(base.old.pressure(u)))
    cubes = incoming.cubes(c)
    L, J = [], []
    for i, k in PAIRS:
        L.append(heat.scalar_pair(cubes[i], c[k])-heat.scalar_pair(cubes[k], c[i]))
        receiver = 3*(heat.scalar_pair(f.mul(f.mul(c[i], c[i]), c[k]), d[i])
                      -heat.scalar_pair(f.mul(f.mul(c[k], c[k]), c[i]), d[k]))
        source = heat.scalar_pair(cubes[i], d[k])-heat.scalar_pair(cubes[k], d[i])
        J.append(-4*(receiver+source))
    return L, J


def universal_control():
    x = sym.Matrix(sym.symbols('x0:3', real=True))
    d = sym.Matrix(sym.symbols('d0:3', real=True))
    a = sym.Matrix(sym.symbols('a0:3', real=True))
    A = sym.Matrix([[0, a[0], a[1]], [-a[0], 0, a[2]], [-a[1], -a[2], 0]])
    S = sum(value**4 for value in x)
    P = -4*sum(x[i]**3*d[i] for i in range(3))
    L = sym.Matrix([x[i]**3*x[k]-x[k]**3*x[i] for i, k in PAIRS])
    J = sym.Matrix([-4*(3*x[i]**2*x[k]*d[i]+x[i]**3*d[k]
                       -3*x[k]**2*x[i]*d[k]-x[k]**3*d[i]) for i, k in PAIRS])
    derivative_S = sum(sym.diff(S, x[i])*(A*x)[i] for i in range(3))
    derivative_P = sum(sym.diff(P, x[i])*(A*x)[i]+sym.diff(P, d[i])*(A*d)[i]
                       for i in range(3))
    require(sym.expand(derivative_S-4*L.dot(a)) == 0,
            'JPF3: every component moment torque keeps its exact observer work')
    require(sym.expand(derivative_P-J.dot(a)) == 0,
            'JPF3: rotating pressure includes its receiver and pressure-vector legs')
    L = sym.Matrix(sym.symbols('L0:3', real=True))
    J = sym.Matrix(sym.symbols('J0:3', real=True))
    B = L*L.dot(J)-L.dot(L)*J
    cross = L.cross(J)
    require(sym.expand(L.dot(B)) == 0 and sym.expand(J.dot(B)+cross.dot(cross)) == 0,
            'JPF3: the pressure descent is tangent to the moment level set')
    require(sym.expand(B.dot(B)-L.dot(L)*cross.dot(cross)) == 0,
            'JPF3: the complete torque norm retains the vanishing sector')
    rho, sigma, b2 = sym.symbols('rho sigma b2', positive=True)
    require(sym.simplify(2*rho**2-2*rho**2*b2/(sigma**2+b2)
                        -2*rho**2*sigma**2/(sigma**2+b2)) == 0,
            'JPF3: the smooth normalized feedback has one original angular speed bound')
    matrix = sym.Matrix(3, 3, sym.symbols('o0:9', real=True))
    require(matrix.T*(A.T+A)*matrix == sym.zeros(3),
            'JPF3: the causal skew-frame ODE preserves its orthonormal witness')
    initial = sym.Matrix(FRAME)
    require(initial.T*initial == sym.eye(3) and initial.det() == 1,
            'JPF3: the original mixed-axis frame is an actual proper orthonormal witness')
    return dict(control='B=L(L dot J)-|L|^2 J; a=rho B/sqrt(sigma^2+|B|^2), O_prime=A(a)O',
        original_parameters='rho>=0,sigma>0 and O0 in SO3 are fixed from original data,nu,domain,H before execution',
        angular_cap='||A||F<=sqrt2 rho; integral_0^T ||A||F<=sqrt2 rho H for every original prefix',
        observer_work='W_frame=4alpha L dot a=0',
        rotational_pressure_derivative='(P_alpha_prime)_frame=-alpha rho |L cross J|^2/sqrt(sigma^2+|B|^2)<=0',
        compatible_history='The bounded smooth feedback ODE has one causal SO3 solution on every actual smooth prefix, consistent by uniqueness. ODE construction and physical transfer are analytic.',
        retained_balance='F_alpha_prime+D_alpha=P_alpha without motion discount; F_alpha>=gamma F(u),D_alpha>=(1-alpha)D_full(u)',
        local_scope='Zero frame work is a spatially integrated identity, not pointwise or pathwise. Local and stochastic histories must retain 4alpha sum_i c_i^3(Ac)_i before joint volume integration.',
        physical_remainder='The receiver and pressure-source variation at fixed O remain. Rotational descent does not bound their regeneration or pay integral P_alpha.',
        history_identity='integral_0^T P_alpha = T P_alpha(0) + integral_0^T (T-t)[R_phys-C_rot]; R_phys is the complete fixed-frame physical pressure variation, C_rot=alpha rho |L cross J|^2/sqrt(sigma^2+|B|^2).',
        unweighted_consumer='ONE original Bp0>=0 and theta<1 paying every prefix integral P_alpha<=Bp0+theta integral D_alpha would give F(u)<=(F_alpha(0)+Bp0)/gamma. This claim is OPEN.')


def complete_tensor_fixtures():
    rows = []
    for amplitudes, nu in [((6, 1, 1), Q(2, 7)), ((1, 3, 2), Q(1, 500))]:
        u = base.old.original(*amplitudes)
        z = base.old.rhs(u, nu)
        M = quartic_form(u, u, u, u)
        T = pressure_tensor(u)
        D = combine((-4*nu, quartic_form(u, u, u, [f.lap(row) for row in u])))
        Md = combine((4, quartic_form(u, u, u, z)))
        equal_tables(combine((1, Md), (1, D)), T,
                     'JPF4: every directional tensor retains full NS drift, pressure and viscosity')
        require(not(double_trace(M)-j.fourth(u)) and not(double_trace(T)-base.pressure(u))
                and not(double_trace(D)-nu*j.diffusion(u)),
                'JPF4: double traces reconstruct the full physical norm, pressure and diffusion')
        L, J = torques(FRAME, u)
        require(all(not(x-y/4) for x, y in zip(L, tensor_torque(M, FRAME)))
                and all(not(x-y) for x, y in zip(J, tensor_torque(T, FRAME))),
                'JPF4: complete moment and pressure tensors reconstruct the same joint frame torques')
        c = rotate(FRAME, u); zd = rotate(FRAME, z)
        observed_D = -nu*incoming.derivative(c, [f.lap(row) for row in c])
        require(not(incoming.derivative(c, zd)+observed_D-sum(evaluate(T, row) for row in FRAME)),
                'JPF4: the nonsolenoidal observation retains the actual solenoidal fluid drift')
        Td, receiver, source = pressure_tangent(u, z)
        jets, _ = heat.se.sp.cy.velocity_time_jets(u, nu, 1)
        rc.equal_vectors(jets[1], z, 'JPF5: independent original NS recurrence retains the complete tangent')
        ring = f.QQ_I.poly_ring('epsilon');epsilon = ring.gens[0]
        varied = add(u, scale(epsilon, z))
        exact = pressure_tensor(varied)
        coefficient = {powers:value.get((1,), f.ZERO) for powers, value in exact.items()
                       if value.get((1,), f.ZERO)}
        equal_tables(Td, coefficient,
                     'JPF5: the complete finite polynomial differentiates both physical pressure legs')
        rows.append(dict(amplitudes=list(amplitudes),nu=str(nu),
            moment={str(k):show(v) for k, v in M.items()},
            pressure_tangent={str(k):show(v) for k, v in Td.items()},
            receiver_leg={str(k):show(v) for k, v in receiver.items()},
            pressure_source_leg={str(k):show(v) for k, v in source.items()},
            actual_identification='Full original velocity and its unforced NS tangent; no Galerkin truncation or separate component fluid.'))
    return rows


def coupled_activation():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu');A, B, C, nu = ring.gens
    u = add(scale(A, base.old.original(1, 0, 0)),scale(B, base.old.original(0, 1, 0)),
            scale(C, base.old.original(0, 0, 1)))
    z = add(scale(nu, [f.lap(row) for row in u]),rc.bilinear(u, u))
    M = quartic_form(u, u, u, u)
    require(not pressure_tensor(u), 'JPF6: complete coupled pressure forecast starts at zero in every frame')
    Td, _, _ = pressure_tangent(u, z)
    K = A**2*B**2*C**2
    equal_tables(Td, {(2, 0, 2):-K},
                 'JPF6: all independent amplitudes and viscosity retain the complete first joint pressure')
    m1 = Q(3, 8)*(A**4+B**4)+Q(3, 2)*A**2*B**2
    m3 = Q(3, 8)*C**4
    equal_tables(M, {(4, 0, 0):m1, (0, 0, 4):m3,
                     (2, 0, 2):Q(3, 2)*(A**2+B**2)*C**2},
                 'JPF6: the original reserve retains every joint fourth-moment coefficient')
    L = [value/4 for value in tensor_torque(M, FRAME)]
    J1 = tensor_torque(Td, FRAME)
    cross = [L[1]*J1[2]-L[2]*J1[1], L[2]*J1[0]-L[0]*J1[2], L[0]*J1[1]-L[1]*J1[0]]
    require(not(cross[2]+Q(2878848, 89253125)*K*m1),
            'JPF6: one strict-sign joint torque activates the same causal control for every ABC nonzero')
    want = Q(18793119744, 227520362524228515625)*K**2*(65298697*m1**2+54000000*m1*m3+87890625*m3**2)
    require(not(sum(value**2 for value in cross)-want),
            'JPF6: the complete squared activation coefficient has a positive original polynomial')
    return dict(initial_frame=[[str(value) for value in row] for row in FRAME],
        pressure_first_form='T_prime0(n)=-A^2 B^2 C^2 n1^2 n3^2',
        squared_activation=show(want),third_cross_component=show(cross[2]),
        strict_scope='For 0<alpha<1,rho>0,sigma>0,every finite ABC!=0 and nu>0: one actual original local interval has strict rotational pressure descent. The controller and speed cap apply on every available prefix.',
        same_fluid_comparison='P_alpha(controlled)-P_alpha(frozen O0)= -alpha rho |L0 cross J1|^2 t^3/(2sigma)+O(t^4); integrated difference= -alpha rho |L0 cross J1|^2 t^4/(8sigma)+O(t^5).',
        transfer='Original smooth local NS evolution, the unique frame ODE and full Taylor remainder identify these comparisons analytically. No later sign, reset or complete pressure payment is inferred.')


def controlled_comparison():
    rows = []
    t = sym.symbols('t',real=True)
    rho, sigma, alpha = Q(2,5), Q(1,3), Q(1,2)
    for amplitudes, nu in [((6,1,1),Q(2,7)),((1,3,2),Q(1,500)),((-2,1,3),Q(1,7))]:
        u = base.old.original(*amplitudes)
        z = base.old.rhs(u,nu)
        M = quartic_form(u,u,u,u);T1,_,_ = pressure_tangent(u,z)
        L = sym.Matrix([j.real(value/4) for value in tensor_torque(M,FRAME)])
        J1 = sym.Matrix([j.real(value) for value in tensor_torque(T1,FRAME)])
        B1 = L*L.dot(J1)-L.dot(L)*J1
        A1 = sym.Matrix([[0,B1[0],B1[1]],[-B1[0],0,B1[2]],[-B1[1],-B1[2],0]])*sym.Rational(rho/sigma)
        R0 = sym.Matrix(FRAME)
        approximate = R0+t**2*A1*R0/2
        mixed = j.real(T1.get((2,0,2),f.ZERO))
        pressure_difference = alpha*mixed*t*sum(approximate[i,0]**2*approximate[i,2]**2
                                                 -R0[i,0]**2*R0[i,2]**2 for i in range(3))
        cubic = sym.expand(pressure_difference).coeff(t,3)
        expected = -sym.Rational(alpha*rho/(2*sigma))*L.cross(J1).dot(L.cross(J1))
        require(sym.simplify(cubic-expected)==0 and cubic<0,
                'JPF9: one actual full-fluid Taylor contrast strictly improves joint pressure without observer work')
        if amplitudes == (6,1,1):
            c = rotate(FRAME,u)
            A1q = [[Q(int(A1[i,k].p),int(A1[i,k].q)) for k in range(3)] for i in range(3)]
            local_work = f.scale(4*alpha,f.dot(incoming.cubes(c),rotate(A1q,c)))
            require(local_work and not local_work.get(f.ORIGIN,0),
                    'JPF9: actual leading local frame work survives although its joint volume integral is zero')
        rows.append(dict(amplitudes=list(amplitudes),nu=str(nu),alpha=str(alpha),rho=str(rho),sigma=str(sigma),
            pressure_difference_degree_three=str(cubic),integrated_difference_degree_four=str(cubic/4),
            actual_identification='O_prime(0)=0,O_second(0)=A1 O0. Common higher actual NS derivatives cancel through degree three because T0=0 and O-O0=O(t^2). The displayed truncated frame is used only to check this coefficient.'))
    return rows


def symmetry_and_stall():
    u = base.old.original(6, 1, 1)
    v3 = base.fine(base.original_jets(u, Q(2, 7))[3], 1)
    w = scale(-1, v3)
    reflection = incoming.incoming.incoming
    reflection.physical(w)
    for name, signs, shifts in reflection.GROUP:
        rc.equal_vectors(w,reflection.physical_transform(w,signs,shifts),
                         'JPF7: the comparison is in the actual coupled affine-reflection class')
    T = pressure_tensor(w);M = quartic_form(w, w, w, w)
    require(all(all(power % 2 == 0 for power in powers) for table in (M,T) for powers in table),
            'JPF7: physical reflections leave exactly the six even directional tensor coefficients')
    L, J = torques(((1,0,0),(0,1,0),(0,0,1)),w)
    require(not any(L) and not any(J),
            'JPF7: the selected causal observer has a genuine stationary pressure sector')
    full = j.real(base.pressure(w));separated = j.real(sum(T.get(tuple(4 if i == k else 0 for i in range(3)),0)
                                                         for k in range(3)))
    require(full == Q(25860941,172440576) and separated == Q(6677401,57480192),
            'JPF7: zero torque retains positive complete actual pressure in both moment accounts')
    require(j.real(j.diffusion(w)) > 0, 'JPF7: positive viscosity and full diffusion remain in the comparison')
    return dict(full_pressure=str(full),separated_pressure=str(separated),moment_torque=['0']*3,pressure_torque=['0']*3,
        all_prefix_symmetry='Actual NS uniqueness preserves the three affine reflections. Every odd component multiplicity of M and T vanishes, so both torques at I vanish on every available prefix and the controller remains I.',
        actual_identification='w=-v3(6,1,1) is a separately specified smooth solenoidal comparison datum with an actual local unforced positive-viscosity evolution. It is not asserted reached at a later coupled-family seam.',
        failed_assertion='Rotational pressure descent alone does not imply nonpositive joint physical pressure. This identity-frame rule has positive pressure on an actual original interval.',
        retained_goal='Other initial frames and a finite full-datum integrated payment remain possible. This is not a counterexample to all frames, Ben mechanism or NS regularity.')


def main(args):
    row = inputs();control = universal_control()
    print('Joint torques and one causal bounded-speed pressure control checked', flush=True)
    fixtures = complete_tensor_fixtures()
    activation = coupled_activation()
    comparison = controlled_comparison()
    print('Complete actual tensor variations and all-amplitude activation checked', flush=True)
    stall = symmetry_and_stall()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('physical_component_pressure.py','physical_component_pressure_results.json'):
        dependencies[name] = incoming.c.digest(ROOT/name)
    result = dict(source_sha256=incoming.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),causal_joint_pressure_control=control,
        actual_complete_tensor_fixtures=fixtures,complete_independent_coupled_activation=activation,
        actual_controlled_pressure_comparisons=comparison,
        actual_stationary_pressure_comparison=stall,
        frame_motion_bound_analytic=True,quartic_observer_work_zero=True,
        rotational_pressure_derivative_nonpositive=True,complete_physical_pressure_derivative_nonpositive=False,
        complete_signed_pressure_history_paid=False,complete_independent_family_paid=False,
        arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    payload=json.dumps(result,indent=2)+chr(10)
    target=ROOT/'physical_joint_pressure_frame_results.json'
    if args.write:target.write_text(payload)
    else:require(target.read_text()==payload,'JPF8: a fresh complete replay agrees with every receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),full_NS_tangent_fixtures=len(fixtures),
        one_causal_observer=True,observer_work_zero=True,complete_pressure_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
