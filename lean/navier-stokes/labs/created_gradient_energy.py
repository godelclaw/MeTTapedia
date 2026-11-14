#!/usr/bin/env python3
"""Exact checks for the actual created-gradient energy balance.

The Nash bounds, all-prefix payments and continuation consequence are
analytic in README.md. Fourier checks retain all physical source modes;
their initial sign test does not refute an integrated viscous allowance.
"""

import hashlib
import json
from pathlib import Path

import sympy as s
import optimal_cubic_gauge as og
import helical_parent_response as hr

f, wh, am, Q = og.f, og.wh, og.am, og.Q
require, zero = og.require, og.zero
R = s.Rational


def clock():
    t, age, delta, mu = s.symbols('t age delta mu', positive=True)
    b0, b1, b2 = s.symbols('b0 b1 b2', real=True)
    B = b0+b1*t+b2*t*t
    M = s.integrate(s.exp(-mu*age)*B.subs(t, t-age), (age, 0, delta))/delta
    delayed = s.exp(-mu*delta)*B.subs(t, t-delta)
    zero(s.diff(M, t)+mu*M-(B-delayed)/delta, 'both sliding-average endpoints')
    F = s.diff(B, t)+mu*B
    J = s.integrate((1-age/delta)*s.exp(-mu*age)*F.subs(t, t-age), (age, 0, delta))
    zero(J-(B-M), 'same-path source and averaged-gradient decompositions agree')
    zero(s.diff(J, t)+mu*J+J/delta-F-(delayed-M)/delta,
         'creation equation retains aging and the inherited endpoint')
    return {'D_M': '(B-Q_delta)/delta',
            'D_J': '-B^2-Hess p-J/delta+(Q_delta-M)/delta',
            'Q_delta': 'P_(t-delta,t) B(t-delta)'}


def smoothing_and_energy():
    S, nu, t, mass = s.symbols('S nu t mass', positive=True)
    Y = (3*S/(4*nu*t))**R(3, 2)*mass**2
    zero(s.diff(Y, t)+(2*nu/S)*Y**R(5, 3)/mass**R(4, 3), 'Nash decay normalization')
    zero(R(1, 3)-R(2, 3)/2, 'L2/Linfinity interpolation to L3')
    zero(R(3, 4)/3-R(1, 4), 'drift-independent smoothing time exponent')
    delta, E, N = s.symbols('delta E0 N', positive=True)
    energy_mass = E/(2*nu)
    bound = N*nu**(-R(1, 4))/delta*s.sqrt(s.integrate(t**(-R(1, 2)), (t, 0, delta))*energy_mass)
    zero(bound-N*s.sqrt(E)/(nu*delta)**R(3, 4), 'uniform averaged-gradient L3 bound')
    require(2**3 >= 2, 'a common Nash constant covers the torus dual projection')
    # Every square integral below uses the same original kinetic allowance.
    A = s.symbols('A', positive=True)
    zero(2*A+2*A-4*A, 'creation L2-time budget')
    zero(A/delta+(2/delta)*(A+A)-5*A/delta, 'average energy with both endpoints')
    zero((2/delta)*s.sqrt(4*A)*(s.sqrt(A)+s.sqrt(A))-8*A/delta,
         'inherited endpoint work is paid once')
    return {'A_energy': 'E0/(2*nu)', 'common_N': '2*(3*S/4)^(1/4)',
            'M_star': 'N*sqrt(E0)/(nu*delta)^(3/4)',
            'integrated_squares': {'B': 'A_energy', 'M': 'A_energy', 'Q_delta': 'A_energy', 'J': '4*A_energy'},
            'average_diffusion': 'integral |grad M|^2<=5*A_energy/(2*nu*delta)'}


def reaction_and_absorption():
    J = s.Matrix(3, 3, s.symbols('j0:9', real=True))
    M = s.Matrix(3, 3, s.symbols('m0:9', real=True))
    B = J+M
    inner = lambda a, b: s.trace(a.T*b)
    zero(-2*inner(J, B*B)+2*inner(J, J*J)+2*inner(J, J*M+M*J+M*M),
         'complete noncommuting cubic split')
    A, S, ms, cp, nu, delta, x = s.symbols('A S M_star C_P nu delta x', positive=True)
    XM = 5*A/(2*nu*delta)
    a = ms*s.sqrt(S*A)*(8+2*cp)
    b = ms*s.sqrt(S*A*XM)*(4+2*cp)+8*A/delta
    Bcross = a*a/(2*nu)+b
    zero(4*s.sqrt(4*A)+2*cp*s.sqrt(A)-(8+2*cp)*s.sqrt(A),
         'all mixed-parent and pressure coefficients on creation diffusion')
    zero(2*s.sqrt(4*A)+2*cp*s.sqrt(A)-(4+2*cp)*s.sqrt(A),
         'all mixed-parent and pressure coefficients on averaged diffusion')
    zero((nu/2)*x*x+Bcross-(a*x+b)-(nu/2)*(x-a/nu)**2,
         'universal absorption square, x=sqrt(integral |grad J|^2)')
    Z0 = s.symbols('Z0', positive=True)
    require(8 < 9, 'twice sqrt2 is below three in the initial creation bound')
    initial = 3*Z0+2*A/delta
    return {'self_reaction': 'Q_J=-integral J:J^2', 'a': str(a), 'b': str(b),
            'B_cross': str(Bcross), 'initial_creation_bound': str(initial),
            'unconditional': 'Y(T)+(3nu/2)*X_J+(2/delta)*integral Y <= initial+B_cross+2*integral Q_J',
            'OPEN': '2*integral (Q_J-nu*|grad J|_2^2/2-Y/delta)<=K_self on every same-datum prefix',
            'conditional': 'Y(T)+(nu/2)*X_J<=initial+B_cross+K_self',
            'gradient_consumer': 'Z(T)<=2*(initial+B_cross+K_self)+2*A/delta'}


def physical_sources():
    waves = [(1, 1, 0), (1, -1, 1), (2, 0, 1)]
    triad = wh.addv(*(wh.project([og.cosine(k) if j < 2 else og.vd.sine(k), {}, {}])
                     for j, k in enumerate(waves)))
    rows = []
    for label, u, expected in [('positive first creation', f.fixture(), Q(162768)/29645),
                                ('negative first creation', triad, -Q(32117)/924000)]:
        B = f.jac(u)
        pressure = f.tensor_pressure(f.tensor(u, u))
        P = f.hess(pressure)
        f.equal(f.trace(B), {}, 'actual solenoidal datum')
        pair = lambda a, b: am.pairing([a], [b])
        require(sum((pair(B[i][j], P[i][j]) for i in range(3) for j in range(3)), f.ZERO) == f.ZERO,
                'actual full-gradient pressure pairing cancels')
        B2 = f.matmul(B, B)
        F = [[f.scale(-1, f.add(B2[i][j], P[i][j])) for j in range(3)] for i in range(3)]
        f.equal(f.trace(F), {}, 'pressure retains trace-free gradient creation')
        for nu in (Q(1), Q(2)/7):
            tangent = wh.addv(hr.nonlinear(u), [f.scale(nu, f.lap(a)) for a in u])
            Bt = f.jac(tangent)
            for i in range(3):
                for j in range(3):
                    f.equal(f.add(Bt[i][j], f.adv(u, B[i][j]), f.scale(-nu, f.lap(B[i][j]))),
                            F[i][j], 'complete physical material gradient source')
        F2 = f.matmul(F, F)
        source_cubic = -sum((pair(F[i][j], F2[i][j]) for i in range(3) for j in range(3)), f.ZERO)
        require(source_cubic == expected, 'exact first creation self-reaction coefficient')
        rows.append({'label': label, 'Q_F': str(source_cubic),
                     'coefficient_in_Q_J_at_first_window': str(source_cubic/8)})
    return {'rows': rows,
            'actual_local_statement': 'J_delta(delta)=(delta/2)*F0+O(delta^2); Q_J(delta)=(delta^3/8)*Q_F+O(delta^4)',
            'refuted': 'universal nonpositive creation self-reaction',
            'not_refuted': 'a signed history allowance including viscosity and aging'}


def solenoidal_gradient(A):
    """Return the mean-zero solenoidal velocity and its projected gradient."""
    modes = set().union(*(a.keys() for row in A for a in row))
    v = [{}, {}, {}]
    for k in modes-{f.ORIGIN}:
        k2 = sum(a*a for a in k)
        Ak = [sum((A[i][j].get(k, f.ZERO)*k[j] for j in range(3)), f.ZERO)
              for i in range(3)]
        longitudinal = sum((Ak[i]*k[i] for i in range(3)), f.ZERO)/k2
        for i in range(3):
            value = -f.II*(Ak[i]-k[i]*longitudinal)/k2
            if value:
                v[i][k] = value
    return v, f.jac(v)


def reconstruction_payment():
    J = s.Matrix(3, 3, s.symbols('j0:9', real=True))
    E = s.Matrix(3, 3, s.symbols('e0:9', real=True))
    q = lambda a: -s.trace(a.T*a*a)
    inner = lambda a, b: s.trace(a.T*b)
    difference = (-inner(E, J*J)-inner(J, J*E+E*J)
                  +inner(E, J*E+E*J)+inner(J, E*E)-inner(E, E*E))
    zero(q(J)-q(J-E)-difference, 'complete cubic projection error')
    A, S, es, nu, delta, x = s.symbols('A S E_star nu delta x', positive=True)
    XM = 5*A/(2*nu*delta)
    a = 6*es*s.sqrt(S*A)
    b = 7*es*s.sqrt(S*A*XM)
    C = 4*a*a/nu+2*b
    zero(3*s.sqrt(4*A)-6*s.sqrt(A), 'one inherited factor coefficient')
    zero(3*s.sqrt(4*A)+s.sqrt(A)-7*s.sqrt(A), 'two and three inherited factors')
    zero(nu*x*x/4+C-2*(a*x+b)-nu*(x-4*a/nu)**2/4,
         'original-data projection error absorption')
    zero(R(3, 2)-R(1, 4)-R(5, 4), 'diffusion remaining after reconstruction')
    zero(R(5, 4)-1-R(1, 4), 'physical cubic continuation diffusion')
    return {'E_star': '(1+C_G)*M_star', 'a_E': str(a), 'b_E': str(b),
            'C_E': str(C), 'payment': '2 integral |Q_J-Q_G|<=nu X_J/4+C_E',
            'OPEN': '2 integral (Q_G-nu D_G/2-||G||2^2/delta)<=K_G(original datum,nu,horizon)',
            'conditional': 'Y(T)+nu X_J/4<=I0+B_cross+C_E+K_G',
            'not_proved': 'the physical cubic budget or a new critical power gain'}


def physical_reconstruction():
    plus = lambda A, B: [[f.add(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]
    scale = lambda c, A: [[f.scale(c, a) for a in row] for row in A]
    project = lambda A: solenoidal_gradient(A)[1]
    pair = lambda A, B: am.pairing([a for row in A for a in row],
                                  [a for row in B for a in row])
    cubic = lambda A: -pair(A, f.matmul(A, A))
    new = [{}, {}, {}]
    data = [((0, 1, 1), (0, 1, -1), Q(0, -1)),
            ((1, 1, 0), (-2, 2, -2), Q(1)),
            ((2, -1, 1), (-3, -4, 2), Q(2, -2))]
    for k, v, c in data:
        for j in range(3):
            new[j][k] = c*v[j]
            new[j][tuple(-a for a in k)] = Q(c.x, -c.y)*v[j]
    new = [f.clean(a) for a in new]
    rows = []
    for label, u, expected, source_value in [
            ('old positive tensor reaction', f.fixture(), -Q(4992)/148225, Q(162768)/29645),
            ('positive reconstructed reaction', new, Q(896)/15, Q(1507328)/15)]:
        B = f.jac(u)
        P = f.hess(f.tensor_pressure(f.tensor(u, u)))
        F = scale(-1, plus(f.matmul(B, B), P))
        v, G = solenoidal_gradient(F)
        E = plus(F, scale(-1, G))
        f.equal(f.trace(B), {}, 'physical test datum is solenoidal')
        f.equal(f.trace(G), {}, 'reconstructed velocity is solenoidal')
        f.same_matrices(project(B), B, 'actual gradient fixed by reconstruction')
        f.same_matrices(project(G), G, 'solenoidal gradient projection is idempotent')
        f.same_matrices(project(P), [[{} for _ in range(3)] for _ in range(3)],
                        'pressure Hessian removed by output Leray projection')
        require(pair(G, E) == f.ZERO, 'orthogonal projection')
        require(pair(F, F) == pair(G, G)+pair(E, E), 'Pythagorean reconstruction')
        for j in range(3):
            derivative = lambda A: [[f.diff(a, j) for a in row] for row in A]
            f.same_matrices(project(derivative(F)), derivative(G),
                            'constant derivatives commute with reconstruction')
        omega = f.curl(v)
        stretching = am.pairing(omega, f.matvec(G, omega))
        require(cubic(G) == stretching == expected, 'exact genuine-gradient stretching sign')
        require(cubic(F) == source_value, 'retained full physical source cubic')
        require(f.trace(f.matmul(f.matmul(G, G), G)).get(f.ORIGIN, f.ZERO) == f.ZERO,
                'integrated Betchov identity for the reconstructed gradient')
        advB = [[f.adv(u, a) for a in row] for row in B]
        commutator = plus(advB, scale(-1, project(advB)))
        f.same_matrices(commutator, E, 'actual drift commutator equals discarded physical source')
        require(pair(E, E).x > 0, 'actual reconstruction does not commute with transport')
        for nu in (Q(1), Q(2)/7):
            tangent = wh.addv(hr.nonlinear(u), [f.scale(nu, f.lap(a)) for a in u])
            Bt = f.jac(tangent)
            f.same_matrices(plus(plus(Bt, advB),
                                [[f.scale(-nu, f.lap(a)) for a in row] for row in B]),
                            F, 'complete unforced NS gradient source at positive viscosity')
        rows.append({'label': label, 'Q_F': str(cubic(F)), 'Q_projected_F': str(stretching),
                     'discarded_source_squared': str(pair(E, E)),
                     'first_window_projected_cubic_coefficient': str(stretching/8)})
    return {'rows': rows, 'operator': 'Ghat(k)=Pi_k Jhat(k) k k^T/|k|^2; zero mode removed',
            'inherited_error': 'J-G=-(Id-G_projection) M',
            'actual_evolution': 'L G=G_projection(L J)+[u.grad,G_projection] J',
            'scope': 'G is a genuine auxiliary velocity gradient, not an independent NS solution',
            'refuted': 'universal nonpositive reconstructed first-window stretching',
            'not_refuted': 'the signed history allowance retaining viscosity, aging and inherited costs'}


def projected_parent_payment():
    G = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    P = s.Matrix(3, 3, s.symbols('p0:9', real=True))
    inner = lambda a, b: s.trace(a.T*b)
    zero(-2*inner(G, (G+P)**2)+2*inner(G, G**2)
         +2*inner(G, G*P+P*G+P**2), 'projected energy keeps every inherited cubic')
    A, S, ms, cg, nu, delta, x = s.symbols('A S M_star C_G nu delta x', positive=True)
    XM = 5*A/(2*nu*delta)
    a = (10*cg+2)*ms*s.sqrt(S*A)
    b = 4*cg*ms*s.sqrt(S*A*XM)+8*A/delta
    bank = a*a/(2*nu)+b
    zero(8*cg+2*(1+cg)-(10*cg+2), 'mixed parents and complete transport work')
    zero(nu*x*x/2+bank-(a*x+b)-nu*(x-a/nu)**2/2,
         'original-data parent and commutator absorption')
    zero(2-R(1, 2)-R(3, 2), 'diffusion remaining in the genuine-gradient energy')
    zero(R(3, 2)-1-R(1, 2), 'physical stretching allowance leaves coercivity')
    return {'transport_work': '<G,[u.grad,calG]J>=<u.grad G,E>',
            'a_G': str(a), 'b_G': str(b), 'B_G': str(bank),
            'payment': 'integral(|W_mixed|+|W_endpoint|+|W_transport|)<=nu X_G/2+B_G',
            'unconditional': 'Y_G(T)+(3nu/2)X_G+(2/delta)integral Y_G<=I0+B_G+2integral Q_G',
            'conditional': 'Y_G(T)+(nu/2)X_G<=I0+B_G+K_G',
            'OPEN': 'the same PGR6 signed physical stretching allowance K_G'}


def direction_chain_rule():
    r = s.Matrix(s.symbols('r0:3', real=True))
    v = s.Matrix(s.symbols('v0:3', real=True))
    source = s.Matrix(s.symbols('l0:3', real=True))
    nu = s.symbols('nu', positive=True)
    norm = s.sqrt(r.dot(r))
    xi = r/norm
    projector = s.eye(3)-xi*xi.T
    spatial_xi = projector*v/norm
    norm_rate = (s.Matrix([norm]).jacobian(r)*source)[0]-nu*(v.T*s.hessian(norm, r)*v)[0]
    zero(norm_rate-xi.dot(source)+nu*norm*spatial_xi.dot(spatial_xi),
         'complete magnitude chain rule for one spatial direction')
    rate = xi.jacobian(r)*source-nu*s.Matrix([(v.T*s.hessian(a, r)*v)[0] for a in xi])
    target = (projector*source/norm+2*nu*r.dot(v)/norm**2*spatial_xi
              +nu*spatial_xi.dot(spatial_xi)*xi)
    for value in rate-target:
        zero(value, 'normalized vorticity retains angular diffusion and magnitude drift')
    return {'magnitude': 'L r=(alpha-1/delta)r+xi.R-nu r|grad xi|^2',
            'direction': 'L xi=(Id-xi xi^T)(G xi+R/r)+2nu grad log r.grad xi+nu|grad xi|^2 xi',
            'R': 'A xi*r+B*zeta+(C(Q_delta)-zeta)/delta-[u.grad,C]M',
            'scope': 'pointwise where r=|eta|>0; energy work does not bound transverse R/r'}


def projected_transport_fixture():
    plus = lambda A, B: [[f.add(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]
    scale = lambda a, A: [[f.scale(a, x) for x in row] for row in A]
    project = lambda A: solenoidal_gradient(A)[1]
    pair = lambda A, B: am.pairing([a for row in A for a in row],
                                  [a for row in B for a in row])
    adv = lambda u, A: [[f.adv(u, x) for x in row] for row in A]
    curls = lambda A: f.curl(solenoidal_gradient(A)[0])
    value = lambda v: s.Matrix([s.Rational(str(f.evaluate(a))) for a in v])
    original = f.fixture()
    original[0] = f.add(original[0], {(0, 0, 1): Q(1), (0, 0, -1): Q(1)})
    q = s.Matrix([0, 19447, 974])
    rows, sources = [], []
    for sign in (1, -1):
        u = wh.scalev(sign, original)
        B = f.jac(u)
        pressure = f.tensor_pressure(f.tensor(u, u))
        F = scale(-1, plus(f.matmul(B, B), f.hess(pressure)))
        G = project(F)
        E = plus(F, scale(-1, G))
        c0 = curls(F)
        commutator = plus(adv(u, G), scale(-1, project(adv(u, F))))
        work = pair(G, commutator)
        require(work == pair(adv(u, G), E) == -sign*Q(68)/135,
                'opposite complete transport work with retained identical source')
        require(pair(G, adv(u, G)) == f.ZERO, 'actual solenoidal transport cancels')
        # A constant velocity mean makes no contribution to this work:
        # derivatives of G are in the projection range and E is orthogonal.
        for j in range(3):
            require(pair([[f.diff(a, j) for a in row] for row in G], E) == f.ZERO,
                    'constant mean transport is orthogonal to the inherited error')

        def source_derivative(ut):
            Bt = f.jac(ut)
            derivative = plus(f.matmul(Bt, B), f.matmul(B, Bt))
            pt = f.green(f.trace(derivative))
            f.equal(pt, f.tensor_pressure([[f.add(f.mul(ut[i], u[j]), f.mul(u[i], ut[j]))
                                           for j in range(3)] for i in range(3)]),
                    'complete time derivative of the physical pressure')
            return scale(-1, plus(derivative, f.hess(pt)))

        heat = source_derivative([f.lap(a) for a in u])
        nonlinear = source_derivative(hr.nonlinear(u))
        cv = value(c0)
        material_nonlinear = value(wh.addv(curls(nonlinear), [f.adv(u, a) for a in c0]))
        heat_turning = q.dot(value(curls(heat)))
        nonlinear_turning = q.dot(material_nonlinear)
        eulerian_nonlinear_turning = q.dot(value(curls(nonlinear)))
        require(cv == s.Matrix([R(5182, 3465), -R(1948, 17325), R(38894, 17325)]),
                'same nonzero generated vorticity observation for both parents')
        require(q.dot(cv) == 0, 'fixed original observer is transverse')
        require(heat_turning == R(9576712, 385), 'retained viscous turning')
        require(nonlinear_turning == sign*R(6019952039081284, 52807379625),
                'material nonlinear turning changes with the hidden parent')
        require(eulerian_nonlinear_turning == -sign*R(6295957294038836, 52807379625),
                'the exactly identical source is not an autonomous Eulerian state')
        for nu in (Q(1), Q(2)/7):
            ut = wh.addv(hr.nonlinear(u), [f.scale(nu, f.lap(a)) for a in u])
            Bt = f.jac(ut)
            f.same_matrices(plus(plus(Bt, adv(u, B)),
                                [[f.scale(-nu, f.lap(a)) for a in row] for row in B]),
                            F, 'full actual positive-viscosity gradient source')
            Ft = source_derivative(ut)
            f.same_matrices(Ft, plus(scale(nu, heat), nonlinear),
                            'complete physical source evolution including pressure')
            turning = q.dot(value(wh.addv(curls(Ft), [f.adv(u, a) for a in c0])))
            require(turning == s.Rational(str(nu.x))*heat_turning+nonlinear_turning,
                    'material turning retains noise and actual transport')
            require(sign*turning > 0, 'opposite material turning at the same positive viscosity')
        rows.append({'parent_sign': sign, 'commutator_work': str(work),
                     'nu1_material_turning_numerator': str(heat_turning+nonlinear_turning),
                     'nu1_eulerian_turning_numerator': str(heat_turning+eulerian_nonlinear_turning),
                     'first_window_transport_work_coefficient': str(work/2)})
        sources.append(F)
    f.same_matrices(sources[0], sources[1], 'full source fields identical for the opposite data')
    return {'rows': rows, 'datum': 'pressure_history_source.fixture()+2cos(z)e1',
            'source_vorticity_at_origin': list(map(str, cv)),
            'source_vorticity_norm_squared': str(cv.dot(cv)),
            'transverse_observer': list(map(str, q)),
            'actual_first_window': 'q.D_t xi_delta at t=delta tends to reported numerator/|C(F0)(0)|',
            'refuted': 'autonomous direction or transport-work evolution from the leading generated source alone',
            'not_refuted': 'coherence up to common rotation, the paid transport error, or the original-data signed stretching allowance'}


if __name__ == '__main__':
    report = {'clock': clock(), 'smoothing_and_energy': smoothing_and_energy(),
              'reaction': reaction_and_absorption(), 'physical_sources': physical_sources(),
              'reconstruction_payment': reconstruction_payment(),
              'physical_reconstruction': physical_reconstruction(),
              'projected_parent_payment': projected_parent_payment(),
              'direction_chain_rule': direction_chain_rule(),
              'projected_transport_fixture': projected_transport_fixture(),
              'certification': 'exact algebra; continuum statements analytic, not Lean-certified',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(report, indent=2, sort_keys=True))
