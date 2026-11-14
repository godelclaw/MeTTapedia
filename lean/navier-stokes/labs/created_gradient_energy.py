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


def relative_direction_history():
    # The squared sine ignores a sign reversal at either point. It is the
    # squared distance of the corresponding rank-one director projectors.
    import synchronous_pressure_history as shared
    a = s.Matrix(s.symbols('a0:3', real=True))
    b = s.Matrix(s.symbols('b0:3', real=True))
    h = s.Matrix(s.symbols('h0:3', real=True))
    k = s.Matrix(s.symbols('k0:3', real=True))
    variables = list(a)+list(b)
    defect = 1-a.dot(b)**2/(a.dot(a)*b.dot(b))
    gradient = s.Matrix([s.diff(defect, x) for x in variables])
    hessian = s.hessian(defect, variables)
    rate = lambda aa, bb, hh, kk: (-2*aa.dot(bb)*(hh.dot(bb)+aa.dot(kk))/(aa.dot(aa)*bb.dot(bb))
                                  +aa.dot(bb)**2/(aa.dot(aa)*bb.dot(bb))
                                  *(2*aa.dot(hh)/aa.dot(aa)+2*bb.dot(kk)/bb.dot(bb)))
    directors = a*a.T/a.dot(a)-b*b.T/b.dot(b)
    zero(s.trace(directors.T*directors)/2-defect, 'unoriented two-point coherence')
    zero((gradient.T*s.Matrix(list(h)+list(k)))[0]-rate(a, b, h, k),
         'complete relative-angle material rate')
    angular = a.cross(h)/a.dot(a)-b.cross(k)/b.dot(b)
    zero(rate(a, b, h, k)+2*a.dot(b)*angular.dot(a.cross(b))/(a.dot(a)*b.dot(b)),
         'only the signed relative angular velocity changes the angle')
    spin = s.Matrix([1, -2, 3])
    zero(rate(a, b, spin.cross(a), spin.cross(b)), 'common rigid rotation cancels')
    zero(rate(a, b, 2*a, -3*b), 'independent radial changes cancel')
    z = s.Matrix(s.symbols('z0:3', real=True))
    distance = s.sqrt(z.dot(z))
    zero(sum(s.diff(1/distance, x, 2) for x in z), 'Newtonian weight harmonic off the diagonal')
    zero(sum(s.diff(1/distance**2, x, 2) for x in z)-2/distance**4,
         'Lipschitz-coherence weight has its own relative diffusion term')
    val = lambda v, corner: s.Matrix([shared.ev(x, corner) for x in v])
    plus = lambda A, B: [[f.add(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]
    scale = lambda q, A: [[f.scale(q, x) for x in row] for row in A]
    curls = lambda A: f.curl(solenoidal_gradient(A)[0])

    # A simple full NS datum already defeats monotone pairwise coherence.
    cyclic = [og.vd.sine((0, 1, 0)), og.vd.sine((0, 0, 1)), og.vd.sine((1, 0, 0))]
    omega, B = f.curl(cyclic), f.jac(cyclic)
    p = f.tensor_pressure(f.tensor(cyclic, cyclic))
    f.equal(p, {}, 'cyclic initial pressure vanishes by the actual Poisson equation')
    for x in omega:
        f.equal(f.lap(x), f.scale(-1, x), 'viscous vorticity tangent is initially radial')
    xcorner, ycorner = (0, 0, 0), (0, 0, 1)
    av, bv = val(omega, xcorner), val(omega, ycorner)
    require(defect.subs(dict(zip(variables, list(av)+list(bv)))) == R(1, 3),
            'nonzero initial relative angle between intense vorticities')
    require(av.dot(av) == 3 and bv.dot(bv) == 2, 'both points exceed the fixed threshold one')
    cyclic_rows = []
    for sign in (1, -1):
        u = wh.scalev(sign, cyclic)
        w = f.curl(u)
        for nu in (Q(1), Q(2)/7):
            ut = wh.addv(hr.nonlinear(u), [f.scale(nu, f.lap(q)) for q in u])
            material = wh.addv(f.curl(ut), [f.adv(u, q) for q in w])
            wh.same_vectors(material, wh.addv(f.matvec(f.jac(u), w),
                                             [f.scale(nu, f.lap(q)) for q in w]),
                            'actual unforced material vorticity equation at positive viscosity')
            exact = rate(val(w, xcorner), val(w, ycorner),
                         val(material, xcorner), val(material, ycorner))
            require(exact == -sign*R(2, 3), 'opposite genuine relative-coherence rates')
            require((val(u, xcorner)-val(u, ycorner))[2] == 0,
                    'material separation has zero first radial rate in this fixture')
            Bt = f.jac(ut)
            pt = f.green(f.trace(plus(f.matmul(Bt, f.jac(u)), f.matmul(f.jac(u), Bt))))
            require(bool(pt), 'pressure is generated; it is not set to zero throughout the history')
        cyclic_rows.append({'parent_sign': sign, 'material_sine_square_rate': str(-sign*R(2, 3)),
                            'half_Holder_quotient_rate': str(-sign*4/(3*s.pi))})

    # Retain the earlier reconstructed-source adversary and its full pressure.
    u = f.fixture()
    u[0] = f.add(u[0], {(0, 0, 1): Q(1), (0, 0, -1): Q(1)})
    B = f.jac(u)
    F = scale(-1, plus(f.matmul(B, B), f.hess(f.tensor_pressure(f.tensor(u, u)))))
    c = curls(F)
    cvx, cvy = val(c, (0, 0, 0)), val(c, (1, 0, 0))
    d0 = defect.subs(dict(zip(variables, list(cvx)+list(cvy))))
    require(d0 == R(131512045234987, 163061418942379), 'exact created relative angle')
    reconstructed_rows = []
    for sign in (1, -1):
        v = wh.scalev(sign, u)
        vb = f.jac(v)
        vp = f.tensor_pressure(f.tensor(v, v))
        vF = scale(-1, plus(f.matmul(vb, vb), f.hess(vp)))
        f.same_matrices(vF, F, 'identical entire generated source for opposite parents')
        vt = wh.addv(hr.nonlinear(v), [f.lap(q) for q in v])
        vbt = f.jac(vt)
        square_rate = plus(f.matmul(vbt, vb), f.matmul(vb, vbt))
        pt = f.green(f.trace(square_rate))
        f.equal(pt, f.tensor_pressure([[f.add(f.mul(vt[i], v[j]), f.mul(v[i], vt[j]))
                                       for j in range(3)] for i in range(3)]),
                'relative-angle test retains the full pressure time derivative')
        Ft = scale(-1, plus(square_rate, f.hess(pt)))
        material = wh.addv(curls(Ft), [f.adv(v, q) for q in c])
        exact = s.factor(rate(cvx, cvy, val(material, (0, 0, 0)), val(material, (1, 0, 0))))
        require((5 < exact < 6) if sign == 1 else (-2 < exact < -1),
                'opposite relative reorientation rather than common rotation')
        reconstructed_rows.append({'parent_sign': sign, 'material_sine_square_rate': str(exact)})

    # The complete shared-diffusion chain term has both signs on actual
    # source profiles; it is not the complete physical time derivative.
    covariance_rows = []
    first = val(c, (0, 0, 0))
    first_jets = [val([f.diff(q, j) for q in c], (0, 0, 0)) for j in range(3)]
    for corner, expected in [((1, 0, 0), 1), ((1, 0, 1), -1)]:
        second = val(c, corner)
        second_jets = [val([f.diff(q, j) for q in c], corner) for j in range(3)]
        H = hessian.subs(dict(zip(variables, list(first)+list(second))))
        independent = -sum((x.T*H[:3, :3]*x)[0]+(y.T*H[3:, 3:]*y)[0]
                           for x, y in zip(first_jets, second_jets))
        covariance = -2*sum((x.T*H[:3, 3:]*y)[0] for x, y in zip(first_jets, second_jets))
        shared_rate = s.factor(independent+covariance)
        require(expected*shared_rate > 0 and expected*covariance > 0,
                'shared angle diffusion and its covariance have both signs')
        covariance_rows.append({'second_corner_in_pi_over_two': list(corner),
                                'covariance_at_nu1': str(s.factor(covariance)),
                                'shared_chain_term_at_nu1': str(shared_rate)})
    return {'cyclic_actual_vorticity': cyclic_rows, 'created_initial_defect': str(d0),
            'created_relative_reorientation': reconstructed_rows,
            'created_shared_diffusion': covariance_rows,
            'source_law': '-2(a.b)/(a^2 b^2)*(a cross h/a^2-b cross k/b^2).(a cross b)',
            'joint_noise': 'L_shared d=L_independent d-2nu sum (partial_j a)^T Hess_ab(d) partial_j b',
            'separation': 'L_shared(d/rho^p)=rho^(-p)L_shared d-p*d*rho^(-p-2)*(u(x)-u(y)).(x-y)',
            'refuted': 'monotone material pairwise coherence and automatic favorable shared angular diffusion',
            'not_refuted': 'a finite original-data history allowance, a larger original threshold, or a uniform bound at all running maxima',
            'scope': 'all normalization identities require nonzero vectors; actual first-window transfers are analytic'}


def coherence_record_heat():
    x = s.symbols('x', real=True)
    a, n, nu = s.symbols('a n nu', positive=True)
    r = s.symbols('r', nonnegative=True)
    q = R(1, 8)

    def trig_zero(expr, variable, label):
        # Exact polynomial reduction modulo cos(variable)^2+sin(variable)^2=1.
        numerator = s.together(expr).as_numer_denom()[0]
        C, S = s.symbols('C S', real=True)
        polynomial = s.expand(s.expand_trig(numerator)).subs(
            {s.cos(variable): C, s.sin(variable): S})
        zero(s.rem(polynomial, C*C+S*S-1, C), label)

    U = a/n*((1-q)*s.cos(x)+r*s.cos(3*x)/24)
    W = a/n*((1+q)*s.sin(x)+r*s.sin(3*x)/24)
    temporal = lambda value: -nu*n*n*a*s.diff(value, a)-8*nu*n*n*r*s.diff(value, r)
    for value in (U, W):
        zero(temporal(value)-nu*n*n*s.diff(value, x, 2), 'exact complete heat evolution')
    B = s.Matrix([[0, n*s.diff(U, x), 0], [0, 0, 0], [0, n*s.diff(W, x), 0]])
    velocity = s.Matrix([U, 0, W])
    omega = s.Matrix([n*s.diff(W, x), 0, -n*s.diff(U, x)])
    require(B*B == s.zeros(3) and B*velocity == s.zeros(3, 1),
            'actual nonlinear source and canonical pressure vanish throughout the history')
    zero(omega.dot(B*omega), 'physical vortex stretching vanishes throughout the history')
    X = (1+q)*s.cos(x)+q*r*s.cos(3*x)
    Y = (1-q)*s.sin(x)+q*r*s.sin(3*x)
    for value in omega-s.Matrix([a*X, 0, a*Y]):
        zero(value, 'actual curl agrees with the two helical Fourier components')
    m = 1+s.cos(2*x)/4
    trig_zero(X.subs(r, 1)-m*s.cos(x), x, 'original phase is exactly uniform')
    trig_zero(Y.subs(r, 1)-m*s.sin(x), x, 'original amplitude is positive and nonconstant')
    phase_y = n*(X*s.diff(Y, x)-Y*s.diff(X, x))/(X*X+Y*Y)
    trig_zero(phase_y.subs(r, 1)-n, x, 'initial global Lipschitz coherence maximum')
    phase_t = -8*nu*n*n*r*(X*s.diff(Y, r)-Y*s.diff(X, r))/(X*X+Y*Y)
    trig_zero(phase_t.subs(r, 1)-2*nu*n*n*s.diff(m, x)/m, x,
              'normalization retains the amplitude-gradient drift')
    slope_r = s.factor(s.diff(phase_y, r).subs({r: 1, x: s.pi/2}))
    zero(slope_r+n/3, 'direction gradient grows at an original amplitude minimum')
    rate_C2 = -8*nu*n*n*2*n*slope_r
    zero(rate_C2-16*nu*n**4/3, 'strict global coherence-record growth')
    trig_zero(phase_y.subs(r, 0)-n*(1-q*q)/(1+q*q+2*q*s.cos(2*x)), x,
              'limiting elliptic polarization has its full phase gradient')
    zero(((1+q)/(1-q))**2-R(81, 49), 'limiting global coherence maximum')

    tau = s.symbols('tau', positive=True)
    g = s.sin(tau)**2/tau
    gp = s.diff(g, tau)
    trig_zero(gp-s.sin(tau)*(2*tau*s.cos(tau)-s.sin(tau))/tau**2, tau,
              'critical global half-Holder separation')
    trig_zero(s.diff(g, tau, 2)-2*s.cos(2*tau)/tau+2*gp/tau, tau,
              'radial curvature at the global maximum')
    C, S = s.symbols('C S', positive=True)
    zero((2*tau*S*C-S*S).subs(S, 2*tau*C), 'root tan(tau)=2tau gives stationarity')
    pair_rate = 2*nu*n**3*s.sin(2*tau)*s.sin(tau)/(tau*(1-s.cos(tau)/4))
    numerator = s.expand_trig(pair_rate)*(1-s.cos(tau)/4)
    zero((numerator.subs({s.sin(tau): S, s.cos(tau): C})
          -8*nu*n**3*S*C*C).subs(S, 2*tau*C),
         'positive critical-coherence rate at an actual global maximizer')

    # Any admissible noise correlation gives a PSD joint covariance.
    # At this maximum the initial quotient depends only on separation,
    # with a negative relative Hessian. Synchronous noise attains zero.
    d = s.symbols('d0:3', positive=True)
    covariance = s.Matrix(3, 3, s.symbols('c0:9', real=True))
    relative_hessian = -s.diag(*d)
    joint_hessian = relative_hessian.row_join(-relative_hessian).col_join(
        (-relative_hessian).row_join(relative_hessian))
    sigma = s.eye(3).row_join(covariance).col_join(covariance.T.row_join(s.eye(3)))
    zero(-s.trace(sigma*joint_hessian)
         -2*sum(d[j]*(1-covariance[j, j]) for j in range(3)),
         'all noise correlations retain the positive physical record production')

    lower = 1-2*q
    phase_bound = n*(1+4*q)/lower
    parameter_bound = 3*n*q/lower+n*(1+4*q)*q/lower**2
    zero(phase_bound-2*n, 'uniform original-data direction bound')
    zero(parameter_bound-5*n/6, 'full-history critical coherence variation budget')
    zero(2*phase_bound*parameter_bound-10*n*n/3, 'full-history Lipschitz coherence variation budget')
    for coefficient in (parameter_bound, 2*phase_bound*parameter_bound):
        reserve = coefficient*r
        zero(-temporal(reserve)-8*nu*n*n*coefficient*r, 'one carried nonnegative remaining reserve')
    E0 = s.integrate((U*U+W*W).subs(r, 1), (x, 0, 2*s.pi))/(2*s.pi)
    Z0 = s.integrate((omega.dot(omega)).subs(r, 1), (x, 0, 2*s.pi))/(2*s.pi)
    zero(E0-R(293, 288)*a*a/(n*n), 'complete original kinetic energy')
    zero(Z0-R(33, 32)*a*a, 'complete original gradient energy')
    return {'exact_flow': 'u=(U(y,t),0,W(y,t)); a=A exp(-nu n^2 t), r=exp(-8nu n^2 t)',
            'initial_C2': 'n^2', 'initial_C2_right_derivative': str(rate_C2),
            'limiting_C2': '81*n^2/49', 'uniform_C2_bound': '4*n^2',
            'initial_C1': 'n*sin(tau)^2/tau, tan(tau)=2tau in (pi/4,pi/2)',
            'positive_C1_record_rate_lower_bound': str(pair_rate),
            'remaining_reserves': {'C1': '5*n*r/6', 'C2': '10*n^2*r/3'},
            'source_free': 'B^2=pressure=F=J=G=eta_created=0 at ALL times',
            'noise_control_test': 'minimum over all marginal-preserving noise correlations of L_C(C1_quotient) equals its strictly positive time derivative at this global maximum',
            'refuted': 'free nonincrease of the global coherence maximum from viscosity or noise coupling alone',
            'not_refuted': 'the paid prepared reserve, a larger full-datum amplitude threshold, or PGR6 for generated stretching',
            'certification': 'finite exact identities; global maxima, total variation and all-correlation arguments analytic'}


def inherited_critical_sparseness():
    """Check the inherited-volume price and the need for one joint line.

    Chebyshev, spherical averaging and the PDE use of the existing parent
    bound are analytic. The cone example is kinematic, not an NS history.
    """
    m, volume, eps, c, nu, omega, q, t = s.symbols(
        'M volume eps c nu Omega q t', positive=True)
    radius = c*s.sqrt(nu/omega)
    density = m**3/(eps**3*omega**3*volume*radius**3)
    zero(density-m**3/(volume*eps**3*c**3*nu**R(3, 2)*omega**R(3, 2)),
         'inherited L3 high-set volume at the critical radius')
    threshold = (2/volume)**R(2, 3)*m*m/(eps*eps*c*c*nu*q*q)
    zero(s.powdenest(density.subs(omega, threshold*t*t), force=True)
         -q**3/(2*t**3), 'original threshold pays half the joint volume budget')
    require(s.diff(q**3/(2*t**3), t).is_negative,
            'the inherited volume bound improves at every higher level')
    sparse_radius = (2/volume)**R(1, 3)*m/(eps*q*omega)
    zero(s.powdenest((sparse_radius/radius)**2, force=True)-threshold/omega,
         'inherited sparse radius Omega^-1 improves on the critical Omega^-1/2 radius')

    # Average full-diameter occupation over unit directions. Rearrangement
    # maximizes the radial weight |z|^-2 at the centered ball of equal volume.
    rho, delta, rad = s.symbols('rho delta rad', positive=True)
    small_radius = rho*delta**R(1, 3)
    weighted = s.integrate(4*s.pi, (rad, 0, small_radius))
    zero(weighted/(4*s.pi*rho)-delta**R(1, 3),
         'spherical diameter average gives the cube-root density on the SAME radius')
    zero(2*(q**3/2)-q**3, 'unite the two bad sets before selecting a direction')
    lam, epsilon = R(32, 65), R(16, 65)
    line_density = R(9, 10)
    zero(lam-epsilon-R(16, 65), 'generated and inherited levels add to the physical cutoff')
    require(line_density < R(15, 16), 'strict margin for the certified sparse-slice consumer')
    zero(line_density**3/2-R(729, 2000), 'each set receives one joint volume allowance')
    signed_generated, signed_parent = s.symbols('signed_generated signed_parent', real=True)
    zero(lam*omega-(signed_generated+signed_parent)
         -((lam-epsilon)*omega-signed_generated+epsilon*omega-signed_parent),
         'same signed component gives the exact high-set inclusion')

    # Two open cones each miss a whole diameter; their union contains every
    # nonzero point. Thus separate existential line witnesses cannot be glued.
    cone_a = s.diag(1, -R(1, 2), 1)
    cone_b = s.diag(-R(1, 2), 1, 1)
    require(cone_a[1, 1] < 0 and cone_b[0, 0] < 0,
            'each cone is empty on its own chosen diameter')
    require(cone_a+cone_b == s.diag(R(1, 2), R(1, 2), 2),
            'positive sum forces their union to fill every diameter except its center')
    require(all(value > 0 for value in (cone_a+cone_b).diagonal()),
            'no nonzero vector lies outside both cones')
    return {'inherited_vorticity': 'zeta=curl a, grad a=calG(M), SAME sliding NS history',
            'uniform_L3_bound': 'Mcal=V_D^(1/3)*sqrt(2)*C_G*M_star in physical volume',
            'critical_ball_parent_fraction': str(s.factor(density)),
            'original_threshold': str(threshold),
            'line_choice': 'unite generated and parent bad sets in 3D, then choose ONE diameter',
            'same_radius_volume_to_line': 'volume fraction d gives some diameter fraction <= d^(1/3)',
            'physical_cutoff': str(lam), 'generated_cutoff': str(lam-epsilon),
            'parent_cutoff': str(epsilon), 'each_volume_budget': '729/2000',
            'joint_line_density': str(line_density),
            'counterexample': 'separate sparse lines do NOT imply a sparse line for their union; open-cone example is kinematic',
            'OPEN': 'generated eta critical-volume sparseness at actual running physical peaks AND compatible physical analytic extension',
            'scope': 'inherited part only; no generated self-stretching payment or whole power-gap closure'}


def beltrami_created_history():
    """Retain the full physical heat flow and the projected material history.

    The small-window expansion and the all-time allowance are analytic.
    Positive auxiliary stretching is not a new physical amplitude record.
    """
    plus = lambda *ms: [[f.add(*(m[i][j] for m in ms)) for j in range(3)] for i in range(3)]
    scale = lambda c, m: [[f.scale(c, x) for x in row] for row in m]
    pair = lambda a, b: am.pairing([x for row in a for x in row], [x for row in b for x in row])
    project = lambda m: solenoidal_gradient(m)[1]
    lap = lambda m: [[f.lap(x) for x in row] for row in m]
    cubic = lambda a: -pair(a, f.matmul(a, a))
    variation = lambda a, b: (-pair(b, f.matmul(a, a))
                             -pair(a, plus(f.matmul(a, b), f.matmul(b, a))))
    sx, sy, sz = [og.vd.sine(k) for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    cx, cy, cz = [og.cosine(k) for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    u = [f.add(sz, f.scale(3, cy)), f.add(f.scale(2, sx), cz),
         f.add(f.scale(3, sy), f.scale(2, cx))]
    wh.same_vectors(f.curl(u), u, 'ABC datum is a genuine Beltrami eigenfield')
    wh.same_vectors(hr.nonlinear(u), [{}, {}, {}], 'full Leray nonlinearity vanishes')
    B = f.jac(u)
    p = f.scale(-Q(1)/2, f.dot(u, u))
    adv = lambda m: [[f.adv(u, x) for x in row] for row in m]
    F = adv(B)
    f.equal(f.lap(p), f.scale(-1, f.trace(f.matmul(B, B))), 'complete physical pressure')
    f.same_matrices(F, scale(-1, plus(f.matmul(B, B), f.hess(p))),
                    'nonzero material source retained on the exact heat evolution')
    f.same_matrices(project(F), [[{} for _ in range(3)] for _ in range(3)],
                    'first projected material source vanishes')
    require(am.pairing(u, u) == pair(B, B) == Q(14), 'complete original energy and enstrophy')
    require(pair(F, F) == Q(49), 'material source is not zero')
    require(cubic(B) == f.ZERO, 'physical integrated stretching is zero')

    H = project(adv(F))
    K = scale(-Q(1)/6, H)
    EulerL = scale(Q(1)/24, project(adv(adv(F))))
    heatL = plus(scale(-Q(1)/24, plus(lap(H), project(adv(lap(F))))),
                 scale(Q(7)/24, H))
    require(pair(B, H) == -pair(F, F), 'skew-adjoint transport returns from the discarded range')
    require(pair(B, K) == Q(49)/6 and pair(K, K) == Q(7291)/1200,
            'the first nonzero created gradient has a strictly positive original norm')
    require(cubic(K) == f.ZERO, 'sixth window coefficient cancels')
    require(variation(K, heatL) == f.ZERO, 'viscous contribution at seventh order cancels')
    require(variation(K, EulerL) == Q(122647)/691200,
            'positive seventh-order created self-stretching')
    rows = []
    for nu in (Q(1), Q(2)/7):
        b = [scale((-nu)**n/Q(s.factorial(n)), B) for n in range(4)]
        uc = [wh.scalev((-nu)**n/Q(s.factorial(n)), u) for n in range(4)]
        m = [B]
        for n in range(1, 4):
            source = [[[f.adv(uc[a], x) for x in row] for row in m[n-1-a]] for a in range(n)]
            m.append(scale(Q(1)/(n+1), plus(b[n], scale(nu, lap(m[n-1])),
                                           scale(-1, plus(*source)))))
        g = [project(plus(b[n], scale(-1, m[n]))) for n in range(1, 4)]
        f.same_matrices(g[0], [[{} for _ in range(3)] for _ in range(3)], 'first window coefficient')
        f.same_matrices(g[1], K, 'independent complete window recurrence at second order')
        f.same_matrices(g[2], plus(EulerL, scale(nu, heatL)),
                        'independent complete window recurrence at third order')
        rows.append({'nu': str(nu), 'Q_G_seventh_coefficient': str(variation(K, g[2]))})

    # This is an all-time allowance for the SAME exact heat NS class, from
    # its known physical heat dissipation and the existing parent payment.
    S, Z0, AE, XM, nu = s.symbols('S Z0 A_E X_M nu', positive=True)
    X = Z0/nu+2*XM
    C = S**R(3, 4)*(4*Z0)**R(1, 2)*(4*AE)**R(1, 4)*X**R(3, 4)
    zero(R(3, 4)-R(1, 2)-R(1, 4), 'spend a known pointwise enstrophy cap before time Holder')
    zero(R(1, 4)+R(3, 4)-1, 'both remaining time factors use original finite integrals')
    return {'physical_flow': 'u(t)=exp(-nu*t)*(sin z+3 cos y, 2 sin x+cos z, 3 sin y+2 cos x)',
            'exact_physical_E0_Z0': '14', 'physical_integrated_stretching': 'zero at ALL times',
            'material_source_squared': '49 at t=0',
            'first_window': 'G_delta(delta)=delta^2*K+delta^3*(EulerL+nu*heatL)+O(delta^4)',
            'created_leading_squared': '7291/1200',
            'created_self_stretching': 'Q_G(delta)=122647*delta^7/691200+O(delta^8)>0 for small ORIGINAL delta',
            'positive_viscosity_checks': rows,
            'all_time_abs_cubic_allowance': str(C), 'PGR6_allowance': 'K_G=2*C_heat for this exact heat NS class',
            'remaining_reserve': 'C_heat-integral_delta^T |Q_G| >= 0, with no reset at seams',
            'refuted': 'a positive created-gradient self-reaction necessarily represents a new physical vorticity record',
            'not_refuted': 'PGR6 or a finite original allowance; every physical amplitude maximum here decays',
            'OPEN': 'new physical records and complete coupled renewal outside the paid heat class'}


if __name__ == '__main__':
    report = {'clock': clock(), 'smoothing_and_energy': smoothing_and_energy(),
              'reaction': reaction_and_absorption(), 'physical_sources': physical_sources(),
              'reconstruction_payment': reconstruction_payment(),
              'physical_reconstruction': physical_reconstruction(),
              'projected_parent_payment': projected_parent_payment(),
              'direction_chain_rule': direction_chain_rule(),
              'projected_transport_fixture': projected_transport_fixture(),
              'relative_direction_history': relative_direction_history(),
              'coherence_record_heat': coherence_record_heat(),
              'inherited_critical_sparseness': inherited_critical_sparseness(),
              'beltrami_created_history': beltrami_created_history(),
              'certification': 'exact algebra; continuum statements analytic, not Lean-certified',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(report, indent=2, sort_keys=True))
