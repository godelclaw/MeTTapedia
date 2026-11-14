#!/usr/bin/env python3
"""Exact checks for the stress-memory deficit and actual NS stretching.

Universal inequalities and the continuum continuation implication are
proved analytically in README.md. These checks are not Lean PDE proofs.
The periodic fixture uses the complete projected NS tangent, not a
closed Fourier truncation or a prescribed memory history.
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


def inner(a, b):
    return s.trace(a.T*b)


def curl_matrix(b):
    return s.Matrix([b[2, 1]-b[1, 2], b[0, 2]-b[2, 0], b[1, 0]-b[0, 1]])


def shear_split():
    a, b, c, d, e, f0, g, h = s.symbols('a b c d e f g h', real=True)
    B = s.Matrix([[a, b, c], [d, e, f0], [g, h, -a-e]])
    N = s.Matrix([[0, b, c], [0, 0, 0], [0, 0, 0]])
    Q0 = B-N
    transverse = B.copy()
    transverse[0, :] = s.zeros(1, 3)
    omega, wN, rho = map(curl_matrix, (B, N, Q0))
    require(N*wN == s.zeros(3, 1) and wN.T*N == s.zeros(1, 3),
            'rank-one trace-free shear has both required curl cancellations')
    zero(inner(N, Q0), 'orthogonal shear and remainder')
    zero(inner(Q0, Q0)-inner(transverse, transverse)-a*a,
         'trace correction in the full remainder')
    zero(2*(e*e+(a+e)**2)-a*a-(a+2*e)**2,
         'trace-free constraint pays the normal component')
    zero((omega.T*B*omega)[0]-(omega.T*Q0*omega)[0]-(rho.T*N*rho)[0],
         'complete cubic stretching split')
    for M in (B, Q0):
        zero(2*inner(M, M)-curl_matrix(M).dot(curl_matrix(M))
             -inner(M+M.T, M+M.T)/2, 'curl norm bound as a square identity')
    x, y, z = s.symbols('x y z', real=True)
    zero((b*b+c*c)*(y*y+z*z)-(b*y+c*z)**2-(b*z-c*y)**2,
         'rank-one symmetric contraction bound')
    zero((x*x+y*y+z*z)**2-4*x*x*(y*y+z*z)
         -(x*x-y*y-z*z)**2, 'factor one half in shear quadratic form')
    zero(R(25, 4)*12-75, 'pointwise stretching constant')
    require(R(3, 4)**2 > R(1, 2), 'second eigenvalue is below three quarters')
    rotation = s.Matrix([[-R(1, 2), -s.sqrt(3)/2, 0],
                         [s.sqrt(3)/2, -R(1, 2), 0], [0, 0, 1]])
    require(rotation.trace() == 0 and rotation*rotation.T == s.eye(3),
            'three-dimensional isotropic-source calibration')
    w = curl_matrix(rotation)
    zero((w.T*rotation*w)[0]-3, 'isotropic source can stretch positively')
    return {'universal_bound': '|omega^T B omega|^2 <= 75*|B|^4*h',
            'hypotheses': 'trace B=0; A positive semidefinite; Frobenius norm A<=1; h=(I-A):BB^T',
            'orthogonal_remainder_bound': '|Q|^2<=12*h',
            'isotropic_source_stretching': '3'}


def smooth_norm():
    x = s.Matrix(s.symbols('x0:3', real=True))
    v = s.Matrix(s.symbols('v0:3', real=True))
    k, t, r = s.symbols('k t r', positive=True)
    C = x+t*v
    radius = s.sqrt(k*k+C.dot(C))
    a = C/radius
    s0 = radius.subs(t, 0)
    first = v/s0-x*x.dot(v)/s0**3
    second = -2*v*x.dot(v)/s0**3-x*v.dot(v)/s0**3+3*x*x.dot(v)**2/s0**5
    for i in range(3):
        zero(s.diff(a[i], t).subs(t, 0)-first[i], 'full first derivative of normalized memory')
        zero(s.diff(a[i], t, 2).subs(t, 0)-second[i], 'full second derivative of normalized memory')
    hessian = (x/s0).jacobian(x).subs({x[0]: r, x[1]: 0, x[2]: 0})
    require(s.simplify(hessian) == s.diag(k*k/(k*k+r*r)**R(3, 2),
                                          1/s.sqrt(k*k+r*r), 1/s.sqrt(k*k+r*r)),
            'positive radial and transverse diffusion costs')
    # This is a local convexity calibration, not a reachable fluid-history claim.
    c, b = s.symbols('c b', real=True)
    h = (1-c/s.sqrt(1+c*c))*b*b
    joint = s.hessian(h, (c, b)).subs({c: R(3, 4), b: 1})
    direction = s.Matrix([1, R(32, 25)])
    curvature = (direction.T*joint*direction)[0]
    zero(curvature+R(1792, 3125), 'joint memory/gradient deficit is not convex')
    return {'Phi': 'sqrt(k^2+|C|^2)-k', 'A': 'C/sqrt(k^2+|C|^2)',
            'reserve': 'E+integral Phi', 'initial_reserve': 'E0',
            'paid': '2*nu*integral H + nu*integral HessPhi[grad C,grad C] <= E0',
            'local_joint_curvature': str(curvature)}


def chain_rule():
    t = s.symbols('t', real=True)
    nu, k = R(2, 7), s.Integer(12)
    O = s.Matrix([[R(3, 5), -R(4, 5), 0], [R(4, 5), R(3, 5), 0], [0, 0, 1]])
    C = O*s.diag(3, 4, 0)*O.T
    V = s.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]])
    Cxx = s.Matrix([[1, 2, 3], [2, 4, 0], [3, 0, 1]])
    B = s.Matrix([[1, 2, -1], [3, -2, 1], [2, 1, 1]])
    J = s.Matrix([[2, 1, 3], [-1, 1, 2], [0, 3, -3]])
    Bxx = s.Matrix([[0, 1, -1], [2, 1, 0], [3, 2, -1]])
    P = s.Matrix([[1, 2, 0], [2, -3, 1], [0, 1, 2]])
    G = B*B.T
    require(C*G != G*C, 'chain rule retains noncommuting source and memory')
    radius = s.sqrt(k*k+inner(C, C))
    A = C/radius
    def dA(W):
        return W/radius-C*inner(C, W)/radius**3
    def ddA(W):
        return -2*W*inner(C, W)/radius**3-C*inner(W, W)/radius**3+3*C*inner(C, W)**2/radius**5
    def deficit(c, b):
        return inner(s.eye(3)-c/s.sqrt(k*k+inner(c, c)), b*b.T)
    spatial = deficit(C+t*V+t*t*Cxx/2, B+t*J+t*t*Bxx/2)
    material = deficit(C+t*(2*nu*G+nu*Cxx), B+t*(-B*B-P+nu*Bxx))
    actual = s.diff(material, t).subs(t, 0)-nu*s.diff(spatial, t, 2).subs(t, 0)
    DG = -B*G-G*B.T-P*B.T-B*P-2*nu*J*J.T
    predicted = (inner(s.eye(3)-A, DG)-2*nu*inner(dA(G), G)
                 +nu*inner(ddA(V), G)+2*nu*inner(dA(V), J*B.T+B*J.T))
    zero(actual-predicted, 'full parabolic deficit chain rule with every spatial derivative')
    return {'noncommuting_chain_value': str(predicted),
            'retained': ['strain', 'pressure Hessian', 'weighted gradient diffusion',
                         'source-square Hessian', 'memory Hessian gradient term', 'mixed source gradient']}


def periodic_datum():
    waves = [(1, 1, 0), (1, -1, 1), (2, 0, 1)]
    u = wh.addv(*(wh.project([og.cosine(k) if j < 2 else og.vd.sine(k), {}, {}])
                  for j, k in enumerate(waves)))
    B, omega = f.jac(u), f.curl(u)
    f.equal(f.trace(B), {}, 'actual datum is divergence-free')
    G = [[f.add(*(f.mul(B[i][l], B[j][l]) for l in range(3)))
          for j in range(3)] for i in range(3)]
    pair = lambda a, b: am.pairing([a], [b])
    enstrophy = am.pairing(omega, omega)
    lap = [f.lap(a) for a in u]
    dissipation = am.pairing(lap, lap)
    stretching = sum((pair(f.mul(omega[i], omega[j]), B[i][j])
                      for i in range(3) for j in range(3)), f.ZERO)
    quartic = sum((pair(a, a) for row in G for a in row), f.ZERO)
    require((enstrophy, dissipation, stretching, quartic)
            == (Q(2), Q(13)/2, Q(13)/60, Q(1217)/300), 'exact physical coefficients')
    P = f.hess(f.tensor_pressure(f.tensor(u, u)))
    nonlinear = hr.nonlinear(u)
    for viscosity in (Q(1), Q(2)/7):
        tangent = wh.addv(nonlinear, wh.scalev(viscosity, lap))
        Bt = f.jac(tangent)
        for i in range(3):
            for j in range(3):
                actual = f.add(*(f.add(f.mul(Bt[i][l], B[j][l]), f.mul(B[i][l], Bt[j][l]))
                                 for l in range(3)))
                reaction = f.add(*(f.add(f.mul(B[i][l], G[l][j]), f.mul(G[i][l], B[j][l]),
                                         f.mul(P[i][l], B[j][l]), f.mul(B[i][l], P[l][j]))
                                  for l in range(3)))
                loss = f.add(*(f.mul(f.diff(B[i][l], d), f.diff(B[j][l], d))
                               for d in range(3) for l in range(3)))
                expected = f.add(f.scale(-1, f.adv(u, G[i][j])), f.scale(viscosity, f.lap(G[i][j])),
                                 f.scale(-1, reaction), f.scale(-2*viscosity, loss))
                f.equal(actual, expected, 'complete physical source evolution')
        zprime = 2*sum((pair(B[i][j], Bt[i][j]) for i in range(3) for j in range(3)), f.ZERO)
        require(zprime == 2*stretching-2*viscosity*dissipation, 'full NS enstrophy tangent')
        hp = zprime-2*viscosity*quartic  # k=1 at unit amplitude, C(0)=0.
        require(hp == Q(13)/30-Q(3167)*viscosity/150, 'actual deficit derivative')
    amp, nu = s.symbols('amp nu', positive=True)
    hp = R(13, 30)*amp**3-R(3167, 150)*nu*amp**2
    zero(hp.subs(amp, 50*nu)-R(4150, 3)*nu**3, 'positive-viscosity increasing deficit')
    zero(hp.subs(amp, R(3167, 65)*nu), 'exact amplitude threshold for k=amp^2')
    return {'energy': str(am.pairing(u, u)), 'Z0': str(enstrophy), 'D0': str(dissipation),
            'g0': str(stretching), 'integral_G_squared': str(quartic),
            'prescribed_original_k': 'amp^2', 'H_prime_zero': str(hp),
            'at_amp_50nu': '4150*nu^3/3 > 0',
            'scope': 'actual smooth periodic NS initially increases H; no failure of a full-datum integrated allowance'}


def continuation():
    zero(R(1, 4)-R(1, 4)/2-R(3, 4)/6, 'spatial interpolation for gradient L4')
    S, nu, H, Z, x = s.symbols('S nu H Z x', positive=True)
    coefficient = s.sqrt(75)*S**R(3, 4)
    a = 2*coefficient*Z**R(1, 4)*s.sqrt(H)
    optimum = 3*a/(4*nu)  # x is D^(1/4).
    optimum_value = (a*x**3-nu*x**4).subs(x, optimum)
    target = R(151875, 16)*S**3*H**2*Z/nu**3
    zero(optimum_value-target, 'exact Young continuation coefficient')
    y = s.symbols('y', nonnegative=True)
    zero(3*y**4-4*y**3+1-(y-1)**2*(3*y**2+2*y+1),
         'universal Young nonnegative gap')
    return {'paid_time_cost': 'integral H <= E0/(2*nu)',
            'OPEN_time_cost': 'integral H^2 <= K(u0,nu,horizon,k) on every same-datum prefix',
            'conditional_gradient_bound': 'Z(t)<=Z0*exp(151875*S^3*K/(16*nu^3))',
            'domains': 'R3 and T3; periodic gradients have zero spatial mean'}


def inverse_memory_gradient(calibration):
    """Check the joint metric square, retaining its full physical source.

    The noncommuting jets check algebra, not reachability of the chosen
    matrices. The shear calibration below uses an actual unforced flow.
    Construction, comparison and continuation remain analytic.
    """
    t = s.symbols('t', real=True)
    nu = R(2, 7)
    O = s.Matrix([[R(3, 5), -R(4, 5), 0],
                  [R(4, 5), R(3, 5), 0], [0, 0, 1]])
    C = O*s.diag(3, 4, 0)*O.T
    H = 2*s.eye(3)+C
    M = H.inv()
    B = s.Matrix([[1, 2, -1], [3, -2, 1], [2, 1, 1]])
    P = s.Matrix([[1, 2, 0], [2, -3, 1],
                  [0, 1, 2-s.trace(B*B)]])
    zero(s.trace(P)+s.trace(B*B), 'pressure trace constraint retained')
    F = -B*B-P
    G = B*B.T
    require(C*G != G*C, 'inverse-memory test retains noncommuting tensors')
    H_j = [s.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]]),
           s.Matrix([[0, 2, 1], [2, 3, 0], [1, 0, -1]]),
           s.Matrix([[1, 0, 2], [0, -2, 1], [2, 1, 4]])]
    B_j = [s.Matrix([[2, 1, 3], [-1, 1, 2], [0, 3, -3]]),
           s.Matrix([[0, 2, 1], [1, -1, 3], [2, 0, 1]]),
           s.Matrix([[1, 3, 0], [2, 0, -1], [1, 2, -1]])]
    H_lap = s.Matrix([[1, 2, 3], [2, 4, 0], [3, 0, 1]])
    B_lap = s.Matrix([[0, 1, -1], [2, 1, 0], [3, 2, -1]])

    def observable(h, b):
        return s.trace(b.T*h.inv()*b)

    material = observable(H+t*(2*nu*G+nu*H_lap),
                          B+t*(F+nu*B_lap))
    actual = s.diff(material, t).subs(t, 0)
    diffusion = s.S.Zero
    for Hj, Bj in zip(H_j, B_j):
        # A third of the Laplacian in each coordinate; all cross terms stay.
        spatial = observable(H+t*Hj+t*t*H_lap/6,
                             B+t*Bj+t*t*B_lap/6)
        actual -= nu*s.diff(spatial, t, 2).subs(t, 0)
        residual = Bj-Hj*M*B
        diffusion += s.trace(residual.T*M*residual)
        linear = observable(H+t*Hj, B+t*Bj)
        zero(s.diff(linear, t, 2).subs(t, 0)
             -2*s.trace(residual.T*M*residual),
             'complete matrix-fractional Hessian square')
    Q0 = B.T*M*B
    predicted = 2*inner(M*B, F)-2*nu*s.trace(Q0*Q0)-2*nu*diffusion
    zero(actual-predicted, 'actual inverse-memory generator retains all spatial jets')
    q = s.symbols('q0:6', real=True)
    Q = s.Matrix([[q[0], q[3], q[4]],
                  [q[3], q[1], q[5]], [q[4], q[5], q[2]]])
    zero(s.trace(Q*Q)-s.trace(Q)**2/3
         -sum((q[i]-q[j])**2 for i, j in [(0, 1), (1, 2), (2, 0)])/3
         -2*sum(v*v for v in q[3:]), 'dimension-three quadratic damping')

    # An exact decaying shear: z=exp(-2nu*time), c=cos(y)^2.
    z, c = s.symbols('z c', real=True)
    amp, viscosity = s.symbols('amp viscosity', positive=True)
    memory = amp**2*(1-z)*(1+z*(2*c-1))/2
    floor = 1+amp**2/2+amp**2*z*z*(c-R(1, 2))
    lap_y = lambda v: 4*c*(1-c)*s.diff(v, c, 2)+(2-4*c)*s.diff(v, c)
    L = lambda v: -2*viscosity*z*s.diff(v, z)-viscosity*lap_y(v)
    zero(L(memory)-2*viscosity*amp**2*z*c, 'full shear memory source')
    zero(L(floor), 'the positive finite-mass floor is passively carried')
    zero(floor-(1+amp**2*(1-z*z)/2+amp**2*z*z*c),
         'positive floor on the entire shear history')
    zero(memory-amp**2*(1-z)*((1-z)+2*z*c)/2,
         'positive memory on the entire shear history')
    zero(memory.subs(c, R(1, 2))+amp**2*z/2-amp**2/2,
         'shear memory mass equals its actual energy loss')
    # Reuse the earlier actual datum; this is not another counterexample family.
    old_rate = (2*R(calibration['g0'])*amp
                -2*viscosity*(R(calibration['D0'])+R(calibration['integral_G_squared'])))
    zero(old_rate-(R(13, 30)*amp-R(3167, 150)*viscosity),
         'metric production uses the full previously checked NS Fourier coefficients')
    zero(old_rate.subs(amp, 50*viscosity)-R(83, 150)*viscosity,
         'the old increasing datum also prevents automatic metric contraction')
    return {'observable': 'x=tr(B^T H^-1 B); H=k*r*I+C; Lr=0; LC=2nu*BB^T',
            'generator': 'Lx=2<H^-1*B,-B^2-P>-2nu*tr((B^T H^-1 B)^2)-2nu*sum(relative_gradient_square)',
            'noncommuting_generator_value': str(predicted),
            'damping': '2nu*tr((B^T H^-1 B)^2)>=2nu*x^2/3',
            'initial_floor': 'r0=|grad u0|^2+phi; phi>0, smooth and integrable',
            'reconstruction': 'Z(t)<=(3*k*integral(r0)+E0)*sup_x x(t)',
            'shear_calibration': 'exact positive transported floor and actual decaying-shear memory',
            'old_actual_datum_metric_mass_rate_at_50nu': '83*nu/150 > 0, for constant r=1 and k=amp^2',
            'OPEN': 'original uniform bound for sup_x x, retaining signed nonlinear and pressure production',
            'scope': 'matrix jets check algebra; both-domain PDE reconstruction analytic; no paid cap or new regularity theorem'}


def quiet_core_pressure():
    """Check the actual pressure jet and inverse-metric startup model.

    Compact swirl realization and uniform NS/passive-memory remainders
    are analytic. The rational-in-time expression is the leading model,
    not a closed finite-dimensional NS evolution.
    """
    x, y, z = s.symbols('x y z', real=True)
    energy, distance, nu, kappa = s.symbols('energy distance nu kappa', positive=True)
    coords = (x, y, z)
    pressure = s.S.Zero
    for center in (distance, -distance):
        radius2 = x*x+y*y+(z-center)**2
        packet = -energy*(3*(z-center)**2-radius2)/(16*s.pi*radius2**R(5, 2))
        zero(s.factor(sum(s.diff(packet, a, 2) for a in coords)),
             'each actual remote packet pressure is harmonic outside its support')
        pressure += packet
    # Each packet has half the total energy. Their canonical pressures add.
    gradp = s.Matrix([s.diff(pressure, a) for a in coords])
    P = s.hessian(pressure, coords)
    origin = {x: 0, y: 0, z: 0}
    d = 3*energy/(2*s.pi*distance**5)
    for entry in gradp.subs(origin):
        zero(entry, 'the symmetric remote pair has no initial core acceleration')
    for entry in P.subs(origin)-d*s.diag(1, 1, -2):
        zero(entry, 'invertible trace-free pressure Hessian in the quiet core')
    tangent = -gradp  # u0 and every initial spatial jet vanish in the core.
    curl = s.Matrix([s.diff(tangent[2], y)-s.diff(tangent[1], z),
                     s.diff(tangent[0], z)-s.diff(tangent[2], x),
                     s.diff(tangent[1], x)-s.diff(tangent[0], y)])
    for entry in curl:
        zero(entry, 'pressure creates strain, not an initial curl source')
    for entry in tangent.jacobian(coords)+P:
        zero(entry, 'actual initial gradient rate is minus the canonical Hessian')
    radius, offset = s.symbols('radius offset', positive=True)
    axial = P.subs({x: 0, y: 0, z: radius})
    # Positive z beyond the two packet supports, so both axial distances are positive.
    axial = axial.subs(radius, distance+offset)
    d_axis = 3*energy*((offset)**(-5)+(offset+2*distance)**(-5))/(4*s.pi)
    for entry in axial-d_axis*s.diag(1, 1, -2):
        zero(s.factor(entry), 'exact exterior Hessian along the receding axis')
    zero(s.limit(d_axis*(offset+distance)**5, offset, s.oo)-3*energy/(2*s.pi),
         'the actual pressure Hessian has the stated nonzero tail')

    t, epsilon, sigma, scale = s.symbols('t epsilon sigma scale', positive=True)
    P0 = scale*s.diag(1, 1, -2)
    B1 = -P0
    G2 = 2*B1*B1.T
    C3 = 2*nu*G2
    for entry in C3-4*nu*P0*P0:
        zero(entry, 'first nonzero actual memory time jet is third order')
    B_model = -t*P0
    H_model = kappa*epsilon*s.eye(3)+C3*t**3/6
    q_model = s.factor(s.trace(B_model.T*H_model.inv()*B_model))
    a = 2*nu*scale**2/3
    expected = t*t*scale**2*(2/(kappa*epsilon+a*t**3)
                            +4/(kappa*epsilon+4*a*t**3))
    zero(q_model-expected, 'complete anisotropic leading startup profile')
    profile = sigma**2*scale**2*(2/(kappa+a*sigma**3)+4/(kappa+4*a*sigma**3))
    zero(epsilon**R(1, 3)*q_model.subs(t, sigma*epsilon**R(1, 3))-profile,
         'the startup peak has inverse-cube-root floor scaling')
    primitive = (s.log(1+a*t**3/(kappa*epsilon))/nu
                 +s.log(1+4*a*t**3/(kappa*epsilon))/(2*nu))
    zero(s.diff(primitive, t)-q_model, 'exact critical-time primitive of the startup profile')
    zero(s.limit(t*q_model, epsilon, 0)-9/(2*nu),
         'vanishing-floor leading critical rate')
    zero(s.limit(t*q_model, epsilon, 0).subs(nu, R(2, 7))-R(63, 4),
         'positive-viscosity critical coefficient')

    # The drifted-Gaussian estimate uses |a+b|^2 >= |a|^2/2-|b|^2.
    aa = s.Matrix(s.symbols('a0:3', real=True))
    bb = s.Matrix(s.symbols('b0:3', real=True))
    zero((aa+bb).dot(aa+bb)-aa.dot(aa)/2+bb.dot(bb)
         -(aa+2*bb).dot(aa+2*bb)/2, 'Gaussian drift comparison square')
    return {'actual_datum': 'two disjoint equal compact radial swirls at +/-distance*e3; one fixed smooth unforced R3 history',
            'core_Hessian': 'scale*diag(1,1,-2), scale=3*energy/(2*pi*distance^5)',
            'actual_startup_jets': 'B=-t*P0+O(t^2); C=(2nu/3)*t^3*P0^2+O(t^4)',
            'model_scope': 'leading Taylor model only; general PDE remainders analytic',
            'floor_family_peak': 'Theta(epsilon^(-1/3)) despite uniform original mass and x(0)<=1/kappa',
            'floor_family_point_cost': '(3/(2nu))*log(1/epsilon)+O(1)',
            'fixed_Gaussian_floor': 'r0=|B0|^2+exp(-|x|^2); along R(t)=distance+2+sqrt(20*log(1/t)), t*x(t,R(t)*e3)->9/(2nu)',
            'failed_target': 'both sup_(0<t<=delta,y) x and integral_0^delta sup_y x are infinite for that fixed floor',
            'physical_scope': 'the actual NS history is smooth and independent of the auxiliary floor; no singularity or renewed dangerous vorticity',
            'repair_scope': 'a polynomial floor removes this specific tail mechanism, not the unpaid arbitrary-history source'}


def radial_weight_tradeoff():
    """Test uniform source gain against joint diffusion on actual memory.

    The general reciprocal-concavity argument is analytic. The local
    diffusion defect below is reached on an exact unforced shear, with
    its actual zero-start memory and no pressure or closure assumption.
    """
    c, b, k, nu = s.symbols('c b k nu', positive=True)
    w = s.Function('w')(c)
    h = w*b*b
    determinant = s.hessian(h, (c, b)).det()
    zero(determinant-2*b*b*(w*s.diff(w, c, 2)-2*s.diff(w, c)**2),
         'joint convexity requires reciprocal concavity')
    reciprocal = 1/w
    zero(s.diff(reciprocal, c, 2)
         -(2*s.diff(w, c)**2-w*s.diff(w, c, 2))/w**3,
         'exact reciprocal second derivative')
    rho = -s.diff(w, c)/w
    zero(s.diff(rho, c)+rho*rho-w*s.diff(reciprocal, c, 2),
         'relative source gain obeys the Riccati comparison')
    sharp = 1/(1+c/k)
    zero(sharp*s.diff(sharp, c, 2)-2*s.diff(sharp, c)**2,
         'the reciprocal weight attains the joint-convexity boundary')
    zero(-s.diff(sharp, c)/sharp-1/(k+c),
         'its relative source gain necessarily decays with memory')
    f = s.tanh(c/k)
    zero((s.diff(f, c)-(1-f)/k-f*(1-f)/k).rewrite(s.exp),
         'log-cosh gives uniform rank-one source gain')

    # Exact unforced shear, with z=exp(-2nu*time), v=cos(y)^2.
    z, v, alpha = s.symbols('z v alpha', positive=True)
    memory = alpha*(1-z)**2/2+(1-z)*alpha*z*v
    b2 = alpha*z*v
    deficit = (1-s.tanh(memory/k))*b2
    lap_y = lambda q: 4*v*(1-v)*s.diff(q, v, 2)+(2-4*v)*s.diff(q, v)
    rate = lambda q: -2*nu*z*s.diff(q, z)
    zero(rate(memory)-nu*lap_y(memory)-2*nu*b2,
         'the actual shear memory retains its full internally generated source')
    zero(rate(b2)-nu*lap_y(b2)+2*nu*alpha*z*(1-v),
         'the actual gradient-square retains its full heat diffusion')
    zero(rate(memory)-2*nu*alpha*z*((1-v)*(1-z)+v*z),
         'the exact memory increases in time at each shear observation')
    wc = 1-s.tanh(c/k)
    zero(rate(deficit)+2*nu*deficit
         -s.diff(wc, c).subs(c, memory)*rate(memory)*b2,
         'the complete actual time history still depletes this deficit')
    ell = s.log(3)
    state = {z: R(3, 4), v: 1/(12*ell-6), alpha: k*(16*ell-8)}

    def evaluate(expr):
        return s.factor(s.simplify(s.simplify(expr.subs(state)).rewrite(s.exp)))

    zero(evaluate(memory)-k*ell/2, 'reached memory at the exact shear observation')
    zero(evaluate(b2)-k, 'reached gradient at that same observation')
    temporal = evaluate(rate(deficit))
    parabolic = evaluate(rate(deficit)-nu*lap_y(deficit))
    zero(temporal-k*nu*(1-9*ell)/2, 'actual temporal deficit derivative')
    zero(parabolic-k*nu*(60*ell-59)/16, 'strictly positive actual parabolic production')
    joint = (lap_y(deficit)-s.diff(wc, c).subs(c, memory)*b2*lap_y(memory)
             +2*(1-s.tanh(memory/k))*b2)
    curvature = evaluate(joint)
    zero(curvature-k*(35-60*ell)/16,
         'the unfavorable joint diffusion direction is physically reached')
    source = evaluate(-2*nu*s.diff(f, c).subs(c, memory)*b2*b2)
    zero(source+3*nu*k/2, 'the improved source-square remains favorable')
    zero(parabolic-source+nu*curvature, 'the complete signed generator includes both terms')
    q = s.symbols('q', real=True)
    zero(s.factor(1/q+1/(4-q)-1-(q-2)**2/(q*(4-q))),
         'integrating on 1<q<2 proves log(3)>1 without numerical rounding')
    return {'necessary_condition': 'h(c,b)=w(c)*b^2 jointly convex implies (1/w) second derivative <=0',
            'sharp_relative_gain': '-wprime(c)/w(c)<=rho0/(1+rho0*c), rho0=-wprime(0)/w(0)',
            'excluded_pair': 'joint convexity on the entire memory half-line AND a uniform positive relative source gain',
            'tested_primitive': 'Phi(C)=k*log(cosh(|C|/k)); rank-one source gain >=1/k',
            'actual_shear_amplitude_squared': str(k*(16*ell-8)),
            'observation': 'time=log(4/3)/(2nu); cos(y)^2=1/(12log(3)-6)',
            'actual_joint_curvature': str(curvature),
            'actual_parabolic_production': str(parabolic),
            'actual_temporal_derivative': str(temporal),
            'signed_history_calibration': 'the same exact shear has h_t<=-2nu*h for its entire history',
            'scope': 'positive parabolic production, not increasing time value, global integral or a refuted finite allowance; arbitrary-data signed payment OPEN'}


def input_memory_pressure():
    """Retain geometric control while removing the frozen pressure defect.

    General banks and actual input-memory reachability are analytic.
    The matrix jets below check algebra, not physical reachability.
    """
    t = s.symbols('t', real=True)
    nu, k = R(2, 7), s.Integer(12)
    O = s.Matrix([[R(3, 5), -R(4, 5), 0], [R(4, 5), R(3, 5), 0], [0, 0, 1]])
    D = O*s.diag(3, 4, 0)*O.T
    V = s.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]])
    Dxx = s.Matrix([[1, 2, 3], [2, 4, 0], [3, 0, 1]])
    B = s.Matrix([[1, 2, -1], [3, -2, 1], [2, 1, 1]])
    Bj = s.Matrix([[2, 1, 3], [-1, 1, 2], [0, 3, -3]])
    Bxx = s.Matrix([[0, 1, -1], [2, 1, 0], [3, 2, -1]])
    P = s.Matrix([[1, 2, 0], [2, -3, 1], [0, 1, 2-s.trace(B*B)]])
    F = -B*B-P
    K = B.T*B
    require(D*K != K*D, 'input-memory evolution retains noncommuting tensors')
    radius = s.sqrt(k*k+inner(D, D))
    A, Q0 = D/radius, s.eye(3)-D/radius
    dA = lambda W: W/radius-D*inner(D, W)/radius**3
    ddA = lambda W: (-2*W*inner(D, W)/radius**3-D*inner(W, W)/radius**3
                     +3*D*inner(D, W)**2/radius**5)
    deficit = lambda d, b: inner(s.eye(3)-d/s.sqrt(k*k+inner(d, d)), b.T*b)
    material = deficit(D+t*(2*nu*K+nu*Dxx), B+t*(F+nu*Bxx))
    spatial = deficit(D+t*V+t*t*Dxx/2, B+t*Bj+t*t*Bxx/2)
    actual = s.diff(material, t).subs(t, 0)-nu*s.diff(spatial, t, 2).subs(t, 0)
    Krate = F.T*B+B.T*F-2*nu*Bj.T*Bj
    predicted = (inner(Q0, Krate)-2*nu*inner(dA(K), K)
                 +nu*inner(ddA(V), K)+2*nu*inner(dA(V), Bj.T*B+B.T*Bj))
    zero(actual-predicted, 'the complete RIGHT balance keeps pressure and both mixed derivatives')
    zero(inner(B*Q0, F)-inner(Q0, (F.T*B+B.T*F)/2),
         'the source uses right multiplication, not a transposed physical equation')
    zero(curl_matrix(B.T).dot(B.T*curl_matrix(B.T))
         -curl_matrix(B).dot(B*curl_matrix(B)),
         'pointwise cubic geometry survives matrix transposition')
    r, ks = s.symbols('r ks', positive=True)
    normV2, dotDV = s.symbols('normV2 dotDV', real=True)
    hessian = normV2/r-dotDV**2/r**3
    derivative_norm = normV2/r**2-2*dotDV**2/r**4+(r*r-ks*ks)*dotDV**2/r**6
    zero(hessian/r-derivative_norm-ks*ks*dotDV**2/r**6,
         'the radial square certificate pays the input metric gradient')

    import piola_pressure_receiver as pr
    pf = pr.f
    v = pf.vadd(pf.harmonic((1, 0, 0), (0, 1, 1), True),
                pf.harmonic((0, 1, 0), (1, 0, 2), True),
                pf.harmonic((-1, -1, 0), (1, -1, 1), True),
                pf.harmonic((0, 0, 1), (1, 1, 0), True))
    pf.physical(v)
    grad = [[pf.dx(v[i], j) for j in range(3)] for i in range(3)]
    _, p = pf.source(v)
    pressure = [[pf.dx(pf.dx(p, i), j) for j in range(3)] for i in range(3)]
    square = pr.mm(grad, grad)
    covariance = pr.mm([[grad[j][i] for j in range(3)] for i in range(3)], grad)
    metric = [[{(0, 0, 0): R(1, 2) if i == 2 else s.Integer(1)}
               if i == j else {} for j in range(3)] for i in range(3)]
    observed = pr.mm(grad, metric)
    work = pr.mean_pair(observed, pressure)
    zero(work, 'the anisotropic constant INPUT pressure work cancels exactly')
    cubic = pr.mean_pair(observed, square)
    diffusion = s.S.Zero
    for ell in range(3):
        derivative = [[pf.dx(grad[i][j], ell) for j in range(3)] for i in range(3)]
        diffusion += pr.mean_pair(pr.mm(derivative, metric), derivative)
    require((cubic, diffusion, pr.mean_pair(covariance, covariance),
             pr.meanprod(covariance[2][2], covariance[2][2]))
            == (-R(3, 4), s.Integer(10), R(423, 8), R(3, 2)),
            'every full prepared-input deformation and diffusion coefficient')

    tau, viscosity, a, eps = s.symbols('tau viscosity a eps', positive=True)
    theta = s.symbols('theta', real=True)
    v3 = s.symbols('V3', real=True)
    q = s.exp(-viscosity*tau)
    e1, e3 = s.Matrix([1, 0, 0]), s.Matrix([0, 0, 1])
    gradient = s.Matrix(3, 3, s.symbols('v0:9', real=True))
    A0 = a*q*s.cos(theta)*e1*e3.T
    A1 = gradient+a*tau*q*v3*s.sin(theta)*e1*e3.T
    D0 = a*a*(1-q*q)*(1+q*q*s.cos(2*theta))*e3*e3.T/2
    D1 = (2*viscosity*a*tau*q*s.cos(theta)
          *(e3*gradient[0, :]+gradient[0, :].T*e3.T)
          +a*a*tau*(q*q-q**4)*v3*s.sin(2*theta)*e3*e3.T)
    heat = lambda expression: expression.diff(tau)-viscosity*expression.diff(theta, 2)
    for value in heat(D0)-2*viscosity*A0.T*A0:
        zero(s.trigsimp(s.expand(value)), 'the actual INPUT memory has its full leading source')
    for value in heat(D1)-2*viscosity*(A0.T*A1+A1.T*A0)+v3*D0.diff(theta):
        zero(s.trigsimp(s.expand(value)), 'the input correction retains transport and both source legs')
    require(D0.subs(tau, 0) == s.zeros(3) and D1.subs(tau, 0) == s.zeros(3),
            'the actual input-memory construction has zero initial memory')
    source_square = eps**4*(pr.mean_pair(covariance, covariance)
                           -pr.meanprod(covariance[2][2], covariance[2][2])/4)/a**2
    zero(source_square-R(105, 2)*eps**4/a**2, 'the prepared input source-square coefficient')
    rate = -2*eps**3*cubic-2*viscosity*eps**2*diffusion-2*viscosity*source_square
    rate = s.factor(rate.subs(a, eps))
    zero(rate-eps**2*(3*eps/2-125*viscosity),
         'the complete pressure-free prepared rate retains both diffusion costs')
    zero(rate.subs(eps, 100*viscosity)-250000*viscosity**3,
         'strict positive rate persists despite removal of frozen pressure')
    return {'memory': 'LD=2nu B^T B,D0=0; Q=Id-D/sqrt(k^2+|D|F^2); h=Q:B^TB',
            'original_bank': 'E+integral Phi; 2nu integral H + nu integral HessPhi[gradD,gradD] <= E0',
            'original_pressure_clock': 'integral ||gradQ||2 sqrt(Z) <= E0/(sqrt(2)nu sqrt(k))',
            'retained_geometry': 'the same pointwise 75 stretching and 48 complete-source bounds; no physical NS equation is transposed',
            'prepared_input_pressure_work': str(work),
            'complete_prepared_rate': str(rate),
            'unpaid': 'pressure clock times D2, intrinsic deformation and complete signed joint diffusion; original integral H^2 remains OPEN',
            'scope': 'exact algebra; both-domain bank, geometric transfer, actual memory layer and ordered positive-rate realization analytic self-review, not Lean or independent review'}


if __name__ == '__main__':
    actual_datum = periodic_datum()
    result = {'shear_split': shear_split(), 'smooth_norm': smooth_norm(),
              'chain_rule': chain_rule(), 'actual_periodic_datum': actual_datum,
              'continuation': continuation(),
              'inverse_memory_gradient': inverse_memory_gradient(actual_datum),
              'quiet_core_pressure': quiet_core_pressure(),
              'radial_weight_tradeoff': radial_weight_tradeoff(),
              'input_memory_pressure': input_memory_pressure(),
              'certification': 'exact algebra; continuum claims analytic, not Lean-certified',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    print(json.dumps(result, indent=2, sort_keys=True))
