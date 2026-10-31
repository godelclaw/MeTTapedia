"""Exact viscous loop fixture and a common-noise calibration.

The compactification, actual NS local solution, flux obstruction and
stochastic Kelvin identification are analytic. The finite checks below
certify their polynomial core, first jets, pressure parity and heat slope.
No arbitrary-data history payment or new Lean theorem is asserted.
"""
import json

import sympy as s

x, y, z, a = s.symbols('x y z a', real=True)
xyz = [x, y, z]
X = s.Matrix(xyz)
R = x*x+y*y
T = s.Matrix([-y, x, 0])


def zero(value, label):
    if s.simplify(value) != 0:
        raise ArithmeticError(label)


def equal(v, w, label):
    for value in v-w:
        zero(value, label)


def curl(v):
    return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     s.diff(v[0], z)-s.diff(v[2], x),
                     s.diff(v[1], x)-s.diff(v[0], y)])


def lap(v):
    return s.Matrix([sum(s.diff(f, q, 2) for q in xyz) for f in v])


def div(v):
    return sum(s.diff(v[j], xyz[j]) for j in range(3))


def on_circle(value):
    return s.rem(s.expand(value.subs(z, 0)), y*y+x*x-1, y)


def circle_equal(v, w, label):
    for value in v-w:
        zero(on_circle(value), label)


def core_and_compactification():
    pieces = [(0, s.Matrix([0, 0, -1])),
              (2, s.Matrix([-x*z, -y*z, R+z*z]))]
    swirl_pieces = [(1, -T/2), (3, R*T), (5, -R*R*T/2)]
    M = sum((v for _, v in pieces), s.zeros(3, 1))
    S = sum((v for _, v in swirl_pieces), s.zeros(3, 1))
    Am = sum((v.cross(X)/(degree+2) for degree, v in pieces), s.zeros(3, 1))
    As = sum((v.cross(X)/(degree+2) for degree, v in swirl_pieces), s.zeros(3, 1))
    for degree, v in pieces+swirl_pieces:
        zero(div(v), 'each homogeneous core piece is incompressible')
        equal(curl(v.cross(X)/(degree+2)), v, 'homogeneous vector potential reconstructs the field')
    equal(S, -T*(R-1)**2/2, 'the swirl vanishes to first order on the observed loop')
    equal(curl(Am), M, 'complete meridional vector potential')
    equal(curl(As), S, 'complete swirl vector potential')
    zero(Am[2], 'meridional potential is azimuthal')
    zero(x*Am[0]+y*Am[1], 'meridional potential has no radial component')
    zero(x*As[1]-y*As[0], 'swirl potential is meridional')
    u = M+a*S
    w = curl(u)
    circle_equal(u, s.zeros(3, 1), 'both physical velocities vanish on C')
    circle_equal(w, -3*T, 'the same nonzero vorticity makes C a closed vortex line')
    for value in S.jacobian(xyz):
        zero(on_circle(value), 'all first velocity jets of the two signs agree on C')
    circle_equal(curl(w), 4*a*T+s.Matrix([0, 0, -6]), 'the omitted next derivative carries the viscous period')
    zero(on_circle(curl(w).dot(T))-4*a, 'positive-oriented loop voltage density')
    circle_equal(lap(u), -4*a*T+s.Matrix([0, 0, 6]), 'the NS viscous Kelvin slope has the correct sign')
    return M, S, {'core':'M=(-xz,-yz,r^2+z^2-1), S=(-y,x,0)[-(r^2-1)^2/2]',
                  'compact_velocity':'curl[chi(|x|^2)(Am+a As)], chi=1 on B2, 0 outside B3',
                  'loop_velocity':0, 'loop_vorticity':'-3(-sin(theta),cos(theta),0)',
                  'common_first_velocity_jet':True,
                  'curl_vorticity_period':'8pi a',
                  'actual_material_circulation_slope':'-8pi nu a',
                  'obstruction_scope':'no smooth flux-transport V on a neighborhood of the spanning disk; mere direction transport not excluded'}


def pressure_and_energy_parity(M, S):
    zero((M+a*S).dot(M+a*S)-(M-a*S).dot(M-a*S), 'pointwise kinetic energy is identical')
    F, G, H = s.symbols('F G H', real=True)
    Fr, Fz, Gr, Gz, Hr, Hz, radius = s.symbols('Fr Fz Gr Gz Hr Hz radius', real=True)
    BM = s.Matrix([[Fr, 0, Fz], [0, F/radius, 0], [Gr, 0, Gz]])
    BS = s.Matrix([[0, -H/radius, 0], [Hr, 0, Hz], [0, 0, 0]])
    zero(s.trace(BM*BS), 'the mixed pressure Poisson source vanishes for arbitrary axisymmetric profiles')
    zero(s.trace((BM+a*BS)**2)-s.trace((BM-a*BS)**2), 'global canonical pressure source is even in swirl')
    reflection = s.diag(1, -1, 1)
    equal(reflection*M.subs(y, -y), M, 'meridional velocity respects the physical reflection')
    equal(reflection*S.subs(y, -y), -S, 'the reflection reverses swirl and oriented circulation')
    return {'cutoff_preservation':'axisymmetric scalar cutoff preserves meridional/azimuthal sectors',
            'same_initial_observations':['u and grad u on C','vorticity on C','pointwise energy density','canonical pressure'],
            'opposite_observation':'initial viscous circulation rate',
            'actual_history_symmetry':'reflection and uniqueness preserve equal energies and pressure, with opposite circulations'}


def flat_swirl_and_lift():
    r = s.symbols('r', positive=True)
    h = s.Function('h')(r, z)
    Gamma = r*r*h
    operator = s.diff(Gamma, r, 2)-s.diff(Gamma, r)/r+s.diff(Gamma, z, 2)
    L5 = s.diff(h, r, 2)+3*s.diff(h, r)/r+s.diff(h, z, 2)
    zero(operator-r*r*L5, 'the actual swirl circulation is the five-dimensional density quotient')
    ur, urr = s.symbols('ur urr', real=True)
    div3 = s.symbols('div3', real=True)
    div5 = urr+3*ur/r+(div3-urr-ur/r)
    zero(div5-div3-2*ur/r, 'the lifted compressibility is retained in the conservative density equation')
    profile = s.Function('H')(R, z)
    flat_swirl = T*profile
    zero(div(flat_swirl), 'every smooth compact flat swirl profile is an incompressible physical velocity')
    return {'flat_profile':'H>=0 smooth nonzero, supported where 4<r^2<5 and |z|<1',
            'pair':'curl(chi Am) +/- a(-y,x,0)H, a>0',
            'same_local_state':'entire initial velocity neighborhood of C, hence every spatial jet; same canonical pressure globally',
            'actual_scalar_equation':'D_t Gamma=nu(Gamma_rr-Gamma_r/r+Gamma_zz)',
            'positive_viscosity':'strong parabolic positivity gives opposite nonzero material-loop circulations for every t>0 in the actual smooth prefix',
            'zero_viscosity':'the initially zero material circulation remains zero',
            'time_jets':'all initial finite circulation time derivatives vanish; later positivity is a PDE assertion, not a Taylor-series deduction',
            'not_inferred':'a circulation toll, unbounded angular renewal or a singularity'}


def common_noise_heat_calibration(M, S):
    t, nu = s.symbols('t nu', positive=True)
    equal(lap(lap(lap(S))), s.zeros(3, 1), 'the polynomial heat expansion terminates')
    heat = M+a*S+nu*t*lap(M+a*S)+(nu*t)**2*lap(lap(M+a*S))/2
    density = on_circle(heat.dot(T))
    zero(density+4*a*nu*t+48*a*nu**2*t*t, 'one common Brownian translation recovers the complete polynomial circulation')
    rate = s.diff(2*s.pi*density, t).subs(t, 0)
    zero(rate+8*s.pi*a*nu, 'the common-noise first-order loop payoff matches actual NS')
    return {'sampling':'E circulation of u0 around C+sqrt(2nu t)Z, one common Z for the whole loop',
            'polynomial_heat_circulation':'-8pi a nu t-96pi a nu^2 t^2',
            'compact_data':'the same finite Taylor coefficients, since the cutoff is1 near C',
            'scope':'first-order NS calibration only; finite-time heat flow is not identified with nonlinear NS',
            'full_repair':'Constantin-Iyer stochastic Kelvin uses the actual jointly deformed backward loop and inherited covector'}


def kinetic_action_gap():
    lam, E, T = s.symbols('lam E T', positive=True)
    physical_time = s.sqrt(E)*T/lam**s.Rational(5, 2)
    action_upper = physical_time/2
    angular_factor = lam**s.Rational(1, 6)/E**s.Rational(1, 6)
    zero(angular_factor/action_upper-2*lam**s.Rational(8, 3)/(E**s.Rational(2, 3)*T),
         'the previous actual record family separates critical cost from paid kinetic action')
    zero(s.limit(action_upper, lam, s.oo), 'the kinetic action upper bound tends to zero')
    root = s.symbols('root', positive=True)
    coefficient = E**(-s.Rational(1, 6))
    growth = s.powsimp(angular_factor.subs(lam, root**6), force=True)
    zero(growth-root*coefficient, 'the positive sixth-root coordinate makes the growth linear')
    if coefficient.is_positive is not True or s.limit(root, root, s.oo) != s.oo:
        raise ArithmeticError('the large-record angular factor grows without bound')
    return {'input':'the analytic actual-history construction in curved_record_history.py and README.md',
            'kinetic_action':'(1/2)integral ||u||_2^2 dt <= t_lambda/2 ->0',
            'large_record_angular_action':'at least c lambda^(1/6) ->infinity',
            'meaning':'bounded kinetic action and its symmetry do not provide a uniform energy-only critical-cost allowance',
            'not_refuted':'a Bellman bound using the full initial geometry and a verified physical defect inequality'}


def main():
    M, S, core = core_and_compactification()
    print(json.dumps({'compact_core':core,
                      'joint_observations':pressure_and_energy_parity(M, S),
                      'flat_loop_history':flat_swirl_and_lift(),
                      'common_noise_calibration':common_noise_heat_calibration(M, S),
                      'kinetic_action_gap':kinetic_action_gap(),
                      'new_Lean_certificate':False,
                      'general_signed_history_payment':'OPEN'}, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
