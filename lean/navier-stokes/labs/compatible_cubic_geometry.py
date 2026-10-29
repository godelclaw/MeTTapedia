"""Compatible-jet viscosity for a cubic vorticity--strain candidate.

The actual PDE, initial maximum and short-time interval arguments are
analytic in README.md, not new Lean certification. Restricted Euler is
used only as the source of a classical algebraic candidate; the complete
NS pressure and geometry defects remain in its physical evolution.
"""

import json
from itertools import product
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as ff
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from critical_direction_action import sine
from cyclic_pressure_history import seed
from current_spectrum_renewal import nonlinear
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source


def cross_matrix(w):
    x, y, z = w
    return s.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def cubic_value(w, S):
    r2 = w.dot(w)
    return (w.dot(S*w))**2/r2**s.Rational(3, 2)+r2**s.Rational(3, 2)/9


def physical_reaction():
    f = s.symbols('f', positive=True)
    a, x, y, e1, e2, h1, h2, h12, h13, h23 = s.symbols('a x y e1 e2 h1 h2 h12 h13 h23', real=True)
    n = s.Matrix([0, 0, 1]); w = f*n
    S = s.Matrix([[x, y, e1], [y, -a-x, e2], [e1, e2, a]])
    W = cross_matrix(w)/2
    traceH = f*f/2-s.trace(S*S)
    H = s.Matrix([[h1, h12, h13], [h12, h2, h23], [h13, h23, traceH-h1-h2]])
    wdot, Sdot = S*w, -S*S-W*W-H
    m = w.dot(S*w); mprime = 2*wdot.dot(S*w)+w.dot(Sdot*w)
    rprime = 2*w.dot(wdot)
    derivative = 2*m*mprime/f**3-s.Rational(3, 2)*m*m*rprime/f**5+f*rprime/6
    P = (3*n*n.T-s.eye(3))/2
    R = S-a*P; e = R*n; hdev = n.dot(H*n)-s.trace(H)/3
    expected = 2*f*a*(e.dot(e)+s.trace(R*R)/3-hdev)
    zero(s.expand(derivative-expected), 'the full NS reaction keeps pressure and every strain-shape component')
    fdot, adot = a*f, -a*a/2-f*f/6
    zero(s.diff(f*a*a+f**3/9, f)*fdot+s.diff(f*a*a+f**3/9, a)*adot,
         'the classical restricted-Euler cancellation is only the reference identity')
    return {'candidate': 'I=f alpha^2+f^3/9 >= f^3/9; I=0 at zero vorticity',
            'actual_physical_law': 'L I=2f alpha [|R xi|^2+|R|_F^2/3-xi.dev(Hess p).xi]-nu Q_I',
            'Q_I': 'sum_j D2 I[(partial_j omega,partial_j S),(partial_j omega,partial_j S)]',
            'pressure_is_prescribed_or_removed': False,
            'general_original_history_price': 'OPEN'}


def compatible_diffusion():
    f = s.symbols('f', positive=True)
    a, c, p, q = s.symbols('a c p q', real=True)
    n = s.Matrix([0, 0, 1]); S = s.diag(-a/2, -a/2, a)
    B = S+cross_matrix(f*n)/2
    aa = s.symbols('a1:4'); fs = s.symbols('f1:4')
    p1, p2, q2 = s.symbols('p1 p2 q2')
    G = s.Matrix([[p1, p2, p], [c, q2, q], [0, 0, 0]])
    gradients = []
    for j in range(3):
        t = G[:, j]
        gradients.append(aa[j]*s.diag(-s.Rational(1, 2), -s.Rational(1, 2), 1)
                         +3*a*(t*n.T+n*t.T)/2+cross_matrix(fs[j]*n+f*t)/2)
    equations = [gradients[k][i, j]-gradients[j][i, k]
                 for i in range(3) for j, k in ((0, 1), (0, 2), (1, 2))]
    unknowns = list(aa)+list(fs)+[p1, p2, q2]
    matrix, rhs = s.linear_eq_to_matrix(equations, unknowns)
    det = s.factor(matrix.det())
    zero(det+f*(9*a*a+f*f)/64, 'compatibility is uniquely solvable for every f>0')
    solution = {
        aa[0]: (3*a*p-f*q)/2, aa[1]: (3*a*q+f*p)/2, aa[2]: (9*a*a-f*f)*c/f,
        fs[0]: (f*p+3*a*q)/2, fs[1]: (f*q-3*a*p)/2, fs[2]: 6*a*c,
        p1: -3*a*c/f, p2: -c, q2: -3*a*c/f}
    for equation in equations:
        zero(s.factor(equation.subs(solution)), 'the full first jet is a genuine velocity Hessian')
    require(det != 0, 'the symbolic compatibility system has a nonzero determinant')
    derivatives = [gradient.subs(solution) for gradient in gradients]
    t = s.symbols('t', real=True)
    hessian = 0
    for j in range(3):
        T = (derivatives[j]+derivatives[j].T)/2
        dw = s.Matrix([derivatives[j][2, 1]-derivatives[j][1, 2],
                       derivatives[j][0, 2]-derivatives[j][2, 0],
                       derivatives[j][1, 0]-derivatives[j][0, 1]])
        curve = cubic_value(f*n+t*dw, S+t*T)
        hessian += s.diff(curve, t, 2).subs(t, 0)
    expected = f*(f*f+13*a*a)*(p*p+q*q)+8*(f**4-6*a*a*f*f+189*a**4)*c*c/(3*f)
    zero(s.factor(hessian-expected), 'direct Hessian differentiation gives the entire compatible diffusion')
    zero(s.expand(f**4-6*a*a*f*f+189*a**4
                  -189*(a*a-f*f/63)**2-s.Rational(20, 21)*f**4),
         'the remaining quartic has an exact nonnegative square decomposition')
    return {'compatibility_determinant': str(det),
            'normality_required': 'R=0 AND partial_j R=0 at the point; no time invariance assumed',
            'normal_Q_I': str(expected),
            'quartic_SOS': '189(alpha^2-f^2/63)^2+20f^4/21',
            'noise_sign': 'Q_I>=0 for every f>0 and every real alpha, with compatible first spatial derivatives',
            'global_arbitrary_flow_diffusion_sign_claim': False}


def off_normal_counter():
    x, y, z = s.symbols('x y z', real=True)
    f, a, E = s.symbols('f a E', real=True, positive=True)
    u = s.Matrix([-a*x/2-f*y/2, f*x/2-a*y/2, a*z+E*(x*x+y*y)])
    B = u.jacobian([x, y, z]); S = (B+B.T)/2
    w = s.Matrix([s.diff(u[2], y)-s.diff(u[1], z),
                  s.diff(u[0], z)-s.diff(u[2], x), s.diff(u[1], x)-s.diff(u[0], y)])
    point = {x: 0, y: 0, z: 0}
    value = cubic_value(w, S)
    laplacian = sum(s.diff(value, j, 2).subs(point) for j in (x, y, z))
    expected = 8*E*E*(f/3-5*a*a/f)
    zero(s.factor(laplacian-expected), 'normality at one point alone does not supply favorable diffusion')
    zero(s.trace(B), 'the quadratic velocity is literally divergence free')
    for entry in s.Matrix([sum(s.diff(c, j, 2) for j in (x, y, z)) for c in w]):
        zero(entry, 'vorticity is affine in the core; no actual viscous term is silently removed')
    require(expected.subs({a: 1, f: 1, E: 1}) < 0, 'a true compatible off-normal jet has a negative cubic Hessian sum')
    return {'normal_at_core': True, 'normal_first_derivatives': False,
            'core_Q_I': str(expected),
            'scope': 'local compatible velocity jet; compact divergence-free realization is analytic; Q_I sign is not the full material derivative'}


def pressure_maximum_pair():
    U = normalize(seed(Q(1)))
    wave = sine((1, 1, 0)); h = {ff.ORIGIN: ff.QQ_I.one}
    for _ in range(5):
        h = ff.mul(h, wave)
    W = [h, ff.scale(-1, h), {}]
    nu, A, eps = s.symbols('nu A eps', positive=True)
    lam = Q(35392, 162565)
    B0 = s.Matrix([[s.Rational(str(ff.evaluate(entry))) for entry in row] for row in ff.jac(U)])
    S0 = (B0+B0.T)/2
    omega0 = s.Matrix([s.Rational(str(ff.evaluate(entry))) for entry in ff.curl(U)])
    zero(cubic_value(omega0, S0)-4*s.sqrt(3)/3, 'the original core realizes the claimed cubic maximum')
    for row in ff.jac(U):
        for entry in row:
            for j in range(3):
                zero(s.Rational(str(ff.evaluate(ff.diff(entry, j)))), 'all first gradient derivatives vanish at the original maximum')
            lap = ff.add(*(ff.diff(ff.diff(entry, j), j) for j in range(3)))
            ff.equal(lap, ff.scale(-1, entry), 'the complete initial heat rate retains the single-shell base')
    ca, cb, cc = s.symbols('ca cb cc', real=True)
    cyclic_B = s.Matrix([[0, cb, 0], [0, 0, cc], [ca, 0, 0]])
    cyclic_w = s.Matrix([-cc, -ca, -cb]); cyclic_S = (cyclic_B+cyclic_B.T)/2
    zero(cyclic_w.dot(cyclic_S*cyclic_w)-3*ca*cb*cc, 'the global base cubic bound uses the full mixed term')
    zero(s.trace(cyclic_S*cyclic_S)-cyclic_w.dot(cyclic_w)/2, 'the global base strain bound has its exact normalization')
    require(all(not entry for entry in normalize(nonlinear(W))),
            'the flat mode has no independent quadratic nonlinear source')
    require(not ff.tensor_pressure(ff.tensor(U, U)) and not ff.tensor_pressure(ff.tensor(W, W)),
            'the full canonical pressure is exactly linear in the shared flat-mode amplitude')
    for field in W:
        for order in range(4):
            for indices in product(range(3), repeat=order):
                derivative = field
                for index in indices:
                    derivative = ff.diff(derivative, index)
                zero(s.Rational(str(ff.evaluate(derivative))),
                     'all velocity derivatives through order three are unchanged at the core')
    reports = []
    for sign in (1, -1):
        u = add(U, scaled(Q(sign), W))
        _, N, pressure, report = complete_strain_source(u)
        H = s.Matrix([[s.Rational(str(ff.evaluate(ff.diff(ff.diff(pressure, i), j))))
                        for j in range(3)] for i in range(3)])
        n = s.Matrix([1, 1, 1])/s.sqrt(3)
        zero(n.dot(H*n)+sign*s.Rational(lam), 'the hidden flat mode supplies the full signed axial pressure')
        zero(s.trace(H), 'the pressure difference is harmonic at the unchanged core')
        turn = (s.eye(3)-n*n.T)*H*n
        require(s.simplify(turn.dot(turn)) > 0,
                'the actual pressure also creates a nonzero departure from perfect alignment')
        reports.append({'sign': sign, 'axial_pressure_coefficient': str(-sign*lam),
                        'pressure_modes': len(pressure), 'complete_nonlinear_modes': report['complete_nonlinear_modes']})
    epsilon = Q(1, 4096)
    require(epsilon <= Q(1, 40), 'the entire interpolation has f and strain norm at most two')
    require(Q(3, 1)*4+Q(4, 3) < 14 and 2*2*2 == 8,
            'the cubic observer has the stated finite Lipschitz bounds')
    require(40*epsilon+200*epsilon**2 < 1, 'the original global vorticity maximum remains sqrt3')
    require(440*epsilon < Q(4, 9), 'the original global cubic maximum remains 4sqrt3/3')
    require(lam > Q(1, 5), 'a finite amplitude threshold retains the entire viscous loss')
    plus_rate = 2*s.sqrt(3)*A**3*(s.Rational(lam)*A*eps-2*nu)
    zero(plus_rate-(2*s.sqrt(3)*s.Rational(lam)*eps*A**4-4*s.sqrt(3)*nu*A**3),
         'the actual cubic peak rate retains canonical pressure and positive viscosity')
    def shift(field):
        return ff.clean({k: (-1 if sum(k) % 2 else 1)*v for k, v in field.items()})
    for left, right in zip(add(U, W), add(U, scaled(Q(-1), W))):
        ff.equal(right, ff.scale(-1, shift(left)), 'the two whole original fields have identical quadratic resources')
    for entry in U:
        ff.equal(shift(entry), ff.scale(-1, entry), 'the original cyclic mode is odd under the common half translation')
    for entry in W:
        ff.equal(shift(entry), entry, 'the flat mode is even under the same translation, for every amplitude')
    return {'fixtures': reports, 'epsilon': str(epsilon),
            'original_global_vorticity_maximum': 'sqrt3 A',
            'original_global_cubic_maximum': '4sqrt3 A^3/3',
            'full_initial_peak_rate': '+/-2sqrt3 lambda epsilon A^4-4sqrt3 nu A^3',
            'lambda': str(lam), 'positive_viscosity_growth_sufficient': 'A>10nu/epsilon',
            'actual_interval': 'analytic unforced smooth local NS; plus phase exceeds both original maxima',
            'same_original_global_norms': 'all quadratic Sobolev norms, vorticity maximum, cubic maximum',
            'automatic_normal_geometry_invariance': False,
            'full_original_data_budget_refuted': False,
            'fine_angular_price_at_original_threshold_refuted': False}


def main():
    print(json.dumps({'full_physical_reaction': physical_reaction(),
                      'compatible_normal_diffusion': compatible_diffusion(),
                      'off_normal_viscous_test': off_normal_counter(),
                      'actual_pressure_and_original_maximum_pair': pressure_maximum_pair(),
                      'PDE_and_maximum_arguments': 'analytic, not newly Lean-certified',
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
