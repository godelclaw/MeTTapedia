#!/usr/bin/env python3
"""Joint pressure-direction coercivity and a local diffusion-only toll test.

General harmonic estimates, actual NS/stochastic identification and
positive-time transfer remain analytic. The finite checks retain a joint
pressure Hessian; no arbitrary pressure is asserted to be a fluid.
"""
import hashlib
import json
from pathlib import Path

import sympy as s
import harmonic_strain_filter as hf

x, R = hf.x, hf.R
origin = hf.origin


def zero(value, label):
    entries = list(value) if isinstance(value, s.MatrixBase) else [value]
    if any(s.simplify(v) != 0 for v in entries):
        raise ArithmeticError(label)


def dot(A, B):
    return sum(a*b for a, b in zip(A, B))


def quartic_harmonics():
    powers = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
    monomials = [s.prod(z**n for z, n in zip(x, p)) for p in powers]
    lower = [(i, j, 2-i-j) for i in range(3) for j in range(3-i)]
    columns = [s.Poly(hf.lap(f), *x) for f in monomials]
    matrix = s.Matrix([[p.coeff_monomial(s.prod(z**n for z, n in zip(x, power)))
                        for p in columns] for power in lower])
    basis = [s.expand(sum(v[i]*monomials[i] for i in range(len(v)))) for v in matrix.nullspace()]
    if len(basis) != 9:
        raise ArithmeticError('harmonic quartic dimension')
    return basis


def joint_kernel():
    X, Y, Z = x
    kernel = -15*s.Matrix([[Z, 0, X], [0, Z, Y]])/(8*s.pi*R**5)
    norm = hf.ball(dot(kernel, kernel))
    zero(norm-15/(4*s.pi*R**5), 'joint Riesz kernel has the exact squared norm')
    r2 = x.dot(x)
    H4 = Z**4-3*Z*Z*(X*X+Y*Y)+s.Rational(3, 8)*(X*X+Y*Y)**2
    H3 = Z**3-s.Rational(3, 2)*Z*(X*X+Y*Y)
    H6 = Z**6-s.Rational(15, 2)*Z**4*(X*X+Y*Y)+s.Rational(45, 8)*Z*Z*(X*X+Y*Y)**2-s.Rational(5, 16)*(X*X+Y*Y)**3
    for p in quartic_harmonics()+[H3, H6, r2]:
        zero(hf.lap(p) if p != r2 else hf.lap(p)-6, 'actual pressure class has constant Laplacian')
        tilt = s.Matrix([s.diff(p, X, Z), s.diff(p, Y, Z)])
        J = tilt.jacobian(x)
        observation = s.diff(p, Z, 4).subs(origin)
        zero(hf.ball(dot(kernel, J))-observation,
             'the shared-pressure Riesz identity retains every cross term')
    J = s.Matrix([s.diff(H4, X, Z), s.diff(H4, Y, Z)]).jacobian(x)
    Q = hf.ball(dot(J, J))
    zero(Q-768*s.pi*R**5/5, 'harmonic quartic attains the exact directional energy')
    zero(norm*Q-24**2, 'the geometric inequality is sharp in its harmonic-pressure class')
    return {'identity': 'p_zzzz(0)=int_B_R K:grad(p_xz,p_yz), K=-15[[z,0,x],[0,z,y]]/(8piR^5)',
            'bound': '|p_zzzz(0)|^2<=15/(4piR^5)*Q, Q=int_B_R |grad Pi_perp Hess(p)e_z|^2, Delta p constant',
            'sharpness': 'p=H4 attains equality; the separate disjoint-annulus construction realizes the negative quartic with actual compact data',
            'finite_scope': 'all nine harmonic quartic basis elements, cubic and sixth harmonic, and constant-Laplacian pressure'}


def direction_and_price():
    b, a, d, t = s.symbols('b a d t', positive=True)
    X, Y, Z = x
    H4 = Z**4-3*Z*Z*(X*X+Y*Y)+s.Rational(3, 8)*(X*X+Y*Y)**2
    B0 = s.Matrix([[-a/2, -b, 0], [b, -a/2, 0], [0, 0, a]])
    p = -s.trace(B0*B0)*x.dot(x)/6-d*H4
    zero(hf.lap(p)+s.trace(B0*B0), 'the finite pressure fixture has the actual local NS trace')
    P = s.hessian(p, x)
    e = s.Matrix([0, 0, 1])
    w0 = 2*b*e
    w = w0+t*a*w0-t*t*P*w0/2
    xi = w/s.sqrt(w.dot(w))
    zero(xi.diff(t).subs(t, 0), 'the actual affine-core direction initially has zero rate')
    xi2 = xi.diff(t, 2).subs(t, 0)
    zero(xi2+(s.eye(3)-e*e.T)*P*e, 'actual vorticity jets identify the second direction derivative')
    Q = s.simplify(hf.ball(dot(xi2.jacobian(x), xi2.jacobian(x))))
    W4 = s.Rational(16, 3)*R*R*b*b*d
    zero(W4**2-5*b**4*Q/(27*s.pi*R), 'full fourth fine-moment derivative and physical direction curvature agree sharply')
    c4 = W4/24
    epsilon = s.symbols('epsilon', positive=True)
    allowance = 5*b**4/(62208*s.pi*epsilon*R)
    zero(epsilon*Q+allowance-c4-(s.sqrt(epsilon*Q)-s.sqrt(allowance))**2,
         'Young repair retains a nonzero initial allowance')
    nu = s.symbols('nu', positive=True)
    ratio_table = {}
    for power in (0, 1, 2):
        angular_spent = nu*(2*b)**power*Q*t**5/20
        ratio = s.simplify(c4*t**4/angular_spent)
        zero(s.diff(t*ratio, t), 'local price ratio is a positive constant times inverse time')
        if not (t*ratio).is_positive:
            raise ArithmeticError('positive physical price ratio')
        ratio_table[str(power)] = str(s.factor(t*ratio))
    return {'actual_direction': 'xi_t(0)=0, xi_tt(0)=-Pi_perp Hess(p0)e_z; int|grad xi(t)|^2=(Q/4)t^4+o(t^4)',
            'coercivity': '|W_f^(4)(0)|^2<=(5b^4/(27piR))*Q for the actual affine-core NS family',
            'cost': 'nu int_0^t int_B_R |omega|^p|grad xi|^2=(nu*(2b)^p*Q/20)*t^5+o(t^5), p=0,1,2',
            'inverse_time_ratio_coefficient_in_quartic_fixture': ratio_table,
            'physical_adversary': 'reuse harmonic_fine_renewal real compact parents with d_total<0; Q is finite and positive by the bound',
            'repair': '|c4|<=epsilon*Q+5b^4/(62208pi*epsilon*R), with c4=W_f^(4)(0)/24',
            'scope': 'the exact annular R3 data attain the leading coefficient; the earlier periodic six-packet data retain all higher harmonics and need not attain equality'}


def annular_parents():
    c = s.symbols('c', real=True)
    f, g = s.symbols('f g', real=True)
    X, Y, Z = x
    values = {}
    for m in (1, 2):
        v = Z**m*s.Matrix([-Y, X, 0])
        B = f*v.jacobian(x)+2*g*v*x.T
        zero(s.trace(B), 'each actual annular angular swirl is divergence free')
        zero(s.trace(B*B)+2*Z**(2*m)*f*f+4*Z**(2*m)*(X*X+Y*Y)*f*g,
             'the full Cartesian pressure source agrees with the radial Legendre source')
        coefficients = {}
        for ell in range(2, 2*m+3, 2):
            A = s.Rational(2*ell+1, 2)*s.integrate(c**(2*m)*s.legendre(ell, c), (c, -1, 1))
            Bc = s.Rational(2*ell+1, 2)*s.integrate(c**(2*m)*(1-c*c)*s.legendre(ell, c), (c, -1, 1))
            coefficient = s.simplify((-2*A+(2*m-ell+2)*Bc)/(2*ell+1))
            coefficients[ell] = coefficient
        values[m] = coefficients
    zero(values[1][2]+s.Rational(8, 35), 'first angular shell supplies a pure quadratic core pressure')
    zero(values[1][4], 'the highest fourth harmonic of the first shell cancels exactly')
    zero(values[2][2]+s.Rational(16, 105), 'second angular shell quadratic coefficient')
    zero(values[2][4]+s.Rational(16, 231), 'second angular shell has strictly negative quartic core pressure')
    zero(values[2][6], 'the highest sixth harmonic of the second shell cancels exactly')
    H2 = [x[i]**2-(sum(x[j]**2 for j in range(3) if j != i))/2 for i in range(3)]
    zero(sum(H2), 'three jointly chosen quadratic core harmonics cancel')
    I3 = s.symbols('I3', positive=True)
    zero(values[1][2]*(2*I3/3)-values[2][2]*I3,
         'the two transverse first-order shells match the axial second-order quadratic coefficient')
    return {'fields': 'on three disjoint concentric annuli, u_m,n=f(r)*(n.x)^m*(n cross x), smooth compact radial f',
            'm1': 'core p=C-(8/35)*(int r*f^2 dr)*H2(n), with fourth harmonic exactly zero',
            'm2': 'core p=C-(16/105)*(int r^3*f^2 dr)*H2(n)-(16/231)*(int r*f^2 dr)*H4(n), sixth harmonic zero',
            'joint_choice': 'one m=2 z-shell and m=1 x/y shells, each transverse moment int r*f^2=(2/3)int r^3*f_z^2, cancel the entire quadratic and retain a negative pure quartic',
            'actual_scope': 'R3 initial canonical pressure only; compact rotation core has quadratic pressure, so the sharp negative quartic is attained by actual unforced local histories',
            'not_claimed': 'the shells preserve this geometry later, periodic exact sharpness, or repeated renewal payment'}


def scaling():
    lam, R0, b, Q, eps = s.symbols('lambda R0 b Q epsilon', positive=True)
    zero((lam**4*b*b)*s.sqrt(lam/R0)*s.sqrt(lam**7*Q)-lam**8*b*b*s.sqrt(Q/R0),
         'direction-curvature bound scales exactly like the fine fourth derivative')
    zero(lam*eps*(lam**7*Q)-lam**8*eps*Q,
         'Young parameter has its retained scale')
    zero((lam**2*b)**4/(lam*eps*(R0/lam))-lam**8*b**4/(eps*R0),
         'the positive remainder gains no critical power')
    return {'no_free_gain': 'Q scales lambda^7, W_f^(4) lambda^8, and the Young remainder b^4/(epsilon R) has the same scale',
            'rejected': 'any finite constant paying every small-prefix fine excess solely from accumulated LOCAL direction diffusion',
            'not_rejected': 'global diffusion with its exterior contribution, an initial full-datum allowance, above-threshold renewal or global regularity',
            'unpaid': 'the complete actual fine-history bound and its repeated changing-scale renewal'}


if __name__ == '__main__':
    output = {'joint_geometry': joint_kernel(), 'physical_price': direction_and_price(), 'annular_parents': annular_parents(), 'scaling': scaling()}
    inherited = Path(hf.__file__).parent
    names = ('pressure_direction_birth.py', 'harmonic_fine_renewal.py', 'harmonic_strain_filter.py', 'cosine_row_transfer.py')
    output['source_sha256'] = {name: hashlib.sha256((Path(__file__) if i == 0 else inherited/name).read_bytes()).hexdigest()
                               for i, name in enumerate(names)}
    print(json.dumps(output, indent=2))
