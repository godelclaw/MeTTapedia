#!/usr/bin/env python3
"""A fixed closed vortex-line shape can conceal actual stretching.

The complete NS reduction, initial global maximum, material line map and
reserve identities are checked exactly. Parabolic existence, positive-time
records and the continuum payment arguments in README.md remain analytic.
The parent is an autonomous two-dimensional part of the same fluid; this
does not model renewed feedback into arbitrary three-dimensional parents.
"""

import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.trigsimp(value)) == 0, label)


def curl(v, xyz):
    x, y, z = xyz
    return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     s.diff(v[0], z)-s.diff(v[2], x),
                     s.diff(v[1], x)-s.diff(v[0], y)])


def lap(value, xyz):
    return sum(s.diff(value, q, 2) for q in xyz)


def main():
    x, y, z, t, q = s.symbols('x y z t q', real=True)
    A, b, nu = s.symbols('A b nu', positive=True)
    xyz = (x, y, z)
    a = A*s.exp(-nu*t)
    theta = s.Function('theta')(t, x, y)
    u = s.Matrix([a*s.sin(y), a*s.sin(x), theta])
    pressure = a*a*s.cos(x)*s.cos(y)
    B = u.jacobian(xyz)
    zero(s.trace(B), 'the entire physical velocity is incompressible')
    residual = u.diff(t)+B*u+s.Matrix([s.diff(pressure, k) for k in xyz])
    residual -= nu*u.applyfunc(lambda row: lap(row, xyz))
    zero(residual[0], 'the first parent retains the actual pressure')
    zero(residual[1], 'the second parent retains the actual pressure')
    scalar = s.diff(theta, t)+a*(s.sin(y)*s.diff(theta, x)
                                +s.sin(x)*s.diff(theta, y))
    scalar -= nu*lap(theta, xyz)
    zero(residual[2]-scalar, 'the vertical fluid obeys the full scalar equation')
    zero(lap(pressure, xyz)+s.trace(B*B), 'this is the full canonical pressure')
    omega = curl(u, xyz)
    gradtheta = s.Matrix([s.diff(theta, x), s.diff(theta, y)])
    parent_B = B[:2, :2]
    zero((omega.T*B*omega)[0]+(gradtheta.T*parent_B*gradtheta)[0],
         'the physical stretching equals the signed gradient exchange')

    d = x-y
    initial_theta = b*(s.sin(d)+s.sin(2*d)/4)
    u0 = s.Matrix([A*s.sin(y), A*s.sin(x), initial_theta])
    w0 = curl(u0, xyz)
    p0 = A*A*s.cos(x)*s.cos(y)
    tangent = -u0.jacobian(xyz)*u0-s.Matrix([s.diff(p0, k) for k in xyz])
    tangent += nu*u0.applyfunc(lambda row: lap(row, xyz))
    wt = curl(tangent, xyz)
    diagonal = {x: q, y: q}
    initial_g = 3*b/2
    for value in w0.subs(diagonal, simultaneous=True)-s.Matrix([-initial_g, -initial_g, 0]):
        zero(value, 'the entire original diagonal is one nonzero closed vortex line')
    expected_gt = b*(3*A*s.cos(q)/2-6*nu)
    for value in wt.subs(diagonal, simultaneous=True)-s.Matrix([-expected_gt, -expected_gt, 0]):
        zero(value, 'the full actual vorticity tangent on the line')
    M0 = s.sqrt(2)*initial_g
    zero((w0.dot(wt)).subs({x: 0, y: 0})/M0-M0*(A-4*nu),
         'the actual global-record witness retains viscosity')
    zero(s.diff(expected_gt/initial_g, q)/s.sqrt(2)+A*s.sin(q)/s.sqrt(2),
         'direction divergence can change even on the same straight line')

    c = s.symbols('c', real=True)
    g = c*c+c-s.Rational(1, 2)
    deficit = s.Rational(9, 4)-g*g
    zero(deficit-(1-c)*(2+c)*(c*c+c+1),
         'exact original global-maximum deficit')
    zero(c*c+c+1-((c+s.Rational(1, 2))**2+s.Rational(3, 4)),
         'positive lower bound in the global maximum certificate')
    margin = s.Rational(3, 2)*b*b-2*A*A
    require(margin.subs(b, 2*A) > 0, 'the allowed b=2A has a strict off-line margin')
    zero((w0.dot(w0)-2*b*b*(s.cos(d)+s.cos(2*d)/2)**2
          -A*A*(s.cos(x)-s.cos(y))**2), 'all curl components enter the global maximum')

    R = A*s.exp(-nu*t)/nu
    strain_clock = A*(1-s.exp(-nu*t))/nu
    zero(s.diff(R, t)+a, 'one original remaining parent resource')
    zero(s.diff(strain_clock, t)-a, 'actual accumulated parent strain')
    v, clock = s.symbols('v clock', real=True)
    qflow = 2*s.atan(s.exp(clock)*s.tan(v/2))
    jac = s.exp(clock)/(s.cos(v/2)**2+s.exp(2*clock)*s.sin(v/2)**2)
    zero(s.diff(qflow, clock)-s.sin(qflow), 'actual material line map on a half-angle chart')
    zero(s.diff(qflow, v)-jac, 'the exact material arclength density')
    zero(jac.subs(v, 0)-s.exp(clock), 'material expansion at the record point')
    zero(jac.subs(v, s.pi)-s.exp(-clock), 'material compression on the same closed line')
    zero(expected_gt/initial_g-A*s.cos(q)+4*nu,
         'physical vorticity divided by material stretch is not the inviscid constant')

    # Normalized spatial means, including both Fourier harmonics.
    phase = s.symbols('phase', real=True)
    f = s.sin(phase)+s.sin(2*phase)/4
    mean = lambda expr: s.integrate(s.expand_trig(expr), (phase, -s.pi, s.pi))/(2*s.pi)
    E0 = A*A+b*b*mean(f*f)
    Y0 = 2*b*b*mean(s.diff(f, phase)**2)
    Z0 = A*A+Y0
    zero(E0-A*A-s.Rational(17, 32)*b*b, 'complete original energy')
    zero(Y0-s.Rational(5, 4)*b*b, 'complete vertical initial gradient stock')
    zero(Z0-A*A-s.Rational(5, 4)*b*b, 'complete original enstrophy')

    # The old all-history reserve is reused, with this datum's Y(0).
    Y, G, D, E = s.symbols('Y G D E', real=True)
    Wprime = (2*G-2*nu*D)*(E-1)-2*a*Y*E
    for sign in (-1, 1):
        # |G|<=aY; E=exp(2R)>=1. This writes the residual as sums
        # with nonpositive coefficients on its respective sign cone.
        total = s.expand(Wprime+2*sign*G+2*nu*(E-1)*D)
        if sign == 1:
            zero(total-2*E*(G-a*Y), 'positive exchange is paid once')
        else:
            zero(total-(2*E*(-G-a*Y)+4*(E-1)*G),
                 'negative exchange and return are paid by the same stock')

    return {
        'actual_NS_class': 'u=(A exp(-nu t)sin y,A exp(-nu t)sin x,theta(t,x,y)); p=A^2 exp(-2nu t)cos x cos y',
        'initial_theta': 'b[sin(x-y)+(1/4)sin(2x-2y)], b=2A, A>4nu',
        'complete_initial_energy': str(E0),
        'complete_initial_enstrophy': str(Z0),
        'original_global_vorticity_maximum': str(M0),
        'actual_record_rate_at_origin': str(s.factor(M0*(A-4*nu))),
        'closed_material_curve': '(q,q,0) in flat T3; length2pi sqrt2, curvature0; remains a vortex line on a common positive interval',
        'material_jacobian': str(jac),
        'remaining_original_parent_clock': str(R),
        'direction_divergence_rate_on_line': '-A sin(q)/sqrt(2); initial divergence0',
        'viscous_line_ratio_initial_log_rate': '-4nu',
        'all_horizon_BKM_bound': '2A(1-exp(-nu H))/nu+H M0 exp(A/nu), chosen before every same-datum prefix',
        'signed_history_stock': '(exp(2A exp(-nu t)/nu)-1)||grad theta(t)||2^2; pays2 integral|G| with one viscous debit',
        'restriction': 'three-component periodic NS independent of z; theta has no feedback into its autonomous horizontal parents; no arbitrary-data or whole-space conclusion',
        'decision': 'shape-only pricing fails on actual new global records; material stretching density, direction divergence and viscous cross-line data must remain',
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
