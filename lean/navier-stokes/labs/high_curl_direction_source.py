"""Exact algebra for an unforced high-curl turning event with zero radial work.

This checks the displayed finite identities and conservative error arithmetic.
The parabolic maximum principle, smooth dependence, and time-root argument
are analytic arguments; they are not certified by this program or by Lean.
The separate numerical calibration is not used to prove the PDE claim.
"""

import json
import sympy as s


def need(ok, label):
    if not ok:
        raise RuntimeError(label)


def zero(expr, label):
    need(s.simplify(s.expand_trig(expr)) == 0, label)


def main():
    x, y, z, t = s.symbols("x y z t", real=True)
    nu = s.symbols("nu", positive=True)
    n = s.symbols("n", positive=True)
    eps = s.Rational(1, 10)
    beta = s.Integer(4)
    coords = (x, y, z)
    U = s.exp(-nu*t)*s.sin(y)
    th = s.Function("theta")(t, x, y)
    u = s.Matrix([U, 0, th])

    def div(a):
        return sum(s.diff(a[k], coords[k]) for k in range(3))

    def curl(a):
        return s.Matrix([s.diff(a[2], y)-s.diff(a[1], z),
                         s.diff(a[0], z)-s.diff(a[2], x),
                         s.diff(a[1], x)-s.diff(a[0], y)])

    def adv(a, b):
        return b.jacobian(coords)*a

    def lap(a):
        return a.applyfunc(lambda b: sum(s.diff(b, c, 2) for c in coords))

    zero(div(u), "incompressible actual ansatz")
    residual = u.diff(t)+adv(u, u)-nu*lap(u)
    zero(residual[0], "horizontal heat equation")
    zero(residual[1], "second velocity equation")
    zero(residual[2]-(s.diff(th, t)+U*s.diff(th, x)
                       -nu*(s.diff(th, x, 2)+s.diff(th, y, 2))),
         "exact scalar third equation")
    zero(div(adv(u, u)), "canonical periodic pressure has zero source")
    full_stretch = adv(curl(u), u)
    need(all(s.simplify(a.subs(y, s.pi/2)) == 0 for a in full_stretch),
         "no full material stretching at the observation point")
    q = s.Function("q")(t, x, y)
    bh = s.Matrix([0, 0, q])
    v = curl(bh)
    need(adv(bh, bh) == s.zeros(3, 1), "no autonomous vertical nonlinearity")
    zero((v.dot(adv(v, bh))), "pure high stretching is identically zero")
    R = curl(s.Matrix([0, 0, -U*s.diff(th, x)]))
    zero(R[0]+s.diff(U, y)*s.diff(th, x)+U*s.diff(th, x, y),
         "all parent derivative terms retained")
    zero(R[1]-U*s.diff(th, x, 2), "second parent source")
    zero(s.diff(U, y).subs(y, s.pi/2), "observation point only")

    # Initial original resources; cross modes are orthogonal in x.
    energy = s.Rational(1, 2)+5*eps**2/(8*n**2)
    grad_bound = 1+eps*(1+s.sqrt(5)/2)
    need(grad_bound < 2, "original gradient bound")
    need(s.Rational(1, 2) < 1, "cutoff below every nonzero x frequency")
    zero((s.Integer(2)/(beta/n**2))-n**2/2,
         "cutoff fixed by original strain chart")

    # Check the limiting source from the SAME original heat subtraction.
    tau = s.symbols("tau", real=True)
    f1 = s.exp(-s.I*tau)
    f2 = s.exp(-2*s.I*tau)
    w = s.Matrix([s.re(s.I*f2)/2, s.im(f1+f2)])
    wp = s.Matrix([s.im(s.I*f2), -s.re(f1+2*f2)])
    need(all(s.simplify(a) == 0 for a in w.diff(tau)-wp), "limit source is derivative")
    dot = s.simplify(s.expand_trig(w.dot(wp)))
    target = s.sin(tau)*(10*s.cos(tau)**3+6*s.cos(tau)**2
                         -4*s.cos(tau)-2)
    zero(dot-target, "limiting radial work")
    cross = s.det(s.Matrix.hstack(w, wp))
    zero(cross+s.sin(tau)**3, "limiting angular source")
    endpoints = [s.simplify(dot.subs(tau, a)) for a in [s.pi/4, s.pi/3]]
    zero(endpoints[0]-(1+s.sqrt(2))/2, "first endpoint exact")
    zero(endpoints[1]+5*s.sqrt(3)/8, "second endpoint exact")
    need(endpoints[0] > 1 and endpoints[1] < -1, "strict radial sign change")
    # On this interval s>=sqrt(2)/2,c>=1/2, so |w_y|>=sqrt(2).
    need(s.sqrt(2)/2*(1+2*s.Rational(1, 2)) == s.sqrt(2), "lower magnitude")
    need(s.sqrt(2)/4 > s.Rational(1, 3), "uniform limiting cross gap")
    need(s.Rational(1, 2)**2+3**2 < 4**2, "uniform vector upper bound")
    need(1**2+3**2 < 4**2, "uniform source upper bound")

    # Modulus maximum-principle residual bounds, j<=2,m<=1,n>=1,T=2.
    T = s.Integer(2)
    residual_bound = 5+8*T+4*T**2
    derivative_residual = 5+26*T+28*T**2+8*T**3
    need(residual_bound == 37 and derivative_residual == 233,
         "parabolic residual constants")
    error = T*residual_bound
    derivative_error = T*(derivative_residual+2*error)
    need(error == 74 and derivative_error == 762, "integrated error constants")
    # Differentiated phase: |G'''| <= |phi'|^3+3|phi'||phi''|+|phi'''|.
    N, tt = s.symbols("N tt", nonnegative=True)
    cubic = (N+2*tt)**3+3*(N+2*tt)*2*tt+2*tt
    zero(cubic-(N**3+6*tt*N**2+(12*tt**2+6*tt)*N
                +8*tt**3+12*tt**2+2*tt), "phase derivative bound")
    # Heat errors: j=1,m=0 gives 2; j=2,m=1 gives 10.
    vx_error = derivative_error+s.Rational(1, 2)*(derivative_error+10)
    vy_error = 2*error+2+10
    rx_error = 2*derivative_error+T
    ry_error = 3*error+3*T
    need(vx_error+vy_error == 1308 and rx_error+ry_error == 1754,
         "observable errors")
    common = s.Integer(2000)
    n0 = s.Integer(2)**20
    need(common*beta/n0 < s.Rational(1, 100), "finite explicit n threshold")
    e = s.Rational(1, 100)
    product_error = 8*e+e**2
    need(product_error == s.Rational(801, 10000), "dot and determinant error")
    need(product_error < s.Rational(1, 12), "strict error margin")
    need(s.Rational(1, 3)-product_error > s.Rational(1, 4), "actual cross margin")
    need(s.sqrt(2)-e > 1 and 4+e < 5, "actual vector margins")
    need(s.Rational(1, 4)/25 == s.Rational(1, 100), "angular-rate lower bound")
    delta = eps/4
    need(delta > 0 and delta < eps, "original active threshold")

    # The entropy derivative is radial; it vanishes when v dot R does.
    a0, a1, r0, r1, d = s.symbols("a0 a1 r0 r1 d", real=True)
    phi = (d*d+a0*a0+a1*a1)**s.Rational(3, 4)-s.Abs(d)**s.Rational(3, 2)
    radial = sum(s.diff(phi, a)*r for a, r in [(a0,r0),(a1,r1)])
    zero(radial-s.Rational(3, 2)*(a0*r0+a1*r1)
         /(d*d+a0*a0+a1*a1)**s.Rational(1, 4), "exact radial critical work")
    nu0 = s.symbols("nu0", positive=True)
    A = nu0*n*n/beta
    zero(A*(beta/n**2)-nu0, "fixed-viscosity amplitude-time scaling")
    zero(A*n/100-nu0*n**3/(100*beta), "scaled angular rate")
    print(json.dumps({
        "checks": "all exact algebra passed",
        "base": "actual unforced periodic triangular NS; all generated modes retained",
        "energy_mean": str(energy),
        "gradient_upper_bound": str(grad_bound),
        "limiting_dot": str(target),
        "limiting_cross": "-sin(tau)^3",
        "endpoint_dot": [str(a) for a in endpoints],
        "error_constants": {"F":74, "D_F":762, "v":1308, "R":1754},
        "sufficient_frequency": int(n0),
        "angular_source_rate": "> n/100 at an exact zero radial-work event",
        "pure_high_stretching": "identically zero",
        "scope": "no pointwise multiplicative radial-to-angular conversion; history payment OPEN",
        "PDE_arguments": "analytic, not certified by the finite algebra or Lean",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
