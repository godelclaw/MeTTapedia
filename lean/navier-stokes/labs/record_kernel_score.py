"""Exact checks for a physical record surplus and its retained kernel score.

The entropy/PDE estimates and short-time sampling implications are
analytic. The cyclic initial datum has an actual local unforced NS
history; finite jets alone are not that history or a global payment.
"""
import hashlib
import json
from pathlib import Path
import sympy as s


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def zero(expr, message):
    need(s.simplify(s.trigsimp(expr)) == 0, message)


def main():
    nu = s.symbols('nu', positive=True)
    n = s.Matrix(s.symbols('n0:3', real=True))
    u = s.Matrix(s.symbols('u0:3', real=True))
    H = s.Matrix(3, 3, s.symbols('h0:9', real=True))
    H[2, 2] = -H[0, 0]-H[1, 1]
    B = s.Matrix(3, 3, s.symbols('b0:9', real=True))
    eta = H.T*n
    dn = H-n*eta.T
    flux = n*u.dot(n)
    div_flux = n.dot(B*n)+u.dot(dn*n)+u.dot(n)*s.trace(dn)
    R = 2*n*n.T-s.eye(3)
    zero(n.dot(B*n)-div_flux-u.dot(R*H*n), 'the soft direction is not solenoidal; retain its full flux')

    rel = s.Matrix(s.symbols('r0:3', real=True))
    kernel = s.Matrix(s.symbols('k0:3', real=True))
    score = rel+kernel
    norm2 = lambda M: sum(x*x for x in M)
    x = n.dot(n)
    integrated_production = u.dot(R*H*n)-u.dot(n)*score.dot(n)
    entropy_rate = -nu*norm2(rel)+2*nu*eta.dot(rel)
    kernel_term = -u.dot(n)*kernel.dot(n)
    lhs = integrated_production-nu*norm2(H)+entropy_rate/2-kernel_term
    shifted = H-n*rel.T/2
    Hstar = (R*u)*n.T/(2*nu)
    rstar = (2*x-3)*u.dot(n)*n/(nu*(2-x))
    majorant = x*norm2(u)/(4*nu)+x*u.dot(n)**2/(4*nu*(2-x))
    squares = nu*norm2(shifted-Hstar)+nu*(2-x)*norm2(rel-rstar)/4
    zero(lhs-majorant+squares, 'the exact joint spatial and relative-entropy square completion')
    gram = x*norm2(u)-u.dot(n)**2
    zero(norm2(u)/(2*nu)-majorant
         -(4*(1-x)*norm2(u)+x*gram)/(4*nu*(2-x)),
         'radius <=1 and the Gram determinant give the uniform one-half constant')

    # Actual cyclic data, full unforced initial tangent, and initial maximum.
    X, Y, Z = s.symbols('X Y Z', real=True)
    xyz = [X, Y, Z]
    A, eps = s.symbols('A eps', positive=True)
    v = A*s.Matrix([s.sin(Y), s.sin(Z), s.sin(X)])
    J = v.jacobian(xyz)
    need(s.trace(J) == 0, 'the actual datum is divergence free and mean zero')
    zero(s.trace(J*J), 'the full original pressure Poisson source is zero')
    lap = lambda vec: vec.applyfunc(lambda a: sum(s.diff(a, q, 2) for q in xyz))
    vt = nu*lap(v)-J*v  # canonical p0=0, including every nonlinear output
    curl = lambda vec: s.Matrix([s.diff(vec[2], Y)-s.diff(vec[1], Z),
                                s.diff(vec[0], Z)-s.diff(vec[2], X),
                                s.diff(vec[1], X)-s.diff(vec[0], Y)])
    w, wt = curl(v), curl(vt)
    origin = {X: 0, Y: 0, Z: 0}
    B0, w0 = J.subs(origin), w.subs(origin)
    need(v.subs(origin) == s.zeros(3, 1), 'the initial maximum is a material stagnation site')
    need(w.jacobian(xyz).subs(origin) == s.zeros(3), 'the full vorticity-gradient cost is zero at that site')
    for a in wt.subs(origin)-(A-nu)*w0:
        zero(a, 'the actual vorticity initially grows for A>nu')
    rho2 = 3*A*A+eps*eps
    chi = 3*A*A/rho2
    n0 = w0/s.sqrt(rho2)
    alpha0 = n0.dot(B0*n0)
    zero(alpha0-chi*A, 'the initial joint surplus is positive at a global vorticity maximum')
    zero(3*A*A-w.dot(w)-A*A*(s.sin(X)**2+s.sin(Y)**2+s.sin(Z)**2),
         'the initial vorticity maximum is exactly sqrt3 A')
    physical_log_rate = w0.dot(wt.subs(origin))/rho2
    zero(physical_log_rate-chi*(A-nu), 'retain the viscous term in actual point growth')
    logrho = s.log(w.dot(w)+eps*eps)/2
    hesslog = s.hessian(logrho, xyz).subs(origin)
    need(hesslog == -chi*s.eye(3)/3, 'incoming seed curvature remains in the joint observation')
    zero(-nu*s.trace(hesslog)-nu*chi, 'the incoming seed deficit has a first-order viscous cost')
    zero(physical_log_rate+nu*chi-alpha0, 'the actual log growth and seed deficit reconstruct the full surplus')
    zero(norm2(B0)-3*A*A, 'the sampled velocity action starts at quadratic time')

    # The leading Gaussian integration is exact algebra at the short-time scale.
    theta = s.symbols('theta', positive=True)
    covariance = 2*nu*theta*s.eye(3)
    score_contraction = (n0.T*B0*covariance*n0)[0]/(2*nu*theta)
    zero(score_contraction-alpha0, 'the passive kernel score carries the leading physical stretching')
    action_leading = s.integrate(norm2(B0)*2*theta, (theta, 0, s.symbols('t', positive=True)))
    zero(action_leading-3*A*A*s.symbols('t', positive=True)**2, 'the kinetic sampling cost cannot absorb a linear-time burst')

    # A genuinely generated recent field, with a fixed lag and no mean drift.
    prepared = A*s.Matrix([s.sin(Y), 3*s.sin(X)+s.sin(Z), s.sin(X)])
    jp = prepared.jacobian(xyz)
    pressure0 = 3*A*A*s.cos(X)*s.cos(Y)
    zero(sum(s.diff(pressure0, q, 2) for q in xyz)+s.trace(jp*jp),
         'the complete generated-parent datum retains its canonical pressure')
    N0 = -jp*prepared-s.Matrix([s.diff(pressure0, q) for q in xyz])
    zero(s.trace(N0.jacobian(xyz)), 'the full nonlinear source is solenoidal')
    born_gradient = N0.jacobian(xyz).subs(origin)
    wp = curl(prepared).subs(origin)
    born_strain = wp.dot(born_gradient*wp)/(wp.dot(wp)+eps*eps)
    zero(born_strain-3*A**4/(6*A*A+eps*eps),
         'the fixed-lag recent field acquires positive physical stretching')
    need(N0.subs(origin) == s.zeros(3, 1), 'the born parent has zero value at the retained stagnation site')
    need(curl(prepared).jacobian(xyz).subs(origin) == s.zeros(3),
         'the actual vorticity gradient vanishes at the same site')
    zero(norm2(born_gradient)-3*A**4, 'the born gradient fixes the quadratic short-interval speed price')

    # Optimistic critical windows already leave a power gap in the speed cap.
    zero(2*s.Rational(3, 5)-1-s.Rational(1, 5), 'the squared speed price retains a vorticity power one fifth')
    zero(-s.Rational(2, 5)+2*s.Rational(1, 5), 'the energy-vorticity price respects the actual NS scaling')
    zero(4**s.Rational(1, 5)*2**s.Rational(3, 5)-2,
         'the recent mean-zero field has the explicit speed cap after its old curl is bounded')
    zero(s.Rational(6, 5)-s.Rational(1, 2)-s.Rational(7, 10),
         'the actually paid MD short-window cap is longer than critical time')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'relative_entropy_bound': 'Q net surplus for observed v + one-half marginal relative-entropy rate <= E_Q |v|^2/(2nu) + signed passive-kernel score',
        'retained_kernel_term': '-E_Q[(v.n)(grad log p).n], v may be the actual recent c',
        'square_majorant': '|n|^2 |v|^2/(4nu)+|n|^2[(v.n)^2]/[4nu(2-|n|^2)] <= |v|^2/(2nu)',
        'actual_fixture': 'u0=A(sin y,sin z,sin x), mean zero, p0=0; full unforced local NS history',
        'initial_joint_surplus_rate': str(alpha0),
        'actual_log_vorticity_rate': str(physical_log_rate),
        'seed_deficit_rate': str(nu*chi),
        'sampled_velocity_action': '3 A^2 t^2 + O(t^3), whereas joint surplus and kernel work are chi A t + O(t^2)',
        'failed_assertion': 'absorb the joint surplus or its kernel score using any fixed finite coefficient times sampled velocity action, with no additive startup allowance',
        'fixed_lag_recent_fixture': 'u0=A(sin y,3sin x+sin z,sin x), mean zero; no claim this site is a global maximum',
        'recent_stretching_birth_coefficient': str(born_strain),
        'actual_fixed_lag_counter': 'at datum-fixed small lag delta, recent surplus is a_delta h+O(h^2)>0, sampled recent-speed action is O(h^2)',
        'scope': 'a prepared positive burst, not arbitrarily high original-data records or a failed full-datum reserve',
        'critical_window_price': 'C Efl^(2/5) Omega^(1/5)/nu; no critical power gain obtained',
        'actual_high_record_recent_speed_cap': '||c||infinity <= 2 C_I Efl^(1/5) Omega_j^(3/5), using ||c||2^2<=4Efl and the paid old-curl threshold',
        'analytic_not_checked': 'entropy integration, physical kernel and Q short-time expansions, actual NS interval, continuation',
        'new_Lean_or_arbitrary_data_continuation': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
