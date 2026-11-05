"""Complete NS production of a pressure-Hessian stretching reserve.

Exact full Fourier derivatives support the analytic local NS statements
in the accompanying README. No arbitrary-data payment or Lean theorem
is established here.
"""
import json
import sympy as s
import mixed_parent_action as f
import stretching_intermittency as si


def grad(u):
    return [[f.dx(u[i], j) for j in range(3)] for i in range(3)]


def traceprod(B, C):
    return f.add(*(f.times(B[i][j], C[j][i])
                   for i in range(3) for j in range(3)))


def square(B):
    return [[f.add(*(f.times(B[i][k], B[k][j]) for k in range(3)))
             for j in range(3)] for i in range(3)]


def lap(a):
    return {k: -sum(j*j for j in k)*v for k, v in a.items()}


def norm(a):
    return si.meanprod(a, a)


def hessian(p):
    return [[f.dx(f.dx(p, i), j) for j in range(3)] for i in range(3)]


def matrix_norm(B):
    return sum(norm(a) for row in B for a in row)


def complete_balance(u, nu):
    f.physical(u)
    N, p = f.source(u)
    ut = f.vadd(N, f.vscale(nu, si.lap(u)))
    B, Bt, P = grad(u), grad(ut), hessian(p)
    q = traceprod(B, B)
    qt = f.scale(2, traceprod(B, Bt))
    f.need(not f.add(lap(p), q), 'the actual pressure retains its full Poisson source')
    energy = norm(q)
    f.zero(energy-matrix_norm(P), 'the complete pressure-Hessian and Poisson-source energies agree')
    cubic = traceprod(square(B), B)
    bp = traceprod(B, P)
    mixed = f.add(*(traceprod([[f.dx(a, k) for a in row] for row in B],
                             [[f.dx(a, k) for a in row] for row in B])
                    for k in range(3)))
    material = f.add(qt, si.dot(u, [f.dx(q, j) for j in range(3)]),
                     f.scale(-nu, lap(q)))
    right = f.add(f.scale(-2, cubic), f.scale(-2, bp), f.scale(-2*nu, mixed))
    f.need(not f.add(material, f.scale(-1, right)),
           'the complete pressure-source material equation holds pointwise')
    euler = -4*si.meanprod(q, f.add(cubic, bp))
    viscous = -4*si.meanprod(q, mixed)-2*sum(norm(f.dx(q, j)) for j in range(3))
    rate = 2*si.meanprod(q, qt)
    f.zero(rate-euler-nu*viscous,
           'integrated transport cancels and both viscous pressure-source terms remain')
    stretching = si.first_balance(u, nu)
    return energy, euler, viscous, stretching


def cyclic_return(n, nu):
    u = si.field(n)
    N, p = f.source(u)
    f.need(not p, 'the entire cyclic initial pressure vanishes')
    ut = f.vadd(N, f.vscale(nu, si.lap(u)))
    Nt, pt = si.tangent(u, ut)
    utt = f.vadd(Nt, f.vscale(nu, si.lap(ut)))
    w, wt, wtt = f.curl(u), f.curl(ut), f.curl(utt)
    z = f.adv(w, u)
    zt = f.vadd(f.adv(wt, u), f.adv(w, ut))
    ztt = f.vadd(f.adv(wtt, u), f.vscale(2, f.adv(wt, ut)), f.adv(w, utt))
    Q2 = 2*(si.inner(zt, zt)+si.inner(z, ztt))
    E2 = 2*matrix_norm(hessian(pt))
    m2 = s.Rational(n, 2)
    f.zero(E2-72*m2**3, 'the complete generated pressure-Hessian return has coefficient 72')
    f.zero(Q2.subs(nu, 0)+12*m2**3,
           'the complete nonlinear stretching-vector return has coefficient minus 12')
    f.zero((Q2+E2/6).subs(nu, 0),
           'one-sixth cancels this entire initial inviscid second return')
    return {'profile_terms': n, 'Q_second': str(Q2), 'Hessian_second': str(E2),
            'completed_second': str(s.expand(Q2+E2/6)),
            'scope': 'initial full-NS derivatives; later geometry is not frozen'}


def phases(nu):
    U = si.field(1)
    N, _ = f.source(U)
    rows = []
    for sign in [-1, 1]:
        u = f.vadd(U, f.vscale(s.Rational(sign, 4), N))
        E, Ep, Ev, Q = complete_balance(u, nu)
        Nu, _ = f.source(u)
        kinetic_rate = 2*si.inner(u, f.vadd(Nu, f.vscale(nu, si.lap(u))))
        f.zero(f.energy(u)-s.Rational(99, 64), 'the original kinetic energies match')
        f.zero(kinetic_rate+s.Rational(51, 16)*nu,
               'the full unforced kinetic energy decreases despite possible reserve growth')
        f.zero(E-s.Rational(579, 2048), 'both phases have equal complete pressure-Hessian energy')
        f.zero(Ep-sign*s.Rational(573, 256), 'the actual nonlinear pressure-Hessian productions have opposite signs')
        f.zero(Ev+s.Rational(435, 256), 'both complete viscous pressure productions are retained')
        Phi = Q['Q']+E/6
        rate = s.expand(Q['Qprime']+(Ep+nu*Ev)/6)
        f.zero(Phi-s.Rational(1613, 2048), 'the completed original reserve is the same in both phases')
        f.zero(rate-(7*sign-827*nu)/256,
               'the entire actual reserve production includes physical pressure and viscosity')
        rows.append({'phase': sign, 'Q_pressure_production': str(Q['pressure']),
                     'Hessian_energy': str(E), 'Hessian_Euler_production': str(Ep),
                     'Hessian_viscous_production': str(Ev), 'Phi': str(Phi),
                     'Phi_prime': str(rate), 'kinetic_energy': str(f.energy(u)),
                     'kinetic_energy_prime': str(kinetic_rate),
                     'pressure_modes': Q['pressure_modes']})
    amplitude = s.symbols('amplitude', positive=True)
    rate = amplitude**4*(7*amplitude-827*nu)/256
    f.zero(rate.subs(amplitude, 128*nu)-s.Rational(69, 256)*(128*nu)**4*nu,
           'a finite amplitude gives strictly positive complete production at every positive viscosity')
    return rows


if __name__ == '__main__':
    nu = s.symbols('nu', positive=True)
    print(json.dumps({
        'reserve': 'Phi=integral |(grad u)curl u|^2+(1/6)integral |Hess p|_F^2',
        'cyclic_initial_returns': [cyclic_return(n, nu) for n in [1, 2]],
        'complete_phases': phases(nu),
        'actual_NS_transfer': 'u0=amplitude*(U+N(U)/4), amplitude>827nu/7; local smooth unforced NS has Phi(t)>Phi(0) for all sufficiently small positive t',
        'classification': 'analytic local PDE statements supported by complete exact Fourier derivatives, not a closed Fourier trajectory or Lean certificate',
        'rejected': 'automatic initial-value cap for this fixed pressure-Hessian completion',
        'not_rejected': 'a finite full-original-data signed history allowance or global regularity',
        'global_status': 'arbitrary-data history payment on R3 and T3 remains OPEN'
    }, indent=2, sort_keys=True))
