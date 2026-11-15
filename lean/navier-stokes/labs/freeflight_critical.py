"""Exact fixtures for a critical vorticity/stretching observer.

The integrated pressure payment and continuation adapter are analytic.
Finite Fourier tests retain the canonical pressure and exact NS tangent;
they certify no arbitrary-time fluid estimate and introduce no Lean proof.
"""
import json
import sympy as s

import mixed_parent_action as f


def point(v):
    return s.Matrix([s.simplify(sum(a.values())) for a in v])


def grad(v):
    return [[f.dx(v[i], j) for j in range(3)] for i in range(3)]


def lap(v):
    return [f.add(*(f.dx(f.dx(a, j), j) for j in range(3))) for a in v]


def mv(B, v):
    return [f.add(*(f.times(B[i][j], v[j]) for j in range(3))) for i in range(3)]


def origin_matrix(B):
    return s.Matrix([[s.simplify(sum(a.values())) for a in row] for row in B])


def profile_checks():
    t = s.symbols('t', positive=True)
    poly = 4*t**5-3*t**4-4*t**2+3
    f.zero(poly-(t-1)**2*(4*t**3+5*t**2+6*t+3), 'critical gradient price')
    x, b = s.symbols('x b', positive=True)
    rho = s.sqrt(b*b+x*x)
    phi = rho**s.Rational(3, 2)-b**s.Rational(3, 2)
    a = 3/(2*s.sqrt(rho))
    f.zero(s.diff(phi, x)-a*x, 'radial critical gradient')
    f.zero(s.diff(phi, x, 2)-a*(1-x*x/(2*rho*rho)), 'positive radial Hessian')
    # rho^(3/2)-b^(3/2) <= 3(rho^2-b^2)/(4sqrt(b)).
    f.zero(3*(t**4-1)-4*(t**3-1)-(t-1)**2*(3*t*t+2*t+1),
           'finite original L2 profile price')
    A, Z, H, nu, ell, E, D, Q = s.symbols('A Z H nu ell E D Q', positive=True)
    c = ell**2*H/(8*nu)
    Aprime = ell*s.sqrt(A*Z)+Q-nu*D
    Jprime = -2*nu*c*Z
    remaining = s.expand(Aprime+Jprime-(A+c*E)/H+nu*D-Q+c*E/H)
    f.zero(remaining+(s.sqrt(A/H)-ell*s.sqrt(H*Z)/2)**2,
           'one original low-pressure energy debit and absolute discount')
    return {'profile': '(b^2+|z|^2)^(3/4)-b^(3/2)',
            'critical_gradient_remainder': str(s.factor(poly)),
            'radial_Hessian_lower_factor': '1/2',
            'initial_profile_L2_factor': '3/(4sqrt(b))',
            'coarse_pressure_energy_coefficient': '3H^3 Mlo^2/(4nu sqrt(b))',
            'weak_mixed_price': '8nu H integral |grad u|op Ddensity (safe constant)'}


def fixture(n, sign):
    q = s.Rational
    u = f.vadd(f.harmonic((0, 1, 0), (-q(1, 2), 0, 0), True),
               f.harmonic((1, 0, 0), (0, q(1, 2), 1), True),
               f.harmonic((0, 0, 1), (1, 0, 0), True),
               f.harmonic((1, -1, 0), (0, 0, q(1, 2))),
               f.harmonic((1, 1, 0), (0, 0, -q(1, 2))))
    perturb = f.vscale(q(sign, n), f.vadd(
        f.harmonic((n, n, 0), (-q(1, 2), q(1, 2), 0)),
        f.harmonic((n, -n, 0), (-q(1, 2), -q(1, 2), 0)),
        f.harmonic((0, n, 0), (q(2, 3), 0, 0)),
        f.harmonic((0, 2*n, 0), (q(1, 3), 0, 0))))
    u = f.vadd(u, perturb)
    f.physical(u)
    B, w = grad(u), f.curl(u)
    zeta = mv(B, w)
    C = [f.add(*(f.times(f.dx(B[i][k], j), f.dx(w[k], j))
                 for k in range(3) for j in range(3))) for i in range(3)]
    Cdiv = [f.add(*(f.dx(f.add(*(f.times(B[i][j], f.dx(w[k], j))
                               for j in range(3))), k) for k in range(3)))
            for i in range(3)]
    f.exact(C, Cdiv, 'same-field divergence-free mixed derivative identity')
    N, p = f.source(u)
    nu = s.symbols('nu', positive=True)
    ut = f.vadd(N, f.vscale(nu, lap(u)))
    wt = f.curl(ut)
    zt = f.vadd(mv(grad(ut), w), mv(B, wt))
    P = [[f.dx(f.dx(p, i), j) for j in range(3)] for i in range(3)]
    Pw = mv(P, w)
    f.exact(f.vadd(wt, f.adv(u, w), f.vscale(-nu, lap(w))), zeta,
            'complete physical vorticity evolution at every Fourier mode')
    f.exact(f.vadd(zt, f.adv(u, zeta), f.vscale(-nu, lap(zeta))),
            f.vadd(f.vscale(-1, Pw), f.vscale(-2*nu, C)),
            'complete physical stretching acceleration at every Fourier mode')
    B0 = s.Matrix([[0, -q(1, 2), 1], [q(1, 2), 0, 0], [1, 0, 0]])
    f.need(origin_matrix(B) == B0, 'shared complete visible velocity gradient')
    f.need(point(u) == s.zeros(3, 1), 'common stagnation point')
    f.need(point(w) == s.Matrix([0, 0, 1]), 'shared vorticity')
    f.need(point(zeta) == s.Matrix([1, 0, 0]), 'shared stretching')
    f.need(point(C) == s.Matrix([2*sign*n, 0, 0]), 'hidden mixed curvature')
    v = f.vadd(w, zeta)
    z0 = point(v).col_join(point(zeta))
    rho = s.sqrt(1+z0.dot(z0))
    f.zero(rho-2, 'fixed critical radius at the shared point')
    Hess = 3/(2*s.sqrt(rho))*s.eye(6)-3/(4*rho**s.Rational(5, 2))*(z0*z0.T)
    Dz = [point([f.dx(a, j) for a in v]).col_join(
               point([f.dx(a, j) for a in zeta])) for j in range(3)]
    D = s.simplify(sum((g.T*Hess*g)[0] for g in Dz))
    f.zero(D-105/(16*s.sqrt(2)), 'same positive entropy diffusion at the point')
    d = point(v)+point(zeta)
    Qp = s.simplify(-3*d.dot(point(Pw))/(2*s.sqrt(rho)))
    Qc = s.simplify(-3*nu*d.dot(point(C))/s.sqrt(rho))
    f.zero(Qc+6*s.sqrt(2)*nu*sign*n, 'unbounded signed mixed production')
    lap_z = point(lap(v)).col_join(point(lap(zeta)))
    lap_phi = s.simplify(3*z0.dot(lap_z)/(2*s.sqrt(rho))+D)
    # h'= -1 is retained in the ordinary derivative of omega+h*zeta.
    z_time = point(f.vadd(wt, zt, f.vscale(-1, zeta))).col_join(point(zt))
    ordinary = s.simplify(3*z0.dot(z_time)/(2*s.sqrt(rho)))
    f.zero(ordinary-nu*lap_phi-(Qp+Qc-nu*D),
           'full ordinary derivative retains the compensating Laplacian')
    f.zero(ordinary-s.sqrt(2)*(3-15*nu)/4,
           'physical time derivative is independent of hidden high frequency')
    f.zero(lap_phi-s.sqrt(2)*(192*sign*n-15)/32,
           'complete compensating spatial Laplacian')
    f.zero(f.energy(u)-s.Rational(3, 2)-s.Rational(7, 9*n*n),
           'uniform original energy bound')
    # A fixed pressure split also retains the parity cancellation.
    plo = {k:a for k, a in p.items() if sum(j*j for j in k) <= 4}
    Plo = [[f.dx(f.dx(plo, i), j) for j in range(3)] for i in range(3)]
    return {'n':n, 'sign':sign, 'velocity_modes':len(set().union(*(a.keys() for a in u))),
            'canonical_pressure_modes':len(p), 'energy_per_unit_volume':str(f.energy(u)),
            'Pomega_origin':[str(a) for a in point(Pw)],
            'Plo_omega_origin':[str(a) for a in origin_matrix(Plo)*point(w)],
            'grad_omega_origin':str(origin_matrix(grad(w))),
            'grad_zeta_origin':str(origin_matrix(grad(zeta))),
            'mixed_C_origin':[str(a) for a in point(C)],
            'entropy_diffusion_origin':str(D), 'pressure_source_origin':str(Qp),
            'mixed_source_origin':str(Qc), 'ordinary_entropy_derivative_origin':str(ordinary),
            'laplacian_entropy_origin':str(lap_phi),
            'classification':'actual smooth periodic NS initial tangent; no later history cap'}


if __name__ == '__main__':
    result = {'scalar':profile_checks(), 'fixtures':[fixture(n, sign)
              for n, sign in [(3, 1), (3, -1), (5, 1), (9, -1)]]}
    common = ['Pomega_origin', 'Plo_omega_origin', 'grad_omega_origin',
              'grad_zeta_origin', 'entropy_diffusion_origin',
              'pressure_source_origin', 'ordinary_entropy_derivative_origin']
    for key in common:
        f.need(all(r[key] == result['fixtures'][0][key] for r in result['fixtures']),
               'same reduced data across all exact adversarial fixtures: '+key)
    print(json.dumps(result, indent=2, sort_keys=True))
