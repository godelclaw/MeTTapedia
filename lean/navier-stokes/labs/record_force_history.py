"""Record-scale parent sources and a force whose full history survives.

The general PDE estimates and compact-Euler existence input are analytic.
These exact checks cover complete physical time jets and scaling identities;
they do not certify an unforced singularity or arbitrary-data payment.
"""
import json
import math

import sympy as s
import pressure_history_source as f
from cyclic_pressure_history import velocity_time_jets


def need(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def zero(value, label):
    need(s.simplify(s.expand(value)) == 0, label)


def vadd(*vectors):
    return [f.add(*(v[j] for v in vectors)) for j in range(3)]


def vscale(c, v):
    return [f.scale(c, row) for row in v]


def divergence(v):
    return f.add(*(f.diff(v[j], j) for j in range(3)))


def project(v):
    return vadd(v, f.grad(f.green(divergence(v))))


def equalv(a, b, label):
    for j in range(3):
        f.equal(a[j], b[j], (label, j))


def harmonic(k):
    return {k: -f.II/2, tuple(-x for x in k): f.II/2}


def seed():
    x, y, z = [harmonic(k) for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    return [f.add(y, f.scale(f.QQ_I(1)/3, z)), x, f.scale(f.QQ_I(1)/3, x)]


def stress(b, u, Z, a):
    return [[f.add(f.mul(b[i], u[j]), f.scale(-1, f.mul(Z[i], a[j])))
             for j in range(3)] for i in range(3)]


def divtensor(T):
    return [f.add(*(f.diff(T[i][j], j) for j in range(3))) for i in range(3)]


def actual_parent_jets(nu):
    u, p = velocity_time_jets(seed(), nu, 3)
    H = [u[0]]
    for n in range(3):
        H.append([f.add(f.scale(nu, f.lap(H[n][j])),
                        f.scale(-1, f.add(*(f.scale(math.comb(n, k), f.adv(u[k], H[n-k][j]))
                                            for k in range(n+1))))) for j in range(3)])
    a = [project(v) for v in H]
    b = [vadd(v, vscale(-1, w)) for v, w in zip(H, a)]
    Z = [vadd(v, vscale(-1, w)) for v, w in zip(u, a)]
    sources = []
    for n in range(3):
        T = [[f.add(*(f.scale(math.comb(n, k), stress(b[k], u[n-k], Z[k], a[n-k])[i][j])
                      for k in range(n+1))) for j in range(3)] for i in range(3)]
        R = project(divtensor(T))
        raw = [f.add(*(f.scale(-math.comb(n, k),
                              f.add(f.adv(a[k], Z[n-k][i]),
                                    f.add(*(f.mul(f.diff(u[k][j], i), b[n-k][j])
                                            for j in range(3))))) for k in range(n+1)))
               for i in range(3)]
        equalv(R, project(raw), ('complete parent source', n))
        rhs = [f.add(f.scale(nu, f.lap(Z[n][i])), R[i],
                     f.scale(-1, f.add(*(f.scale(math.comb(n, k), f.adv(Z[k], Z[n-k][i]))
                                         for k in range(n+1))))) for i in range(3)]
        equalv(Z[n+1], project(rhs), ('actual generated equation', n))
        for r in [f.QQ_I(1)/2, f.QQ_I(1)/7]:
            # On the expanding torus, physical differentiation is r*diff.
            # The common Fourier labels are unchanged; no covering average.
            scaled = [[f.add(*(f.scale(math.comb(n, k),
                                      stress(vscale(r**(1+2*k), b[k]),
                                             vscale(r**(1+2*(n-k)), u[n-k]),
                                             vscale(r**(1+2*k), Z[k]),
                                             vscale(r**(1+2*(n-k)), a[n-k]))[i][j])
                              for k in range(n+1))) for j in range(3)] for i in range(3)]
            Rscaled = project(vscale(r, divtensor(scaled)))
            equalv(Rscaled, vscale(r**(3+2*n), R), ('actual source scaling', n, str(r)))
            equalv(vscale(r, f.curl(Rscaled)), vscale(r**(4+2*n), f.curl(R)),
                   ('actual curl-source scaling', n, str(r)))
            gp = vscale(r**(3+2*n), f.grad(p[n]))
            equalv(gp, vscale(r, f.grad(f.scale(r**(2+2*n), p[n]))),
                   ('canonical pressure scaling', n, str(r)))
            us = [vscale(r**(1+2*k), u[k]) for k in range(n+2)]
            hs = [vscale(r**(1+2*k), H[k]) for k in range(n+2)]
            ps = f.scale(r**(2+2*n), p[n])
            urhs = [f.add(f.scale(nu*r*r, f.lap(us[n][i])),
                          f.scale(-r, f.diff(ps, i)),
                          f.scale(-r, f.add(*(f.scale(math.comb(n,k),f.adv(us[k],us[n-k][i]))
                                               for k in range(n+1))))) for i in range(3)]
            hrhs = [f.add(f.scale(nu*r*r, f.lap(hs[n][i])),
                          f.scale(-r, f.add(*(f.scale(math.comb(n,k),f.adv(us[k],hs[n-k][i]))
                                               for k in range(n+1))))) for i in range(3)]
            equalv(us[n+1], urhs, ('scaled actual NS, same viscosity', n, str(r)))
            equalv(hs[n+1], hrhs, ('scaled original passive equation', n, str(r)))
        sources.append(R)
    equalv(Z[0], [{}, {}, {}], 'one original zero start')
    equalv(Z[1], [{}, {}, {}], 'no first-order reset source')
    equalv(Z[2], sources[1], 'first nonzero parent return')
    norm = f.dot(sources[1], sources[1]).get(f.ORIGIN, f.ZERO)
    need(norm.y == 0 and norm.x > 0, 'the full parent source really is generated')
    return dict(viscosity=str(nu),first_source_normalized_L2_squared=str(norm.x),
                velocity_jet_modes=[len(set().union(*v)) for v in u],
                source_modes=[len(set().union(*v)) for v in sources])


def balanced_forcing():
    delta, nu, c, E0 = s.symbols('delta nu c E0', positive=True)
    ell = delta**(-s.Rational(4, 9))
    d = s.exp(-9*nu*c*(1-delta**s.Rational(1, 9)))
    a = d*ell**s.Rational(3, 2)
    dt = lambda x: -s.diff(x, delta)
    E = a*a*ell**-3*E0
    Z = a*a*ell**-1*c*E0
    zero(dt(E)+2*nu*Z, 'exact unforced global energy balance')
    work = (dt(a)/a-s.Rational(3, 2)*dt(ell)/ell)*E+nu*Z
    zero(work, 'force does zero net mechanical work at every time')
    total_diss = (E0-E)/(2*nu)
    zero(dt(total_diss)-Z, 'finite entire-history dissipation')
    need(s.limit(E, delta, 0, dir='+') == E0*s.exp(-18*nu*c), 'positive terminal energy')
    r = 1/a
    fa = s.simplify(r**3*dt(a))
    fb = s.simplify(r**3*a*dt(ell)/ell)
    fc = s.simplify(nu*r**3*a*ell**2)
    zero(fa-d**-2*(s.Rational(2,3)*delta**s.Rational(1,3)-nu*c*delta**s.Rational(4,9)),
         'normalized time-force coefficient')
    zero(fb-d**-2*s.Rational(4,9)*delta**s.Rational(1,3), 'normalized dilation coefficient')
    zero(fc-nu*d**-2*delta**s.Rational(4,9), 'normalized viscous force')
    for q in [fa, fb, fc, r*ell, r*r/delta]:
        need(s.limit(q, delta, 0, dir='+') == 0, 'all local limit parameters vanish')
    for j in [0, 1, 2, 3]:
        for q in [fa, fb, fc]:
            need(s.limit(q*(r*ell)**j, delta, 0, dir='+') == 0,
                 ('spatial force derivatives vanish', j))
    zero(r**-1*E-E0*d**3*delta**(-s.Rational(2,3)), 'rescaled energy is not uniformly finite')
    # Absolute power has a nonzero delta^-1 leading profile, despite zero
    # spatially integrated power. Compact support excludes div(y|U|²)=0.
    alpha, beta = s.Rational(2,3), s.Rational(4,9)
    zero(alpha-s.Rational(3,2)*beta, 'leading power has zero integral')
    zero(alpha-3*s.Rational(2,9), 'power divergence coefficient on |U|²')
    zero(beta/2-s.Rational(2,9), 'power divergence coefficient on y.grad|U|²')
    return dict(terminal_energy=str(s.limit(E, delta, 0, dir='+')),
                total_dissipation=str((E0-E0*s.exp(-18*nu*c))/(2*nu)),
                net_force_work='0 at every time',
                normalized_force_coefficients=list(map(str,[fa,fb,fc])),
                absolute_spacetime_power='infinite; not controlled by net work',
                scope='compact steady Euler existence and PDE/change-of-variable proof are analytic')


def local_pde_fixture():
    x, y, z, L, A, Ad, Ld, nu = s.symbols('x y z L A Ad Ld nu', real=True)
    X = [x, y, z]
    U = s.Matrix([s.sin(L*y), s.sin(L*x), 0])
    u = A*U
    p = A*A*s.cos(L*x)*s.cos(L*y)
    adv = u.jacobian(X)*u
    gradp = s.Matrix([s.diff(p, q) for q in X])
    for v in adv+gradp:
        zero(v, 'the full nonlinear Euler term and pressure cancel')
    ut = Ad*U+A*Ld*s.diff(U,L)
    lapu = s.Matrix([sum(s.diff(v,q,2) for q in X) for v in u])
    force = ut-nu*lapu
    zero(sum(s.diff(force[j],X[j]) for j in range(3)), 'force remains solenoidal')
    for value in ut+adv+gradp-nu*lapu-force:
        zero(value, 'complete forced NS identity')
    return 'non-affine local identity fixture only; finite energy uses compact Gavrilov input'


def exponents():
    q = s.symbols('q', positive=True)
    e = 1-3/q
    k1 = s.Rational(1,2)+3/(2*q)
    k2 = s.Rational(1,2)+3/q
    zero(e-2*(1-k1), 'local vanishing alone has no all-past power gain')
    zero(2*e-2*(1-k2)-1, 'quadratic parent history gains one record length')
    return dict(q8_parent_power='5/8',q8_test_curl_power='5/8',
                heat_kernel_exponents=['11/16','7/8'],
                recent_parent_impulse_gain='epsilon^(5/16)',
                old_prefix_uniform_original_price_proved=False,
                nonlinear_generated_history_paid=False)


def passive_gradient_constants():
    # delta0=nu/(256 Ch² M²). The unweighted Volterra coefficient is1/8;
    # the sqrt(time)-weighted coefficient is pi/16<1/4.
    need(s.Rational(2,16)<s.Rational(1,2), 'initial-gradient contraction')
    need(s.pi<4, 'weighted heat convolution coefficient')
    x=s.symbols('x',positive=True)
    zero(s.integrate(1/s.sqrt(x*(1-x)),(x,0,1))-s.pi, 'Beta heat convolution')
    need(s.Rational(4,3)*16<32, 'long-window gradient constant')
    y=s.symbols('y',positive=True)
    # d/dy[log(1+y²)-y]=-(y-1)²/(1+y²), so log(1+x)<=sqrt(x).
    zero(s.diff(s.log(1+y*y)-y,y)+(y-1)**2/(1+y*y), 'explicit cap logarithm')
    return dict(gradient_bound='2 G0 + 32 Ch^2 H0_infinity M(t)/nu',
                projected_parent_bound='A0 + A1 log(1+M(t)/vstar)',
                original_constants=True,
                implication='a supplied original cap B on ||Z||infinity gives M<=2(B+A0)+A1^2/vstar',
                arbitrary_generated_cap_supplied=False)


if __name__ == '__main__':
    print(json.dumps(dict(actual_jets=[actual_parent_jets(f.QQ_I(1)),
                                     actual_parent_jets(f.QQ_I(2)/7)],
                          balanced_forcing=balanced_forcing(),
                          local_fixture=local_pde_fixture(),exponents=exponents(),
                          passive_gradient=passive_gradient_constants()),indent=2))
