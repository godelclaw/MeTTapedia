"""Exact second-return branching for three orthogonal Fourier parents.

The arbitrary phases and polarizations are symbolic. The full projected
NS source is retained. The local viscous PDE transfer and inequalities
are analytic arguments in README.md, not Lean certificates or a bound
on repeated geometric renewal for arbitrary initial data.
"""
import json

import sympy as s

import mixed_parent_action as f


def abs2(z):
    return s.expand(z*s.conjugate(z))


def inner(u, v):
    return s.expand(sum(s.conjugate(u[j].get(k, 0))*a
                        for j in range(3) for k, a in v[j].items()))


def laplacian(u):
    return [f.clean({k:-sum(q*q for q in k)*a for k, a in field.items()})
            for field in u]


def derivative_source(u, v):
    raw = f.vadd(f.adv(u, v), f.adv(v, u))
    divergence = f.div(raw)
    pressure = {k:s.expand(a/sum(q*q for q in k))
                for k, a in divergence.items() if any(k)}
    result = f.vscale(-1, f.vadd(raw, [f.dx(pressure, j) for j in range(3)]))
    f.physical(result)
    f.need(not f.add(f.div([f.dx(pressure, j) for j in range(3)]), divergence),
           'the complete derivative pressure solves its Poisson equation')
    f.exact(f.curl(result), f.vscale(-1, f.curl(raw)),
            'derivative pressure is removed only after taking curl')
    return result, pressure


def shell(u, n, radius_squared):
    return [{k:a for k, a in field.items()
             if s.simplify(sum(q*q for q in k)-radius_squared*n*n) == 0}
            for field in u]


def mode_count(u):
    return len(set().union(*u))


def arbitrary_polarizations():
    n = s.symbols('n', integer=True, positive=True)
    x = s.symbols('x0:6', real=True)
    y = s.symbols('y0:6', real=True)
    z = [a+s.I*b for a, b in zip(x, y)]
    parents = [s.Matrix([0, z[0], z[1]]),
               s.Matrix([z[2], 0, z[3]]),
               s.Matrix([z[4], z[5], 0])]
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    u = [{} for _ in range(3)]
    for k, a in zip(basis, parents):
        positive = tuple(n*q for q in k)
        negative = tuple(-q for q in positive)
        for j in range(3):
            if a[j] != 0:
                u[j][positive] = a[j]
                u[j][negative] = s.conjugate(a[j])
    f.physical(u)
    v, pressure = f.source(u)
    c, pressure_c = derivative_source(u, v)
    c5 = shell(c, n, 5)
    f.exact(v, shell(v, n, 2), 'all first-return modes have squared radius 2n squared')
    f.exact(c, f.vadd(shell(c, n, 1), shell(c, n, 3), c5),
            'every second-return mode is retained in shells 1, 3 and 5')
    Bsum, AXsum, Xsum = 0, 0, 0
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        h = 3-i-j
        alpha, beta = parents[i][j], parents[i][h]
        gamma, delta = parents[j][i], parents[j][h]
        S = alpha*delta+gamma*beta
        D = -alpha*s.conjugate(delta)+s.conjugate(gamma)*beta
        A = abs2(alpha)+abs2(gamma)
        B = abs2(beta)+abs2(delta)
        X = abs2(S)+abs2(D)
        f.zero(2*A*B-X-abs2(alpha*s.conjugate(beta)-gamma*s.conjugate(delta))
               -abs2(alpha*s.conjugate(beta)+s.conjugate(gamma)*delta),
               'pair bound X<=2AB has an exact sum-of-squares certificate')
        plus = tuple(n*(basis[i][q]+basis[j][q]) for q in range(3))
        minus = tuple(n*(basis[i][q]-basis[j][q]) for q in range(3))
        for component in range(3):
            f.zero(v[component].get(plus, 0)+(s.I*n*S if component == h else 0),
                   'complete sum-frequency source after pressure projection')
            f.zero(v[component].get(minus, 0)+(s.I*n*D if component == h else 0),
                   'complete difference-frequency source after pressure projection')
        for a, b, amplitude, difference in [(i, j, alpha, D),
                                            (j, i, gamma, -s.conjugate(D))]:
            for sign, coefficient in [(1, -amplitude*S), (-1, amplitude*difference)]:
                output = tuple(n*(2*basis[a][q]+sign*basis[b][q]) for q in range(3))
                for component in range(3):
                    expected = n*n*coefficient if component == h else 0
                    f.zero(c5[component].get(output, 0)-expected,
                           'all repeated-parent outputs include both input orders and full pressure')
        Bsum += B
        AXsum += A*X
        Xsum += X
    E, V2, C52 = f.energy(u), f.energy(v), f.energy(c5)
    f.zero(E-2*Bsum, 'normal pair masses account for every original coefficient')
    f.zero(V2-2*n*n*Xsum, 'norm of the complete first source')
    f.zero(C52-2*n**4*AXsum, 'norm of the complete new-shell feedback')
    f.zero(inner(u, v), 'initial quadratic energy cancellation')
    f.zero(inner(u, c)+V2, 'complete radial return is minus first-source squared norm')

    eps = s.symbols('eps', positive=True)
    sharp_substitution = dict(zip(x+y, [0, 1, eps, 0, 0, eps**3]+[0]*6))
    Es, Vs, Cs = [s.factor(q.subs(sharp_substitution)) for q in [E, V2, C52]]
    f.zero(Es-2*(1+eps**2+eps**6), 'sharp family original energy')
    f.zero(Vs-4*n*n*(eps**2+eps**6+eps**8), 'sharp family complete first source')
    f.zero(Cs-4*n**4*(eps**4+eps**6+eps**14), 'sharp family complete new-shell return')
    f.zero(s.limit(Es*Cs/Vs**2, eps, 0, dir='+')-s.Rational(1, 2),
           'sharp constant approached with all three noncoplanar parents present')
    amplitude = s.symbols('amplitude', positive=True)
    cyclic_substitution = dict(zip(x+y, [0, amplitude/2, amplitude/2, 0,
                                         0, amplitude/2]+[0]*6))
    Ec, Vc, Cc = [s.factor(q.subs(cyclic_substitution)) for q in [E, V2, C52]]
    f.zero(Ec-3*amplitude**2/2, 'fully coupled equal-parent energy')
    f.zero(Vc-3*n*n*amplitude**4/4, 'fully coupled equal-parent first source')
    f.zero(Cc-3*n**4*amplitude**6/16, 'fully coupled equal-parent new-shell source')
    f.zero(Ec*Cc-Vc**2/2, 'sharp constant attained by a genuinely 3D equal-parent flow')

    nu = s.symbols('nu', positive=True)
    ut = f.vadd(f.vscale(-nu*n*n, u), v)
    dnut, _ = derivative_source(u, ut)
    utt = f.vadd(f.vscale(nu, laplacian(ut)), dnut)
    f.exact(shell(utt, n, 5), c5,
            'the actual full viscous equation has exactly this second coefficient in shell 5')
    f.zero(2*inner(u, ut)+2*nu*n*n*E, 'actual initial energy decay')
    Z = n*n*E
    Zsecond = 2*f.energy(ut, 1)+2*inner(f.vscale(n*n, u), utt)
    f.zero(Zsecond-4*nu**2*n**4*Z-2*n*n*V2,
           'nonlinear enstrophy curvature is positive, not a depletion sign')
    return {'symbolic_real_parameters': 12,
            'initial_modes': mode_count(u), 'complete_first_source_modes': mode_count(v),
            'first_pressure_modes': len(pressure), 'complete_second_source_modes': mode_count(c),
            'second_pressure_modes': len(pressure_c), 'new_shell_modes': mode_count(c5),
            'new_shell_bound': 'E ||P5 DN(U)[N(U)]||2^2 >= ||N(U)||2^4/2',
            'constant': '1/2, attained by A(cos(ny),cos(nz),cos(nx))',
            'actual_viscous_transfer': 'P5 u(t)=t^2 C5/2+O(t^3), analytic local-PDE transfer',
            'enstrophy_second_derivative': '4nu^2 n^4 Z0 + 2n^2 ||N(U)||2^2',
            'global_history_payment': 'NOT established'}


def weighted_cauchy():
    B = s.symbols('B0:3', positive=True)
    X = s.symbols('X0:3', nonnegative=True)
    A = s.symbols('A0:3', nonnegative=True)
    gap = 2*sum(B)*sum(a*x for a, x in zip(A, X))-sum(X)**2
    certificate = sum(B)*sum(x*(2*a*b-x)/b for a, b, x in zip(A, B, X))
    certificate += sum((B[j]*X[i]-B[i]*X[j])**2/(B[i]*B[j])
                       for i in range(3) for j in range(i+1, 3))
    f.zero(gap-certificate, 'weighted Cauchy gap; zero masses follow by continuity')
    return 'nonnegative pair gaps and squares; no numerical sampling'


def coupled_interference():
    n = s.symbols('n', integer=True, positive=True)
    amplitude = s.symbols('amplitude', positive=True)
    u = f.vscale(amplitude, f.vadd(
        f.harmonic((0, n, 0), (1, 0, 0)),
        f.harmonic((0, 0, n), (0, 1, 0)),
        f.harmonic((n, 0, 0), (0, 0, 1)),
        f.harmonic((0, 3*n, 0), (-s.Rational(1, 2), 0, 0)),
        f.harmonic((0, 0, 3*n), (0, -s.Rational(1, 2), 0)),
        f.harmonic((3*n, 0, 0), (0, 0, -s.Rational(1, 2)))))
    f.physical(u)
    v, pressure = f.source(u)
    c, pressure_c = derivative_source(u, v)
    f.need(not any(shell(c, n, 5)),
           'shared third harmonics cancel every shell-5 second-return output')
    f.zero(f.energy(u)-15*amplitude**2/8, 'full interference-family energy')
    f.zero(f.energy(v)-195*n*n*amplitude**4/64,
           'nonzero complete quadratic source despite vanishing shell-5 return')
    f.zero(f.energy(shell(c, n, 45))-243*n**4*amplitude**6/1024,
           'higher branches remain; the cancellation is not all-frequency rigidity')
    nu = s.symbols('nu', positive=True)
    ut = f.vadd(f.vscale(nu, laplacian(u)), v)
    utt = f.vadd(f.vscale(nu, laplacian(ut)), derivative_source(u, ut)[0])
    for order, field in [(0, u), (1, ut), (2, utt)]:
        f.need(not any(shell(field, n, 5)),
               'the actual viscous Taylor coefficients vanish in shell 5 through order '+str(order))
    h = {1:s.Rational(1, 2), -1:s.Rational(1, 2),
         3:-s.Rational(1, 4), -3:-s.Rational(1, 4)}
    square = {}
    for k, a in h.items():
        for ell, b in h.items():
            square[k+ell] = square.get(k+ell, 0)+a*b
    f.need(f.clean({(k,):a for k, a in square.items()})
           =={(0,):s.Rational(5, 8), (4,):-s.Rational(1, 4),
              (-4,):-s.Rational(1, 4), (6,):s.Rational(1, 16),
              (-6,):s.Rational(1, 16)},
           'H squared has no second harmonic: the explicit cancellation mechanism')
    return {'initial_field': 'A(H(ny),H(nz),H(nx)), H(s)=cos(s)-cos(3s)/2',
            'original_energy': '15 A^2/8', 'first_source_squared_norm': '195 n^2 A^4/64',
            'initial_modes': mode_count(u), 'complete_first_source_modes': mode_count(v),
            'complete_second_source_modes': mode_count(c), 'second_pressure_modes': len(pressure_c),
            'initial_pressure_modes': len(pressure), 'shell5_second_source': 'identically zero',
            'shell45_squared_norm': '243 n^4 A^6/1024, strictly positive',
            'actual_viscous_scope': 'shell5 u(0), u_t(0), u_tt(0) all vanish, every nu>0',
            'refuted_claim': 'the fixed shell5 lower bound for arbitrary broader-support data',
            'not_refuted': 'the six-mode theorem, other output branches or finite full-datum history payment'}


def branching_without_uniform_viscous_fee():
    A, n, nu, E, Zint = s.symbols('A n nu E Zint', positive=True)
    # u(x,t)=A v(nx,An t), v_s+P(v.grad v)=epsilon Delta v.
    epsilon = nu*n/A
    loss = 2*nu*A*A*n*n*Zint/(A*n)
    f.zero(loss/(A*A*E)-2*epsilon*Zint/E,
           'one nonlinear episode can have a vanishing fraction of original energy loss')
    f.zero(s.limit(2*epsilon*Zint/E, A, s.oo),
           'no positive uniform fractional dissipation fee follows from the branch event')
    return {'rescaling': 'u(x,t)=A v(nx,An t), epsilon=nu n/A',
            'relative_energy_loss': '2epsilon integral_0^tau ||curl v||2^2 / ||U||2^2',
            'limit': '0 as A grows, on a common smooth local Euler/NS interval',
            'scope': 'analytic actual local histories; not a same-datum infinite-renewal construction'}


def main():
    print(json.dumps({'branching': arbitrary_polarizations(),
                      'inequality_certificate': weighted_cauchy(),
                      'coupled_interference': coupled_interference(),
                      'viscous_fee_test': branching_without_uniform_viscous_fee(),
                      'new_Lean_certification': False,
                      'unconditional_R3_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
