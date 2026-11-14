"""Complete NS production of a pressure-Hessian stretching reserve.

Exact full Fourier derivatives support the analytic local NS statements
in the accompanying README. No arbitrary-data payment or Lean theorem
is established here.
"""
import hashlib
import json
from pathlib import Path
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


def joint_growth():
    """Actual simultaneous growth rejects every nonnegative fixed weight."""
    a = s.symbols('a', real=True)
    nu, amplitude = s.symbols('nu amplitude', positive=True)
    U = si.field(1)
    N, _ = f.source(U)
    u = f.vadd(U, f.vscale(a, N))
    EP, p5, p4, Q = complete_balance(u, nu)
    q5, q4 = Q['pressure'], Q['diffusionW']
    expected = {
        'energy':3*(a*a+2)/4, 'enstrophy':3*(a*a+1)/2,
        'Q':3*(3*a**4-a*a+4)/16, 'EP':3*a*a*(a*a+12)/8,
        'Q_Euler':3*a*(5*a*a-4)/8, 'EP_Euler':3*a*(12-a*a)/4,
        'Q_viscous':-3*(12*a**4-3*a*a+8)/8,
        'EP_viscous':-3*a*a*(a*a+9),
    }
    actual = {'energy':f.energy(u), 'enstrophy':f.energy(u, 1),
              'Q':Q['Q'], 'EP':EP, 'Q_Euler':q5, 'EP_Euler':p5,
              'Q_viscous':q4, 'EP_viscous':p4}
    for name, value in actual.items():
        f.zero(value-expected[name], 'the complete phase polynomial: '+name)
    Nu, pressure = f.source(u)
    ut = f.vadd(Nu, f.vscale(nu, si.lap(u)))
    _, pressure_t = si.tangent(u, ut)
    P, Pt = hessian(pressure), hessian(pressure_t)
    hessian_rate = 2*sum(si.meanprod(P[i][j], Pt[i][j])
                         for i in range(3) for j in range(3))
    f.zero(hessian_rate-p5-nu*p4,
           'differentiating the full pressure Poisson solve independently gives the same rate')
    f.zero(2*si.inner(u, ut)+2*nu*expected['enstrophy'],
           'the entire physical kinetic energy decreases while higher derivatives can grow')
    input_modes = set().union(*(set(q) for q in u))
    source_modes = set().union(*(set(q) for q in Nu))
    f.need((0, 0, 0) not in input_modes, 'the prepared full datum has zero spatial mean')
    f.need(source_modes-input_modes,
           'actual generated modes outside the prepared support are never projected away')
    f.need(s.Matrix(list(input_modes)).rank() == 3,
           'the initial datum genuinely spans all three spatial coordinates')

    # For 1<=a<=2 the two inviscid productions are positive. Both complete
    # rates are positive for amplitude>17nu, by these exact factorizations.
    numerator = 17*a*(5*a*a-4)-(12*a**4-3*a*a+8)
    f.zero(numerator-(a-1)*(-12*a**3+73*a*a+76*a+8),
           'the uniform Q threshold has an explicit nonnegative remainder')
    f.zero((-12*a**3+73*a*a+76*a+8)
           -(49*a*a+76*a+8+12*a*a*(2-a)),
           'the Q remainder is positive throughout the whole interval')
    f.zero(13*(12-a*a)-4*a*(a*a+9)-(2-a)*(4*a*a+21*a+78),
           'the uniform pressure threshold is at most 13nu on the same interval')
    q_rate = amplitude**4*(amplitude*q5+nu*q4)
    p_rate = amplitude**4*(amplitude*p5+nu*p4)
    f.zero(q_rate.subs(a, 2)-amplitude**4*(12*amplitude-s.Rational(141, 2)*nu),
           'the explicit phase two retains its complete stretching-vector rate')
    f.zero(p_rate.subs(a, 2)-12*amplitude**4*(amplitude-13*nu),
           'the explicit phase two retains its complete pressure-Hessian rate')
    f.zero(q_rate.subs({a:2, amplitude:14*nu})
           -s.Rational(195, 2)*nu*(14*nu)**4,
           'the first positive-viscosity joint margin is strict')
    f.zero(p_rate.subs({a:2, amplitude:14*nu})-12*nu*(14*nu)**4,
           'the second positive-viscosity joint margin is strict')
    # One SAME full viscous datum makes the observation vector grow radially.
    # Euler's identity then tests every positive homogeneous two-stock
    # completion, even when it is not monotone in either coordinate.
    radial_a, radial_A, rho = s.Rational(4, 3), 3324*nu/5, 3668*nu/5
    radial = {a:radial_a, amplitude:radial_A}
    f.zero(q_rate.subs(radial)-rho*radial_A**4*Q['Q'].subs(a, radial_a),
           'the complete viscous Q rate has the positive prescribed radial factor')
    f.zero(p_rate.subs(radial)-rho*radial_A**4*EP.subs(a, radial_a),
           'the complete viscous pressure rate has exactly the SAME radial factor')
    direct_u = f.vscale(s.Rational(3324, 5),
                       f.vadd(U, f.vscale(radial_a, N)))
    direct_EP, direct_p5, direct_p4, direct_Q = complete_balance(direct_u, s.Integer(1))
    f.zero(direct_Q['Qprime']-s.Rational(3668, 5)*direct_Q['Q'],
           'an independently rescaled full NS field gives the same Q rate')
    f.zero(direct_p5+direct_p4-s.Rational(3668, 5)*direct_EP,
           'the independently rescaled full pressure solve gives the same pressure rate')
    direct_N, _ = f.source(direct_u)
    direct_ut = f.vadd(direct_N, si.lap(direct_u))
    f.zero(2*si.inner(direct_u, direct_ut)
           +s.Rational(25, 3)*s.Rational(3324, 5)**2,
           'the radial joint growth occurs while actual kinetic energy strictly decreases')
    return {'phase_polynomials':{name:str(s.factor(value)) for name,value in actual.items()},
            'uniform_family':'1<=a<=2, amplitude>17nu gives Q_prime>0 and EP_prime>0',
            'explicit_datum':'u0=14nu[U+2N(U)], U=(sin y,sin z,sin x)',
            'at_a_2':'Q=9A^4; EP=24A^4; Q_prime=A^4(12A-141nu/2); EP_prime=12A^4(A-13nu)',
            'kinetic_energy_at_a_2':'E=9A^2/2; E_prime=-15nu A^2',
            'radial_datum':'a=4/3, A=3324nu/5; Q=(79/36)A^4; EP=(248/27)A^4',
            'radial_actual_rates':'Q_prime=rho Q; EP_prime=rho EP; rho=3668nu/5>0',
            'radial_kinetic_energy':'E=(17/6)A^2; E_prime=-(25/3)nu A^2',
            'homogeneous_consequence':'for every fixed C1 positive F with F(kQ,kEP)=k^gamma F(Q,EP), gamma>0, dF/dt at this datum equals gamma*rho*F>0; its local crossing interval may depend on F',
            'full_mode_counts':{'initial':len(input_modes),'source':len(source_modes),
                                'new_source':len(source_modes-input_modes),
                                'pressure':len(pressure),'pressure_time':len(pressure_t)},
            'analytic_consequence':'one actual local interval with BOTH stocks increasing, independent of every nonnegative coefficient fixed from the original datum',
            'rejected':'an initial-value cap for every nonnegative original-data fixed weight Q+cEP, and for every positive differentiable homogeneous two-stock completion at the radial datum',
            'not_rejected':'an additional original-data allowance, energy-funded discount, nonhomogeneous or genuine history correction, renewed-growth control, or regularity',
            'scope':'prepared smooth periodic original data and actual local PDE transfer; no reached amplified departure, closed Fourier dynamics, whole-space construction, or Lean theorem'}


if __name__ == '__main__':
    nu = s.symbols('nu', positive=True)
    print(json.dumps({
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'reserve': 'Phi=integral |(grad u)curl u|^2+(1/6)integral |Hess p|_F^2',
        'cyclic_initial_returns': [cyclic_return(n, nu) for n in [1, 2]],
        'complete_phases': phases(nu),
        'joint_growth': joint_growth(),
        'actual_NS_transfer': 'u0=amplitude*(U+N(U)/4), amplitude>827nu/7; local smooth unforced NS has Phi(t)>Phi(0) for all sufficiently small positive t',
        'classification': 'analytic local PDE statements supported by complete exact Fourier derivatives, not a closed Fourier trajectory or Lean certificate',
        'rejected': 'automatic initial-value cap for this fixed pressure-Hessian completion',
        'not_rejected': 'a finite full-original-data signed history allowance or global regularity',
        'global_status': 'arbitrary-data history payment on R3 and T3 remains OPEN'
    }, indent=2, sort_keys=True))
