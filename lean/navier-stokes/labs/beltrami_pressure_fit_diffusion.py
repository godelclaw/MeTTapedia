"""Viscosity breaks a perfect pressure fit in actual periodic NS.

The exact rational differential identities below use a periodic analytic
oscillator, not a Fourier truncation. Periodicity, the weighted variance
argument and the transfer to local unforced NS are analytic in README.
No arbitrary-data history payment or new Lean theorem is established.
"""
from functools import lru_cache
import json
import sympy as s


F, G, P, Q = s.symbols('F G P Q', real=True)
m, nu = s.symbols('m nu', positive=True)
ell = s.sqrt(2*(1+m*m))


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def oscillator_square(z):
    return m-(1+m*m)*z*z+m*z**4


def oscillator_acceleration(z):
    return -(1+m*m)*z+2*m*z**3


def reduce(expr):
    """Reduce only by the two exact oscillator first integrals."""
    num, den = s.fraction(s.cancel(expr))
    need(not den.has(P, Q), 'no division by an oscillator derivative is used')
    poly = s.Poly(num, P, Q)
    result = sum(c*P**(i % 2)*Q**(j % 2)
                 *oscillator_square(F)**(i//2)*oscillator_square(G)**(j//2)
                 for (i, j), c in poly.terms())
    return s.cancel(result/den)


@lru_cache(maxsize=None)
def diff(expr, direction):
    if direction == 0:
        return reduce(P*s.diff(expr, F)+oscillator_acceleration(F)*s.diff(expr, P))
    if direction == 1:
        return reduce(Q*s.diff(expr, G)+oscillator_acceleration(G)*s.diff(expr, Q))
    need(direction == 2, 'there are exactly three physical coordinates')
    return s.S.Zero


def vector(v):
    return s.Matrix([reduce(a) for a in v])


def grad(a):
    return s.Matrix([diff(a, j) for j in range(3)])


def div(v):
    return reduce(sum(diff(v[j], j) for j in range(3)))


def curl(v):
    return vector([diff(v[2], 1)-diff(v[1], 2),
                   diff(v[0], 2)-diff(v[2], 0),
                   diff(v[1], 0)-diff(v[0], 1)])


def lap(a):
    return reduce(sum(diff(diff(a, j), j) for j in range(3)))


def dot(u, v):
    return reduce(u.dot(v))


def cross(u, v):
    return vector(u.cross(v))


def adv(u, v):
    return vector(sum((u[j]*v.applyfunc(lambda a: diff(a, j))
                       for j in range(3)), s.zeros(3, 1)))


def equal(a, b, message):
    if isinstance(a, s.MatrixBase):
        need(isinstance(b, s.MatrixBase) and a.shape == b.shape, message)
        need(all(reduce(x-y) == 0 for x, y in zip(a, b)), message)
    else:
        need(reduce(a-b) == 0, message)


def check():
    den = 1+F*F*G*G
    u = s.Matrix([4*F*Q/den, -4*P*G/den, 4*ell*F*G/den])
    beta = ell*(1-F*F*G*G)/den
    speed = dot(u, u)
    omega = curl(u)
    equal(s.diff(oscillator_square(F), F), 2*oscillator_acceleration(F),
          'the derivative rules preserve the oscillator first integral')
    equal(div(u), 0, 'the entire periodic initial velocity is divergence-free')
    equal(omega, beta*u, 'the nonconstant Beltrami factor retains all three components')
    equal(speed, 16*m*(F*F+G*G)/den, 'the complete squared speed is nonconstant')
    equal(u.subs({F: -F, P: -P}, simultaneous=True), -u,
          'the common half-period translation gives zero mean in every component')
    equal(adv(u, u), grad(speed)/2,
          'the complete initial canonical pressure gives zero Euler acceleration')

    lap_u = u.applyfunc(lap)
    equal(lap_u, -cross(grad(beta), u)-beta**2*u,
          'the Laplacian retains derivatives of the nonconstant factor')
    ut = nu*lap_u
    omega_t = nu*omega.applyfunc(lap)
    lamb_t = cross(ut, omega)+cross(u, omega_t)
    expected = vector(2*nu*sum((diff(beta, j)*cross(u, u.applyfunc(lambda a: diff(a, j)))
                                for j in range(3)), s.zeros(3, 1)))
    equal(lamb_t, expected, 'the entire actual viscous Lamb-vector tangent is retained')

    speed_t = 2*dot(u, ut)
    convection_t = adv(ut, u)+adv(u, ut)
    equal(convection_t, grad(speed_t)/2-lamb_t,
          'the complete differentiated convection has both physical terms')
    # -Delta p_t = div(convection_t), with the full canonical pressure.
    head_source = reduce(-div(convection_t)+lap(speed_t)/2)
    equal(head_source, div(lamb_t),
          'the actual pressure-Poisson tangent agrees with the full Bernoulli-head source')

    lap_speed = lap(speed)
    origin = {F: 0, G: 0, P: s.sqrt(m), Q: s.sqrt(m)}
    turn = {F: 0, G: s.sqrt(m), P: s.sqrt(m), Q: 0}
    equal(lap_speed.subs(origin), 64*m*m, 'the origin has nonzero speed Laplacian')
    equal(head_source.subs(origin), 0, 'the origin has zero head-source tangent')
    equal(lap_speed.subs(turn), 0, 'the informative turning point has zero speed Laplacian')
    equal(head_source.subs(turn), 256*nu*m**4*(1+m*m),
          'the same point has a strictly positive COMPLETE head-source tangent')
    equal(grad(speed).subs(turn), s.zeros(3, 1),
          'the critical speed point has no gradient to hide a nonlinear fit curvature')
    first, second = s.symbols('fit_first fit_second', real=True)
    fitted_source = first*lap_speed+second*dot(grad(speed), grad(speed))
    equal(fitted_source.subs(turn), 0,
          'every twice differentiable scalar speed fit has zero Laplacian at this point')
    # The same speed also has a regular preimage; this rules out a merely
    # nonsmooth scalar factorization by using its smooth local section.
    parameter = {m: s.Rational(3, 5)}
    regular = {**parameter, F: 1/s.sqrt(3), G: 1/s.sqrt(3),
               P: 4*s.sqrt(3)/15, Q: 4*s.sqrt(3)/15}
    equal((P**2-oscillator_square(F)).subs(regular), 0,
          'the regular same-level point satisfies the first oscillator identity')
    equal((Q**2-oscillator_square(G)).subs(regular), 0,
          'the regular same-level point satisfies the second oscillator identity')
    equal(speed.subs(regular), speed.subs(turn).subs(parameter),
          'critical and regular preimages have exactly the same positive speed')
    equal(grad(speed).subs(regular), s.Matrix([s.Rational(2304, 625)]*2+[0]),
          'the same critical speed value admits a smooth regular local section')
    equal(head_source.subs(turn).subs(parameter), 705024*nu/15625,
          'the nonlinear scalar-graph obstruction uses the complete pressure tangent')

    vertical = 128*ell*m*nu*F*G*P*Q*(F*F-G*G)/den**3
    equal(-convection_t[2], vertical,
          'the actual nonlinear vertical acceleration starts changing at the next order')
    point = {m: s.Rational(1, 2), F: s.Rational(1, 2), G: s.Rational(1, 4)}
    point[P] = s.sqrt(oscillator_square(F).subs(point))
    point[Q] = s.sqrt(oscillator_square(G).subs(point))
    value = s.simplify(vertical.subs(point))
    equal(value, 10752*s.sqrt(310)*nu/274625,
          'one exact point witnesses nonzero generated nonlinear feedback')

    swap = {F: G, G: F, P: Q, Q: P}
    flux = dot(u, grad(speed))
    equal(speed.subs(swap, simultaneous=True), speed, 'the initial speed is exchange-even')
    equal(speed_t.subs(swap, simultaneous=True), speed_t, 'the actual speed tangent is exchange-even')
    equal(head_source.subs(swap, simultaneous=True), head_source,
          'the complete head-source tangent is exchange-even')
    equal(flux.subs(swap, simultaneous=True), -flux, 'the actual pressure receiver is exchange-odd')
    need(s.simplify(flux.subs(point)) != 0, 'the exchange cancellation is not a zero pointwise receiver')

    return {
        'physical_parameter': '0<m<1; f=sqrt(m)sn(x,m), with modulus m; period L=4K(m)',
        'velocity': ['4f(x)f_prime(y)/d', '-4f_prime(x)f(y)/d', '4ell f(x)f(y)/d'],
        'd': '1+f(x)^2 f(y)^2', 'ell_squared': '2(1+m^2)',
        'initial_pressure': '-|u|^2/2+mean(|u|^2)/2, complete canonical pressure',
        'origin': {'lap_speed': '64m^2', 'lap_head_t': '0'},
        'turning_point': {'speed': '16m^2', 'lap_speed': '0',
                          'lap_head_t': '256nu m^4(1+m^2)>0'},
        'nonlinear_fit_obstruction': {
            'modulus': '3/5', 'common_speed': '144/25',
            'critical_grad_speed': [0, 0, 0], 'critical_lap_speed': '0',
            'critical_lap_head_t': '705024nu/15625',
            'regular_grad_speed': ['2304/625', '2304/625', '0'],
            'analytic_conclusion': 'arbitrary Borel speed-fit variance is bounded above and below by positive datum constants times nu^2 t^2 near zero',
            'scope': 'two regular chart argument; not proved by the finite differential checks alone'},
        'generated_vertical_source_t': str(value),
        'signed_quartic_pressure_work': 'G(0)=G_prime(0)=0 by exchange symmetry; no all-time symmetry is assumed',
        'actual_NS_conclusion': 'I(0)=I_prime(0)=0, I_second(0)>0; initial raw I0 and regression Gram determinant are positive',
        'variance_scope': 'actual smooth mean-zero periodic unforced NS, three components depending on two coordinates; not a claim about amplified generated Z',
        'classification': 'exact differential identities plus analytic periodicity, elliptic pressure and local PDE transfer; no new Lean proof',
        'global_status': 'the arbitrary-data original-history payment remains OPEN'
    }


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
