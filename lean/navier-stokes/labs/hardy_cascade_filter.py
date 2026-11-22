"""Finite controls for an analytic Hardy-space audit of local cascades.

The endpoint Hardy estimate, Fourier Bessel bound and PDE interpretation
are analytic. The published model blow-up theorem is an external input.
The finite flux control below is not that blow-up model or an NS solution.
"""
from fractions import Fraction
import json
import sympy as s


def need(condition, message):
    if not bool(condition):
        raise ArithmeticError(message)


def verify():
    checks = []

    def zero(name, expression):
        need(s.simplify(s.expand(expression)) == 0, name)
        checks.append(name)

    def yes(name, condition):
        need(condition, name)
        checks.append(name)

    dimension = s.symbols('dimension', positive=True)
    coefficient_exponent = 1+dimension/2
    curl_hardy_exponent = 1-dimension/2
    zero('cascade coefficient plus curl Hardy scaling',
         coefficient_exponent+curl_hardy_exponent-2)
    zero('three-dimensional coefficient', coefficient_exponent.subs(dimension, 3)-s.Rational(5, 2))
    zero('three-dimensional curl Hardy exponent', curl_hardy_exponent.subs(dimension, 3)+s.Rational(1, 2))
    zero('too-fast coefficient leaves a half-power',
         3+curl_hardy_exponent.subs(dimension, 3)-2-s.Rational(1, 2))

    ratio = Fraction(17, 16)
    alpha, beta = Fraction(7, 8), Fraction(9, 8)
    yes('five scale steps exceed annulus ratio', ratio**5 > beta/alpha)
    yes('four scale steps fit annulus ratio', ratio**4 < beta/alpha)
    shells = [(alpha*ratio**n, beta*ratio**n) for n in range(-12, 13)]
    endpoints = sorted({v for pair in shells for v in pair})
    samples = endpoints + [(a+b)/2 for a, b in zip(endpoints, endpoints[1:])]
    max_overlap = max(sum(lo <= point <= hi for lo, hi in shells) for point in samples)
    yes('exact finite annulus overlap control', max_overlap == 5)

    a = s.symbols('a0:5', nonnegative=True)
    b = s.symbols('b0:5', nonnegative=True)
    r = s.symbols('r', positive=True)
    weights = [r**(2*n) for n in range(-2, 3)]
    weighted_a = sum(w*x*x for w, x in zip(weights, a))
    weighted_b = sum(w*x*x for w, x in zip(weights, b))
    weighted_ab = sum(w*x*y for w, x, y in zip(weights, a, b))
    squares = sum(weights[i]*weights[j]*(a[i]*b[j]-a[j]*b[i])**2
                  for i in range(5) for j in range(i+1, 5))
    zero('weighted Cauchy gap is a sum of squares', weighted_a*weighted_b-weighted_ab**2-squares)
    zero('weighted Cauchy equality control',
         (weighted_a*weighted_b-weighted_ab**2).subs(dict(zip(b, a))))

    # This finite nearest-neighbour flux only checks energy cancellation.
    q = s.symbols('q', positive=True)
    c = s.symbols('c0:5', real=True)
    inflow = [s.Integer(0)] + [q**(5*(n-1))*c[n-1]**2 for n in range(1, 5)]
    outflow = [q**(5*n)*c[n]*c[n+1] for n in range(4)] + [s.Integer(0)]
    flux = [a-b for a, b in zip(inflow, outflow)]
    zero('finite flux energy cancellation', sum(x*y for x, y in zip(c, flux)))
    bad_flux = flux.copy()
    bad_flux[1] -= inflow[1]
    yes('dropping the receiving flux breaks energy cancellation',
        s.expand(sum(x*y for x, y in zip(c, bad_flux))) != 0)

    x, y, z = s.symbols('x y z', real=True)
    n = s.symbols('n', positive=True)
    coordinates = (x, y, z)

    def curl(vector):
        return s.Matrix([s.diff(vector[2], y)-s.diff(vector[1], z),
                         s.diff(vector[0], z)-s.diff(vector[2], x),
                         s.diff(vector[1], x)-s.diff(vector[0], y)])

    psi = s.Function('psi')(*coordinates)
    carrier = curl(s.Matrix([0, 0, psi*s.cos(n*x)/n**2]))
    zero('compact carrier divergence', sum(s.diff(carrier[i], coordinates[i]) for i in range(3)))
    plateau = {psi: 1, **{d: 0 for entry in carrier for d in entry.atoms(s.Derivative)}}
    velocity = s.Matrix([1, 0, 0])+carrier.subs(plateau)
    for i, expected in enumerate((1, s.sin(n*x)/n, 0)):
        zero(f'plateau velocity {i}', velocity[i]-expected)
    omega = curl(velocity)
    gradient = velocity.jacobian(coordinates)
    stretching = gradient*omega
    transport = omega.jacobian(coordinates)*velocity
    source = -curl(gradient*velocity)
    zero('plateau exact vorticity', omega[2]-s.cos(n*x))
    for i in range(3):
        zero(f'plateau has no stretching {i}', stretching[i])
        zero(f'whole curl source retains transport {i}', source[i]-(stretching-transport)[i])
    zero('ordinary curl source grows with frequency', source[2]-n*s.sin(n*x))
    ell = s.symbols('ell', positive=True)
    primitive = x/2-s.sin(2*n*x)/(4*n)
    zero('sine-square integral primitive', s.diff(primitive, x)-s.sin(n*x)**2)
    zero('compact-cube lower bound at minimum frequency',
         (ell/2-1/(2*n)).subs(n, 2/ell)-ell/4)

    return {
        'checks': len(checks), 'passed': checks,
        'test_shell_ratio': str(ratio), 'finite_overlap': max_overlap,
        'analytic_claim': 'annular local cascades with 0<epsilon<1/4 have ||curl C(u,v)||_(real H1) <= K_C ||grad u||2 ||grad v||2',
        'external_input': 'Tao arXiv:1402.0290v3, Definition 3.1, Theorems 3.2 and 3.3',
        'not_certified_by_this_script': [
            'Hardy completeness, Fourier Bessel bound and PDE energy integration',
            'Tao model blow-up or ordinary NS regularity',
            'a time-integrated ordinary-NS curl-source counterexample'],
    }


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
