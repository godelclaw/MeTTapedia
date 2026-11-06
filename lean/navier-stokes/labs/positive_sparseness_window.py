"""Exact scalar checks for positive bandlimited sparseness windows.

The analytic window, distributional pairing and NS application are proved
in README.md. These checks do not certify Fourier analysis, a PDE solution,
the critical-scale supply, or arbitrary-data regularity.
The consumer is the a priori hierarchy of Grujic--Xu, arXiv:1911.00974v6.
"""
import json
from fractions import Fraction

import sympy as s


def zero(left, right, label):
    if s.simplify(left-right) != 0:
        raise ArithmeticError(label)


def positive(value, label):
    if not value > 0:
        raise ArithmeticError(label)


z = s.symbols('z', positive=True)
eta, eps = z/24, z/8
margin = (1+z/2)*(1-eps)-(1+eta)**3
zero(margin, z*(s.Rational(1, 4)-13*z/192-z**2/13824),
     'mass polynomial')
mass_remainder = s.Rational(1, 4)-s.Rational(13, 192)-s.Rational(1, 13824)
zero(mass_remainder, s.Rational(2519, 13824), 'uniform mass margin')
positive(mass_remainder, 'mass margin sign')

# sqrt(3)<=2 and pi>=3 in the three-coordinate tail union bound.
tail_coeff = s.Rational(144*2, 1024*3)
zero(tail_coeff, s.Rational(3, 32), 'kernel tail coefficient')
positive(s.Rational(1, 8)-tail_coeff, 'tail below epsilon')

# Young's inequality, pi<=4, 0<z<1: ||phi||_2^2 is below this.
l2_square_upper = s.Rational(16, 3)*s.Rational(25, 24)**3*s.Rational(8, 7)**2
positive(9-l2_square_upper, 'L2 window bound')

# For T in [N,N+1], the triangular Fourier coefficients are a convex
# combination of the N and N+1 Fejer kernels. No sampled sign check.
N, t, n = s.symbols('N t n', positive=True)
T = N+t
w = N*(N+1-T)/T
one_minus_w = (N+1)*(T-N)/T
zero(w+one_minus_w, 1, 'Fejer weights sum')
zero(w*(1-n/N)+one_minus_w*(1-n/(N+1)), 1-n/T,
     'interior triangular coefficients')
zero(one_minus_w/(N+1), 1-N/T, 'outer triangular coefficient')
fixtures = 0
for order in (1, 2, 3, 8, 31):
    # Autocorrelation of sum_(j=0)^(N-1) exp(i*j*x), divided by N,
    # has exactly the Fejer coefficients; its square modulus is positive.
    for mode in range(-order-1, order+2):
        pairs = sum(a-b == mode for a in range(order) for b in range(order))
        if Fraction(pairs, order) != max(Fraction(0), 1-Fraction(abs(mode), order)):
            raise ArithmeticError('Fejer square-modulus coefficients')
    for fraction in (Fraction(0), Fraction(1, 7), Fraction(1, 2), Fraction(1)):
        bandwidth = order+fraction
        left = order*(order+1-bandwidth)/bandwidth
        right = (order+1)*(bandwidth-order)/bandwidth
        if left < 0 or right < 0 or left+right != 1:
            raise ArithmeticError('nonnegative Fejer weights')
        for mode in range(-order-2, order+3):
            target = max(Fraction(0), 1-abs(mode)/bandwidth)
            a = max(Fraction(0), 1-Fraction(abs(mode), order))
            b = max(Fraction(0), 1-Fraction(abs(mode), order+1))
            if target != left*a+right*b:
                raise ArithmeticError('finite Fejer coefficient fixture')
            fixtures += 1

# General radius algebra: q=k+3/2 and r^q=2 E B^k/(z M).
k = s.symbols('k', nonnegative=True)
E, B, M = s.symbols('E B M', positive=True)
q = k+s.Rational(3, 2)
zero(1/q, 2/(2*k+3), 'a priori exponent')
zero((1/q)/s.Rational(2, 3)+k/q, 1, 'convex size exponents')
zero(2*z*M*(2*E*B**k/(z*M))-3*E*B**k, E*B**k,
     'strict nonsparseness contradiction')

# The critical exponent gap persists at every finite order.
gap = 1/(k+1)-1/q
zero(gap, 1/((k+1)*(2*k+3)), 'remaining exponent gap')
zero((k+1)*gap, 1/(2*k+3), 'normalized radius gap')
zero((2*k+3)**2/(2*k+3), 2*k+3, 'concentration diagonal')

# Curl uses two velocity components and one additional spatial derivative.
q_curl = k+s.Rational(5, 2)
zero((1/q_curl)/s.Rational(2, 3)+(k+1)/q_curl, 1,
     'uniform curl size exponents')
positive(2*3-3*s.Rational(3, 2), 'curl pairing margin using sqrt(2)<=3/2')
zero(1/(k+2)-1/q_curl, 1/((k+2)*(2*k+5)), 'curl critical gap')

print(json.dumps({
    'mass_margin_lower_coefficient': str(mass_remainder),
    'tail_coefficient_upper': str(tail_coeff),
    'window_L2_squared_upper': str(l2_square_upper),
    'Fejer_coefficient_fixtures': fixtures,
    'bandwidth': '2048/zeta^2',
    'uniform_size_constant': 'max(B,(2*E/zeta)^(2/3))',
    'a_priori_radius': '(2*E*B^k/(zeta*M))^(1/(k+3/2))',
    'curl_a_priori_radius': '(3*E*B^(k+1)/(zeta*M))^(1/(k+5/2))',
    'critical_scale_supply': 'OPEN',
    'PDE_and_Fourier_analysis': 'analytic, not certified by this checker',
}, indent=2, sort_keys=True))
