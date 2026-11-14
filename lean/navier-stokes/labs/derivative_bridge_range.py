"""An upper derivative bridge does not provide its omitted lower levels.

Exact Gaussian jets, radical enclosures and exponent arithmetic support
the analytic whole-space NS construction. The full Fourier local-existence
and evolution argument is not certified by this finite checker.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
import json
import sympy as s


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def reciprocal_sqrt(n, denominator=10**15):
    low = Q(isqrt(denominator**2//n), denominator)
    high = low+Q(1, denominator)
    need(n*low*low <= 1 < n*high*high, 'the radical enclosure is exact')
    return low, high


def exponent_test():
    k, ell = 17, 3
    b = reciprocal_sqrt(k+1)
    rows = []
    for q in range(2*ell, k):
        a = reciprocal_sqrt(q+1)
        gap_low = 13*(Q(1, q+1)-Q(1, k+1))-6*(a[1]-b[0])
        need(gap_low > Q(1, 1000), 'every supplied upper bridge has a strict power margin')
        rows.append({'q': q, 'bridge_exponent_lower': str(gap_low)})
    missing_upper = Q(23, 18)-3+6*b[1]
    need(missing_upper < -Q(1, 4), 'the omitted lower bridge has a decaying right side')
    need(2*factorial(k) < k**(k+1), 'the upper-level norm has its uniform root lower factor')
    need(factorial(k)**2 > 40**(k+1), 'the amplitude admissibility has an exact margin')
    need(371 > factorial(ell)*2**(ell+1), 'the actual lower-level normalized norm exceeds two')
    need(Q(10000, 1000) > 6 and 2**6 > 2*k,
         'the single original frequency parameter pays every upper-bridge constant')
    return {'ell': ell, 'k': k, 'alpha': '1/2', 'beta': '1',
            'frequency': 'N=L^2', 'time_weight': 'tau=L^-6',
            'minimum_log2_L': 10000, 'upper_range': rows,
            'missing_q3_exponent_upper': str(missing_upper),
            'given_bridge': 'q=6,...,17; q=17 is equality',
            'failed_extension': 'q=3 with the same weights, even up to a universal constant'}


def gaussian_constants():
    polynomial = [1]
    bounds = []
    for n in range(23):
        bounds.append(sum(abs(c)*(a**a if a else 1)
                          for a, c in enumerate(polynomial)))
        following = [0]*(len(polynomial)+1)
        for a, c in enumerate(polynomial):
            if a:
                following[a-1] += a*c
            following[a+1] -= 2*c
        polynomial = following
    products = max(bounds[i]*bounds[j]*bounds[k]
                   for i in range(23) for j in range(23-i) for k in range(23-i-j))
    spatial_bound = 64*2**23*products
    need(spatial_bound < 2**1000, 'all Gaussian product and amplitude constants fit the stated cap')
    # For Gaussian frequency coordinates of variance two,
    # E xi^(2m)=(2m)!/m!, and |xi|^m<=1+|xi|^(2m).
    moments = [64*4**(m+2)*(1+factorial(2*(m+1))//factorial(m+1))
               for m in range(22)]
    need(max(moments) < 2**1000, 'all initial Fourier moment constants fit the stated cap')
    partial = sum((Q(1, factorial(j)) for j in range(7)), Q(0))
    tail = Q(1, factorial(7))/(1-Q(1, 8))
    need(Q(5, 2) < partial < partial+tail < Q(11, 4), 'the exponential bounds are certified by its series')
    need(124**2 > Q(73, 2)**2*11, 'the low velocity stays above 36 after the time error')
    need(Q(62**2*2, 5) < Q(79, 2)**2, 'the low velocity and errors stay below 40')
    return {'spatial_constant_bits': spatial_bound.bit_length(),
            'Fourier_moment_constant_bits': max(moments).bit_length(),
            'common_cap': '2^1000', 'exponential_interval': ['5/2', '11/4'],
            'actual_amplitude_interval': ['36', '40'],
            'initial_high_derivative_power': 'L^(2q-11)',
            'initial_C5_and_H5_error': 'O(L^-1)'}


def local_fourier_constants():
    cap, initial = Q(512), Q(256)
    sqrt_time = Q(1, 2**13)
    need(2*sqrt_time*cap**2 < initial, 'the complete mild map stays in its original ball')
    need(4*cap*sqrt_time == Q(1, 4), 'the complete mild map is a contraction')
    log2_L = 10000
    need(-6*log2_L < -26, 'the actual test window lies in the uniform local solution')
    for m in range(22):
        rate_power = 2*m+1+18
        need(rate_power-6*log2_L < -1, 'the full high Fourier moments grow by less than two')
    need(1001-log2_L < -2, 'all fixed lower-mode derivative errors are small')
    need(2000-2*log2_L < -2, 'the evolving high-derivative relative error is small')
    need(2000-6*log2_L < -2, 'the low amplitude and third-derivative time errors are small')
    need(4000-log2_L < 0, 'the middle interaction persists under the C5 error')
    return {'viscosity': '1', 'uniform_local_time': '2^-26',
            'initial_W0_cap': str(initial), 'solution_W0_cap': str(cap),
            'weight': 'W_m=integral |xi|^m |uhat(xi)| dxi, homogeneous',
            'retained_diffusion': 'W_(m+2)/2',
            'high_derivative_actual_time_error': 'at most 2^2000 L^-2 times L^(2q-11)',
            'actual_unforced_interval': '[0,L^-6]',
            'PDE_proof_status': 'analytic self-review, not certified by finite constants'}


def physical_jets():
    x, y, z, N, amplitude = s.symbols('x y z N amplitude', real=True)
    variables = (x, y, z)
    chi = s.exp(-x*x-y*y-z*z)
    U = s.Matrix([-62*y*chi, 62*(x-z)*chi, 62*y*chi])
    high = amplitude*s.Matrix([-s.diff(chi, z)*s.sin(N*x), 0,
                               s.diff(chi, x)*s.sin(N*x)+N*chi*s.cos(N*x)])
    for field in (U, high):
        need(s.simplify(sum(s.diff(field[j], variables[j]) for j in range(3))) == 0,
             'both full initial fields are solenoidal')
    V = U.diff(x, 3)
    origin = {x: 0, y: 0, z: 0}
    value = V.subs(origin)
    need(value[1] == -372, 'the lower interacting derivative is fixed and nonzero')
    derivative = s.Matrix(3, 3, lambda i, j: s.diff(V[i], variables[j]).subs(origin))
    dadv = s.Matrix(3, 3, lambda i, j: sum(
        derivative[a, j]*derivative[i, a]
        +value[a]*s.diff(V[i], variables[a], variables[j]).subs(origin)
        for a in range(3)))
    curled = s.Matrix([dadv[2, 1]-dadv[1, 2], dadv[0, 2]-dadv[2, 0],
                       dadv[1, 0]-dadv[0, 1]])
    need(list(curled) == [0, 276768, 0], 'the actual middle source cannot be a pressure gradient')
    need(comb(6, 3) == 20, 'the nonlinear derivative expansion retains the middle interaction')
    return {'original_data': '31 curl(chi(e1+e3))+L^-13 curl(chi sin(L^2 x1)e2)',
            'chi': 'exp(-|x|^2)', 'third_derivative_low_component_at_origin': '-372',
            'middle_source_curl_at_origin': list(map(str, curled)),
            'Leibniz_middle_coefficient': 20,
            'source_scope': 'a retained NS derivative interaction; no sign claimed for the full sum'}


def main():
    print(json.dumps({'exponents': exponent_test(), 'gaussian_bounds': gaussian_constants(),
                      'actual_local_estimate_constants': local_fourier_constants(),
                      'physical_jets': physical_jets(),
                      'refuted_claim': 'upper-range derivative bridges imply the omitted lower bridge',
                      'full_conditional_paper_disproved': False,
                      'actual_NS_interval_proof': 'analytic, not a finite-dimensional model or new Lean',
                      'global_original_data_payment': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
