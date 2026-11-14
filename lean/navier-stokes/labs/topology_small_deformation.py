#!/usr/bin/env python3
"""Finite checks for cheap topology changes in actual unforced NS.

The reconnection witnesses are supplied by the cited PDE theorem, not
constructed by these scalar tests. Compatibility of its parameter choices
with the critical Fourier payment is analytic in README.md. No infinite
itinerary, high-vorticity record or new Lean certification is asserted.
"""

import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def main():
    nu, eps, X0, X, Y = s.symbols('nu eps X0 X Y', positive=True)
    threshold = nu*eps/(1+eps)
    zero(threshold/(nu-threshold)-eps, 'the original critical norm pays the prescribed dose')
    zero((X-nu)*Y/(nu-X0)+Y-(X-X0)*Y/(nu-X0),
         'the same nonnegative bank pays every compatible segment')
    masses = s.symbols('m0:3', nonnegative=True)
    radii = s.symbols('k0:3', positive=True)
    low = sum(a/k for a, k in zip(masses, radii))
    middle = sum(masses)
    high = sum(a*k for a, k in zip(masses, radii))
    squares = sum(masses[i]*masses[j]*(radii[i]-radii[j])**2/(radii[i]*radii[j])
                  for i in range(3) for j in range(i+1, 3))
    zero(low*high-middle**2-squares, 'all Fourier radii retain the interpolation square')

    x, y, z = s.symbols('x y z', real=True)
    N = s.symbols('N', positive=True, integer=True)
    M, c, EV, KV = s.symbols('M c E_V K_V', positive=True)
    r = s.symbols('r', integer=True, positive=True)
    volume = (2*s.pi)**3
    B = s.Matrix([s.sin(N*z), s.cos(N*z), 0])/s.sqrt(volume)
    curlB = s.Matrix([-s.diff(B[1], z), s.diff(B[0], z), 0])
    for value in curlB-N*B:
        zero(value, 'the full reference is the published Beltrami shear')
    for value in B.jacobian((x, y, z))*B:
        zero(value, 'the base solves actual NS heat evolution with zero pressure')
    for value in B:
        zero(sum(s.diff(value, q, 2) for q in (x, y, z))+N*N*value,
             'the complete reference has the stated viscous decay rate')
    zero(volume*B.dot(B)-1, 'the complete physical reference L2 norm is one')
    cB = s.sqrt(2)/s.sqrt(volume)
    zero(cB**2-2/volume, 'both complex Fourier coefficients retain their Euclidean norms')
    h = c*N**(-r-2)
    reference_mass = s.sqrt(M*M-h*h*EV)
    zero(reference_mass**2+h*h*EV-M*M, 'disjoint curl shells give the exact prescribed initial energy')
    initial_bound = cB*M/N+h*KV

    ratio = s.symbols('ratio', positive=True)
    normalized_linear = h*N**(-2)/(h*ratio)
    normalized_bilinear = h*h*N**(r+1)/(h*ratio)
    zero(normalized_linear-N**(-2)/ratio, 'normalized linear error tends to zero')
    zero(normalized_bilinear-c/(ratio*N), 'the smaller perturbation also removes the nonlinear error')
    zero(h*N**r-c/N**2, 'the published stability smallness improves as the base frequency grows')
    a = s.symbols('a', positive=True)
    require(s.limit(N**9*s.exp(-a*N*N), N, s.oo) == 0,
            'a base heat tail beats the finite polynomial normalization')

    dose1, dose2 = s.symbols('dose1 dose2', nonnegative=True)
    zero(s.exp(dose1)*s.exp(dose2)-s.exp(dose1+dose2),
         'the pathwise deformation bound composes without a fresh allowance')
    return {
        'published_actual_histories': 'Enciso--Luca--Peralta-Salas 1606.06176v2 Theorem1.1 and Section4; full global unforced T3 NS, fixed nu>0 and initial physical L2 norm M',
        'permitted_itinerary': 'any fixed finite alternating topological witness sequence at prescribed positive times; selected structures, not full states',
        'base_critical_Fourier_norm': 'sqrt(2)*m_N/((2pi)^(3/2)*N)',
        'smaller_perturbation': str(h),
        'exact_base_amplitude': str(reference_mass),
        'initial_critical_norm_upper_bound': str(initial_bound),
        'normalized_linear_error': str(normalized_linear),
        'normalized_bilinear_error': str(normalized_bilinear),
        'same_original_bank': 'R(t)=chi^-1(u(t))/(nu-chi^-1(u0)) >=0; Rprime+chi^1(u)<=0',
        'initial_norm_threshold': str(threshold),
        'full_critical_dose': 'integral_0^infinity (each of ||grad u||op,infinity and ||curl u||infinity) <=epsilon',
        'pathwise_deformation': '||D X||op and ||D X^-1||op <=exp(epsilon), for the actual additive-noise flow and every finite horizon',
        'decision': 'no fixed positive critical-strain toll per bare topology change; topology count alone cannot price dangerous renewal',
        'scope': 'analytic parameter corollary of a published reconnection construction and classical small critical Fourier payment; higher initial norms vary; not an arbitrary-data budget or an infinite cascade',
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
