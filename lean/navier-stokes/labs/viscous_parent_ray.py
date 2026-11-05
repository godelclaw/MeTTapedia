"""Exact viscous wave identities and a fixed-frequency-schedule comparison.

General non-affine ray equations are principal geometric optics, not a
closed Navier--Stokes evolution. The exact affine benchmark has infinite
whole-space energy and is not a periodic datum on the ordinary torus.
No arbitrary-data regularity or full nonlinear packet exclusion is proved.
"""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import hashlib
import json

import sympy as s


def need(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def zero(value, label):
    entries = list(value) if isinstance(value, s.MatrixBase) else [value]
    need(all(s.cancel(s.expand(v)) == 0 for v in entries), label)


def vector_identities():
    entries = s.symbols('a b c d e f g h')
    a, b, c, d, e, f, g, h = entries
    M = s.Matrix([[a, b, c], [d, e, f], [g, h, -a-e]])
    m = s.Matrix(s.symbols('m1:4'))
    v = s.Matrix(s.symbols('v1:4'))
    damp = s.symbols('damp', nonnegative=True)
    omega = s.Matrix([M[2, 1]-M[1, 2], M[0, 2]-M[2, 0], M[1, 0]-M[0, 1]])
    mp = -M.T*m
    vp = -M*v+2*m*(m.dot(M*v))/m.dot(m)-damp*v
    zero(mp.dot(v)+m.dot(vp)+damp*m.dot(v),
         'the complete pressure term preserves initial transversality')
    wave_curl = m.cross(v)
    curl_rate = mp.cross(v)+m.cross(vp)
    expected = (M*wave_curl+(m.dot(omega))*v-(m.dot(v))*omega
                -damp*wave_curl)
    zero(curl_rate-expected, 'the wave-curl equation retains background-vorticity tilting')
    S = (M+M.T)/2
    zero(wave_curl.dot(curl_rate)-wave_curl.dot(S*wave_curl)
         +damp*wave_curl.dot(wave_curl)+m.dot(v)*wave_curl.dot(omega),
         'the signed gradient energy law is exact before restricting to m dot v zero')
    # The tilting term is perpendicular to wave_curl, but cannot be erased
    # from its direction equation. A rotating background exposes this.
    rotation = s.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]])
    mm, vv = s.Matrix([1, 0, 0]), s.Matrix([0, 1, 0])
    actual = (-rotation.T*mm).cross(vv)+mm.cross(-rotation*vv)
    need(actual != rotation*mm.cross(vv),
         'ordinary Cauchy transport alone is not this wave-curl equation')
    return {'pressure_projection': '2 m (m dot Mv)/|m|^2',
            'wave_curl': 'b=m cross v',
            'transverse_curl_equation': 'bprime=M b+(m dot omega_parent)v-damp b',
            'gradient_log_rate': 'bhat dot S bhat - nu kappa^2 |m|^2',
            'tilting_term_required': True}


def affine_benchmark():
    t, x, y, z = s.symbols('t x y z', real=True)
    shear, nu, kappa = s.symbols('shear nu kappa', positive=True)
    eta, zeta = s.symbols('eta zeta', real=True)
    M = s.Matrix([[0, shear, 0], [0, 0, 0], [0, 0, 0]])
    m = s.Matrix([1, -shear*t, 0])
    age = nu*kappa**2*(t+shear**2*t**3/3)
    attenuation = s.exp(-age)
    v = attenuation*s.Matrix([eta*shear*t/(1+shear**2*t**2),
                               eta/(1+shear**2*t**2), zeta])
    damp = nu*kappa**2*m.dot(m)
    zero(s.diff(m, t)+M.T*m, 'the exact shear normal changes with time')
    zero(m.dot(v), 'both polarizations are transverse')
    zero(s.diff(v, t)+M*v-2*m*m.dot(M*v)/m.dot(m)+damp*v,
         'the complete viscous ray has its explicit solution')
    phase = kappa*(x-shear*t*y)
    velocity = s.Matrix([shear*y, 0, 0])+v*s.sin(phase)
    pressure = 2*shear*eta*attenuation*s.cos(phase)/(kappa*(1+shear**2*t**2)**2)
    coords = (x, y, z)
    zero(sum(s.diff(velocity[j], coords[j]) for j in range(3)),
         'the full affine-wave velocity is incompressible')
    residual = []
    for i in range(3):
        adv = sum(velocity[j]*s.diff(velocity[i], coords[j]) for j in range(3))
        lap = sum(s.diff(velocity[i], q, 2) for q in coords)
        residual.append(s.diff(velocity[i], t)+adv+s.diff(pressure, coords[i])-nu*lap)
    zero(s.Matrix(residual), 'the full nonlinear positive-viscosity NS residual vanishes')
    need(pressure != 0, 'the benchmark retains a nontrivial physical pressure expression')
    b = m.cross(v)
    zero(b-attenuation*s.Matrix([-zeta*shear*t, -zeta, eta]),
         'the transported wave curl keeps its changing direction')
    shape = eta**2+zeta**2*(1+shear**2*t**2)
    bracket = zeta**2*shear**2*t-nu*kappa**2*(1+shear**2*t**2)*shape
    zero(s.diff(b.dot(b), t)/2-attenuation**2*bracket,
         'the complete directional growth and integrated damping agree')
    fixture = {t: 1, shear: 1, kappa: 1, eta: 1, zeta: 1}
    weak = bracket.subs(fixture).subs(nu, s.Rational(1, 100))
    strong = bracket.subs(fixture).subs(nu, 1)
    need(weak == s.Rational(47, 50) and strong == -5,
         'positive viscosity permits a burst; the strong-damping hypothesis is essential')
    return {'velocity': '(shear y,0,0)+v(t) sin(kappa(x-shear t y))',
            'integrated_viscous_age': 'nu kappa^2 (t+shear^2 t^3/3)',
            'pressure_retained': True,
            'nonlinear_NS_residual': 0,
            'gradient_energy_bracket_at_nu_1_over_100': str(weak),
            'gradient_energy_bracket_at_nu_1': str(strong),
            'scope': 'exact affine NS benchmark; infinite R3 energy, not ordinary periodic data',
            'not_claimed': 'an admissible finite-energy coupled-parent history'}


def source_and_seams():
    t, r, gamma, source, initial = s.symbols('t r gamma source initial', positive=True)
    value = lambda time, seed: s.exp(-gamma*time)*seed+source*(1-s.exp(-gamma*time))/gamma
    bound = value(t, initial)
    zero(s.diff(bound, t)+gamma*bound-source, 'the inhomogeneous damping comparison retains all input')
    zero(value(r, value(t, initial))-value(t+r, initial),
         'compatible seams retain the existing amplitude and source expenditure')
    c, nu, kappa, m2 = s.symbols('c nu kappa m2', positive=True)
    zero(nu*(c*kappa)**2*m2/c**2-nu*kappa**2*m2,
         'renormalizing the normal carries the reciprocal frequency change')
    return {'comparison': '|b(t)|<=exp(-gamma(t-s))|b(s)|+int_s^t exp(-gamma(t-r))|m cross f(r)|dr',
            'uniform_source_ceiling': '|b(t)|<=exp(-gamma t)|b0|+source(1-exp(-gamma t))/gamma',
            'missing_physical_input': 'f must be derived and paid from the same full fluid; it is not independent external forcing'}


def stage_arithmetic():
    # The analytic comparison in README, not these samples, proves the
    # assertion for every sufficiently large stage and each fixed exponent.
    z = s.symbols('z', nonnegative=True)
    polynomial = s.Poly(s.expand((z+3)**4-2*(z+4)**2), z)
    need(all(v > 0 for v in polynomial.all_coeffs()),
         'x_(j-1)/j^2 grows at least geometrically from j>=3')
    j, b = s.symbols('j b', positive=True)
    lower = 2/j**2-32*b/j**4-128/j**7
    zero(lower*j**7-(2*j**5-32*b*j**3-128),
         'the fixed-exponent lower bound keeps every negative term')
    zero(lower.subs(b, j*j/64)-s.Rational(11, 8)/j**2
         -128*(j**5/1024-1)/j**7,
         'j>=4 and j^2>=64b give the stated positive exponent margin')
    samples = []
    for jj, bb in ((144, 160), (256, 160), (400, 1000)):
        root = isqrt(jj)
        need(root*root == jj and jj*jj >= 64*bb, 'exact stage samples meet all hypotheses')
        coefficient = (Fraction(2, jj*jj)+Fraction(2, root**7)
                       -Fraction(2*bb, (jj-1)**4)-Fraction(1, (jj-1)**7))
        need(coefficient > Fraction(1, jj*jj), 'the sampled exponent exceeds the analytic lower bound')
        samples.append({'j': jj, 'fixed_map_exponent': bb, 'coefficient': str(coefficient)})
    return {'schedule': ['log k_j=x_(j-1)/j^2', 'log ell_j^-1=x_(j-1)/j^(7/2)',
                         'log k_(j-1)=x_(j-1)/(j-1)^4', 'log h_(j-1)=x_(j-1)/(j-1)^7'],
            'parent_bounds': '|S|op<=C_A h_(j-1), |F|op<=C_B k_(j-1)^b with fixed finite b',
            'log_damping_over_strain_lower_bound': 'log(nu/(C_B^2 C_A))+x_(j-1)/j^2 for sufficiently large j',
            'conclusion': 'the homogeneous principal wave is damped at all sufficiently late stages for every fixed nu>0',
            'samples': samples,
            'scope': 'same stated parent geometry and frequency schedule; no full nonlinear viscous packet theorem'}


def main():
    result = {'vector_identities': vector_identities(), 'affine_benchmark': affine_benchmark(),
              'inhomogeneous_history': source_and_seams(), 'stage_comparison': stage_arithmetic(),
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'certificate_scope': 'exact symbolic identities and arithmetic; general ODE comparison is analytic; full localized NS transfer remains open',
              'new_Lean_certificate': False, 'arbitrary_data_regularity': False}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
