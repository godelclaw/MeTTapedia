"""Exact pressure and shape derivatives at a three-dimensional Gaussian curl.

The finite identities are checked symbolically. Their interpretation along
smooth unforced Navier--Stokes solutions is a local analytic argument,
not a new Lean theorem, numerical trajectory or global regularity result.
Run this file normally or with Python's -O flag; checks use explicit errors.
"""
from functools import lru_cache
import json
import sympy as s

x, y, z = s.symbols('x y z', real=True)
kx, ky, kz = s.symbols('kx ky kz', real=True)
xyz, ks = (x, y, z), (kx, ky, kz)


def need(condition, message):
    if not bool(condition):
        raise ArithmeticError(message)


def derivative(poly, index, alpha=1):
    """Differentiate poly*exp(-alpha*|x|^2), omitting its Gaussian."""
    return s.expand(s.diff(poly, xyz[index])-2*alpha*xyz[index]*poly)


def curl(poly, alpha=1):
    return s.Matrix([
        derivative(poly[2], 1, alpha)-derivative(poly[1], 2, alpha),
        derivative(poly[0], 2, alpha)-derivative(poly[2], 0, alpha),
        derivative(poly[1], 0, alpha)-derivative(poly[0], 1, alpha),
    ]).applyfunc(s.expand)


def laplacian(poly, alpha=1):
    return poly.applyfunc(lambda p: s.expand(sum(
        derivative(derivative(p, j, alpha), j, alpha) for j in range(3))))


def physical_integral(poly, beta):
    """Cartesian integral of a polynomial times exp(-beta*|x|^2)."""
    total = 0
    for powers, coefficient in s.Poly(s.expand(poly), *xyz).terms():
        if any(n % 2 for n in powers):
            continue
        total += coefficient*s.prod(
            s.gamma(s.Rational(n+1, 2))/beta**s.Rational(n+1, 2)
            for n in powers)
    return s.simplify(total)


@lru_cache(None)
def transformed_monomial(n, alpha, index):
    k = ks[index]
    result = s.Integer(1)
    for _ in range(n):
        result = s.expand(s.I*(s.diff(result, k)-k*result/(2*alpha)))
    return result


def transform(poly, alpha):
    """Unitary Fourier transform, excluding its common Gaussian factor.

    The omitted factor is (2alpha)^(-3/2)*exp(-|k|^2/(4alpha)).
    """
    return s.expand(sum(coefficient*s.prod(
        transformed_monomial(n, alpha, j) for j, n in enumerate(powers))
        for powers, coefficient in s.Poly(poly, *xyz).terms()))


@lru_cache(None)
def radial_moment(powers, beta, radial_power):
    if any(n % 2 for n in powers):
        return s.Integer(0)
    n = sum(powers)//2
    return s.simplify(
        s.prod(s.gamma(s.Rational(p+1, 2)) for p in powers)
        /s.gamma(n+s.Rational(3, 2))
        *s.gamma(n+s.Rational(radial_power+3, 2))
        /beta**(n+s.Rational(radial_power+3, 2)))


def weighted_integral(poly, beta, radial_power):
    """Integral of |k|^radial_power*poly(k)*exp(-beta*|k|^2)."""
    return s.simplify(sum(coefficient*radial_moment(powers, beta, radial_power)
        for powers, coefficient in s.Poly(s.expand(poly), *ks).terms()))


def verify():
    checks = []

    def zero(name, expr):
        need(s.simplify(s.expand(expr)) == 0, name)
        checks.append(name)

    def positive(name, expr):
        need(s.simplify(expr) > 0, name)
        checks.append(name)

    # V=curl((yz,2zx,3xy)*exp(-|x|^2)); all vectors below omit Gaussians.
    V = curl(s.Matrix([y*z, 2*x*z, 3*x*y]))
    G = s.Matrix(3, 3, lambda i, j: derivative(V[i], j))
    omega = curl(V)
    adv = (G*V).applyfunc(s.expand)
    zero('solenoidal velocity', s.trace(G))
    vh = V.applyfunc(lambda p: transform(p, s.Integer(1)))
    zero('Fourier solenoidality', sum(ks[j]*vh[j] for j in range(3)))
    mass = s.expand(sum(s.conjugate(v)*v for v in vh))
    energy = weighted_integral(mass, s.Rational(1, 2), 0)/8
    X = weighted_integral(mass, s.Rational(1, 2), 1)/8
    Z = weighted_integral(mass, s.Rational(1, 2), 2)/8
    D = weighted_integral(mass, s.Rational(1, 2), 4)/8
    H = weighted_integral(mass, s.Rational(1, 2), 6)/8
    g = physical_integral((omega.T*G*omega)[0], s.Integer(3))
    zero('physical and Fourier energy', physical_integral(V.dot(V), s.Integer(2))-energy)
    zero('physical and Fourier enstrophy', physical_integral(omega.dot(omega), s.Integer(2))-Z)
    zero('enstrophy energy ratio', Z-9*energy)
    zero('palinstrophy energy ratio', D-99*energy)
    zero('third-order energy ratio', H-1287*energy)
    zero('exact stretching', g-32*s.sqrt(3)*s.pi**s.Rational(3, 2)/243)

    # Dg(V)[v]=<v,Qg>. The curl differentiates a Gaussian of exponent2.
    grad_omega = s.Matrix(3, 3, lambda i, j: derivative(omega[i], j))
    Qg = (curl((G+G.T)*omega, 2)-grad_omega*omega).applyfunc(s.expand)
    zero('cubic functional derivative homogeneity',
         physical_integral(Qg.dot(V), s.Integer(3))-3*g)
    qh = Qg.applyfunc(lambda p: transform(p, s.Integer(2)))
    ah = adv.applyfunc(lambda p: transform(p, s.Integer(2)))
    local = -weighted_integral(sum(s.conjugate(qh[i])*ah[i] for i in range(3)),
                              s.Rational(1, 4), 0)/64
    pressure = weighted_integral(
        s.conjugate(sum(ks[i]*qh[i] for i in range(3)))
        *sum(ks[i]*ah[i] for i in range(3)), s.Rational(1, 4), -2)/64
    gN = s.simplify(local+pressure)

    # Independent material identity: g'_Euler=integral|G omega|^2
    # -integral omega_i omega_j p_ij, with -Delta p=tr(G^2).
    zero('independent local material identity',
         physical_integral((G*omega).dot(G*omega), s.Integer(4))-local)
    source = s.expand(s.trace(G*G))
    sh = transform(source, s.Integer(2))
    zero('pressure source has zero integral', physical_integral(source, s.Integer(2)))
    tensorh = s.Matrix(3, 3, lambda i, j:
                      transform(s.expand(omega[i]*omega[j]), s.Integer(2)))
    independent_pressure = weighted_integral(sum(
        ks[i]*ks[j]*s.conjugate(tensorh[i, j])*sh
        for i in range(3) for j in range(3)), s.Rational(1, 4), -2)/64
    zero('independent Poisson-Hessian pressure calculation', independent_pressure-pressure)
    zero('exact pressure contribution',
         pressure-16702507*s.pi**s.Rational(3, 2)/20500480)
    zero('exact full Euler contribution',
         gN-235063113*s.pi**s.Rational(3, 2)/82001920)
    positive('pressure contribution is positive', pressure)

    deltaV = laplacian(V)
    delta2V = laplacian(deltaV)
    gDelta = physical_integral(Qg.dot(deltaV), s.Integer(3))
    DN = physical_integral(-2*delta2V.dot(adv), s.Integer(3))
    delta_omega = curl(deltaV)
    deltaG = s.Matrix(3, 3, lambda i, j: derivative(deltaV[i], j))
    direct_gDelta = physical_integral((delta_omega.T*G*omega
        +omega.T*deltaG*omega+omega.T*G*delta_omega)[0], s.Integer(3))
    zero('independent viscous cubic variation', direct_gDelta-gDelta)
    zero('exact viscous cubic variation', gDelta+128*s.sqrt(3)*s.pi**s.Rational(3, 2)/27)
    zero('exact nonlinear palinstrophy variation', DN-1664*s.sqrt(3)*s.pi**s.Rational(3, 2)/243)

    A2 = s.simplify(2*Z*gN-12*g*g)
    A1 = s.simplify(2*Z*(gDelta-DN)+24*g*D)
    A0 = s.simplify(4*Z*H-12*D*D)
    a, nu, R = s.symbols('a nu R', positive=True)
    Z0 = a*a*Z
    Zprime = 2*a*a*(a*g-nu*D)
    Zsecond = 2*a**4*gN+2*nu*a**3*(gDelta-DN)+4*nu*nu*a*a*H
    numerator = s.expand(Z0*Zsecond-3*Zprime**2)
    zero('complete normalized derivative polynomial',
         numerator-a**4*(A2*a*a+A1*nu*a+A0*nu*nu))
    zero('pure-heat coefficient', A0+4281255*s.pi**3/32)
    positive('sqrt2 rational lower bracket', 2-s.Rational(7, 5)**2)
    positive('sqrt6 rational lower bracket', 6-s.Rational(12, 5)**2)
    positive('sqrt6 rational upper bracket', s.Rational(5, 2)**2-6)
    A2lo = s.simplify((A2/s.pi**3).subs(s.sqrt(2), s.Rational(7, 5)))
    A1lo = s.simplify((A1/s.pi**3).subs(s.sqrt(6), s.Rational(12, 5)))
    positive('quadratic coefficient rational lower bound', A2lo)
    positive('linear coefficient rational lower bound', A1lo)
    positive('polynomial positive for all R>=512', A2lo*512**2+A1lo*512+A0/s.pi**3)
    Rg = s.simplify(D/g)
    Rx = 37665*s.sqrt(2)/46
    zero('growth threshold', Rg-248589*s.sqrt(6)/1024)
    positive('enstrophy growth requires R>512', 248589*s.Rational(12, 5)/1024-512)
    positive('critical-growth threshold exceeds four-thirds growth threshold',
        37665*s.Rational(7, 5)/46-s.Rational(4, 3)*248589*s.Rational(5, 2)/1024)

    f = 2*(a*g-nu*D)/(a**4*Z**3)
    fprime = 2*(4*nu*D-3*a*g)/(a**5*Z**3)
    zero('amplitude-orbit coefficient derivative', s.diff(f, a)-fprime)
    Pv = 736*s.sqrt(2)*s.pi/8505
    Lv = 496*s.pi/7
    zero('exact critical dissipation',
         weighted_integral(mass, s.Rational(1, 2), 3)/8-Lv)
    zero('exact critical Euler production',
         -weighted_integral(sum(s.conjugate(vh[i])*ah[i] for i in range(3)),
                            s.Rational(3, 8), 1)/(8*s.sqrt(2))-Pv)
    Xprime = a*a*(a*Pv-2*nu*Lv)
    actual_cprime = numerator/Z0**4
    orbit_cprime = fprime*Xprime/(2*a*X)
    positive('finite2048 amplitude has critical growth', Xprime.subs(a, 2048*nu))
    positive('finite2048 amplitude has enstrophy growth', Zprime.subs(a, 2048*nu))
    positive('actual normalized growth coefficient rises', actual_cprime.subs(a, 2048*nu))
    positive('amplitude-scale orbit predicts falling coefficient', -orbit_cprime.subs(a, 2048*nu))
    positive('signed departure from amplitude-scale orbit',
             (actual_cprime-orbit_cprime).subs(a, 2048*nu))

    return {
        'status': 'passed', 'exact_checks': len(checks), 'checks': checks,
        'coefficients': {name: str(s.simplify(value)) for name, value in {
            'E': energy, 'X': X, 'Z': Z, 'D': D, 'H': H, 'g': g,
            'gN_local': local, 'gN_pressure': pressure, 'gN': gN,
            'gDelta': gDelta, 'DN': DN, 'A2': A2, 'A1': A1, 'A0': A0,
            'enstrophy_growth_threshold': Rg, 'critical_growth_threshold': Rx,
        }.items()},
        'scope': 'Exact identities at initial Gaussian data; local NS interpretation is analytic.',
        'new_Lean_certification': False, 'global_history_payment': False,
        'singularity_claimed': False,
    }


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
