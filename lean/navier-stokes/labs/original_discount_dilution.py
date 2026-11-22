"""Finite algebra for an original-strain/enstrophy discount test.

The actual NS history, compact-core approximation, uniform local existence,
and endpoint stability arguments are analytic, not certified by this script.
The checker reuses the Gaussian integration helpers of the preceding lab.
"""
import json
import sympy as s
from gaussian_pressure_return import xyz, curl, derivative, physical_integral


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

    x, y, z = xyz
    potential = s.Matrix([y*z, 2*z*x, 3*x*y])
    velocity = curl(potential)
    omega = curl(velocity)
    gradient = velocity.applyfunc(lambda v: v).jacobian(xyz)
    gradient -= 2*velocity*s.Matrix(xyz).T
    energy = physical_integral(velocity.dot(velocity), 2)
    enstrophy = physical_integral(omega.dot(omega), 2)
    stretching = physical_integral(omega.dot(gradient*omega), 3)
    dissipation = physical_integral(sum(
        derivative(omega[i], j)**2 for i in range(3) for j in range(3)), 2)
    zero('Gaussian solenoidality', sum(derivative(velocity[i], i) for i in range(3)))
    zero('Gaussian physical energy', energy-31*s.sqrt(2)*s.pi**s.Rational(3, 2)/32)
    zero('Gaussian physical enstrophy', enstrophy-9*energy)
    zero('Gaussian positive stretching', stretching-32*s.sqrt(3)*s.pi**s.Rational(3, 2)/243)
    zero('Gaussian vorticity diffusion', dissipation-99*energy)
    yes('Gaussian stretching strictly positive', stretching > 0)

    k = s.symbols('k', positive=True)
    psi = s.Function('psi')(x, y, z)
    carrier = curl(s.Matrix([0, 0, psi*s.cos(k*x)/k**2]), alpha=0)
    expected = s.Matrix([s.diff(psi, y)*s.cos(k*x)/k**2,
                         psi*s.sin(k*x)/k-s.diff(psi, x)*s.cos(k*x)/k**2, 0])
    for i in range(3):
        zero(f'carrier curl component {i}', carrier[i]-expected[i])
    zero('carrier divergence', sum(s.diff(carrier[i], xyz[i]) for i in range(3)))
    naive_divergence = s.diff(psi*s.sin(k*x)/k, y)
    zero('naive cutoff shear divergence formula',
         naive_divergence-s.diff(psi, y)*s.sin(k*x)/k)
    yes('naive cutoff shear is not solenoidal', naive_divergence != 0)
    grad = carrier.jacobian(xyz)
    zero('carrier leading gradient', grad[1, 0]-(psi*s.cos(k*x)
         +2*s.diff(psi, x)*s.sin(k*x)/k-s.diff(psi, x, 2)*s.cos(k*x)/k**2))

    eps, cosine, sine = s.symbols('eps cosine sine', real=True)
    derivatives = sorted(set().union(*(v.atoms(s.Derivative) for v in grad)), key=str)
    ps = s.symbols(f'p0:{len(derivatives)+1}')
    replacements = {psi: ps[0], **dict(zip(derivatives, ps[1:]))}

    def polynomial(expression):
        return s.expand(expression.subs({s.cos(k*x): cosine, s.sin(k*x): sine})
                        .subs(k, 1/eps).xreplace(replacements))

    bounds = []
    for entry in grad:
        poly = s.Poly(polynomial(entry), *ps, cosine, sine, eps)
        bound = s.Integer(0)
        for powers, coefficient in poly.terms():
            if coefficient == 0:
                continue
            yes(f'linear bump coefficient {len(checks)}', sum(powers[:len(ps)]) == 1)
            bound += abs(coefficient)
        bounds.append(bound)
    yes('gradient coefficient table', bounds == [2, 1, 1, 4, 2, 2, 0, 0, 0])
    yes('Frobenius bound below 6P', sum(v*v for v in bounds) == 30 < 36)
    leading = grad.applyfunc(lambda e: polynomial(e).subs(eps, 0))
    zero('leading gradient square', sum(v*v for v in leading)-ps[0]**2*cosine**2)
    for i, entry in enumerate(carrier):
        zero(f'vanishing carrier velocity {i}', polynomial(entry).subs(eps, 0))

    ell = s.symbols('ell', positive=True)
    primitive = x/2+s.sin(2*k*x)/(4*k)
    zero('plateau cosine-square primitive', s.diff(primitive, x)-s.cos(k*x)**2)
    zero('plateau lower bound at minimum frequency',
         (ell/2-1/(2*k)).subs(k, 2/ell)-ell/4)
    zero('half-unit plateau lower enstrophy', (ell**3/4).subs(ell, s.Rational(1, 2))-s.Rational(1, 32))

    t = s.symbols('t', real=True)
    nu, gamma, M0, Z0, E, Z, g, D, defect = s.symbols(
        'nu gamma M0 Z0 E Z g D defect', positive=True)
    b = s.symbols('b', positive=True)
    et, zt = s.Function('E')(t), s.Function('Z')(t)
    derivative_j = s.diff(zt*s.exp(b*et), t).subs({
        s.diff(et, t): -2*nu*zt, s.diff(zt, t): 2*g-2*nu*D})
    zero('complete NS discount derivative', derivative_j-s.exp(b*et)*(
        2*g-2*nu*D-2*nu*b*zt**2))
    initial = (2*g-2*nu*D-2*nu*b*Z**2).subs({
        g: M0*Z0-defect, Z: Z0, b: gamma*M0/(nu*Z0)})
    zero('initial strict dissipation identity',
         initial-(-2*defect-2*nu*D+2*(1-gamma)*M0*Z0))
    lam = s.symbols('lam', positive=True)
    zero('dimensionless exponent under NS scaling',
         (gamma*lam**2*M0/(nu*lam*Z0))*(E/lam)-gamma*M0*E/(nu*Z0))

    a, r, EW, ZW, MW, A, Cpsi, cpsi = s.symbols(
        'a r EW ZW MW A Cpsi cpsi', positive=True)
    mc, zc = a*MW/r**2, a**2*ZW/r
    Kpsi = 4*Cpsi**2/cpsi
    B = mc/(2*Cpsi)
    bmax = gamma*Kpsi/(nu*mc)
    zero('original carrier discount bound', gamma*mc/(nu*B**2*cpsi)-bmax)
    zpsi = s.symbols('zpsi', positive=True)
    bstar = gamma*mc/(nu*(zc+B**2*zpsi))
    zero('resetting would change the frozen coefficient',
         (gamma*mc/(nu*zc))/bstar-(1+B**2*zpsi/zc))
    cost = s.simplify(2*nu*bmax*zc**2)
    zero('discount bill independent of concentration', cost-2*gamma*Kpsi*a**3*ZW**2/MW)
    production = 2*a**2*A/r**3
    ratio = s.factor(production/cost)
    zero('production-to-bill ratio', ratio-A*MW/(gamma*Kpsi*a*ZW**2*r**3))
    chosen_radius_cubed = A*MW/(4*gamma*Kpsi*a*ZW**2)
    zero('strict concentrated production margin', ratio.subs(r**3, chosen_radius_cubed)-4)

    return {
        'checks': len(checks), 'passed': checks,
        'core_stretching': str(stretching),
        'gradient_coefficient_bounds': list(map(int, bounds)),
        'candidate': 'Z(t) exp(gamma M0 E(t)/(nu Z0))',
        'analytic_claim': 'initially decreasing, later increasing on some actual smooth NS prefix',
        'domains': ['R3', 'fixed-period T3'],
        'not_certified_by_this_checker': [
            'cutoff convergence and positive compact core',
            'uniform local strong existence and difference-energy stability',
            'almost-everywhere endpoint convergence and the later NS history',
            'any crossing of the original reserve, global bound, or singularity'],
    }


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
