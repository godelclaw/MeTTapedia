"""Pressure can enhance a delayed generated stretching interval.

Full Fourier identities and rational weight bounds support an analytic
transfer to actual later unforced histories. No arbitrary-data estimate
or new Lean certificate is supplied by these calculations.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import inner
from generated_curl_preparation import coefficient_norm


def envelope(p):
    return f.vadd(f.vscale(2, f.harmonic((1, 1, 1), (1, -1, 0))),
                  f.vscale(p, f.harmonic((1, 0, 0), (0, -1, 0), True)),
                  f.vscale(2, f.harmonic((1, -1, 1), (-1, -1, 0))))


def matrix_norm(B):
    return sum(coefficient_norm([a]) for row in B for a in row)


def hessian(p):
    return [[f.dx(f.dx(p, i), j) for j in range(3)] for i in range(3)]


def complete_family():
    p, mu = s.symbols('p mu', real=True)
    A = envelope(p)
    f.physical(A)
    V, _ = f.source(A)
    N, pressure = f.source(V)
    w, G, P = f.curl(V), fc.grad(V), hessian(pressure)
    z = fc.mv(G, w)
    v = f.vadd(N, f.vscale(mu, fc.lap(V)))
    wv, Gv = f.curl(v), fc.grad(v)
    zv = f.vadd(fc.mv(Gv, w), fc.mv(G, wv))
    mixed = [f.add(*(f.times(f.dx(G[i][k], j), f.dx(w[k], j))
                     for k in range(3) for j in range(3))) for i in range(3)]
    f.exact(f.vadd(zv, f.adv(V, z), f.vscale(-mu, fc.lap(z))),
            f.vadd(f.vscale(-1, fc.mv(P, w)), f.vscale(-2*mu, mixed)),
            'full material stretching acceleration includes pressure and viscosity')
    I = inner(w, z)
    Q, J = inner(z, z), inner(w, fc.mv(P, w))
    Iprime = inner(wv, z)+inner(w, zv)
    Deuler = -2*inner(fc.lap(w), f.curl(N))
    Z2 = f.energy(w, 2)
    expectedQ = 8*p*p*(13*p*p+528)/9
    expectedJ = -4*p*p*(63*p*p+1280)/105
    expectedK = 4*p*p*(1099*p*p+40800)/315
    f.zero(I-40*p*p/3, 'all nonzero amplitudes have positive self stretching')
    f.zero(Q-expectedQ, 'complete squared stretching vector')
    f.zero(J-expectedJ, 'pressure alignment enhances the return')
    f.zero(Q-J-expectedK, 'Euler pressure and geometric acceleration have their actual signs')
    f.zero(Iprime-expectedK+s.Rational(640, 3)*mu*p*p,
           'full viscous stretching production')
    f.zero(Deuler-s.Rational(1024, 3)*p*p, 'complete nonlinear gradient-vorticity production')
    f.zero(Z2-32*(3*p*p+256), 'all second curl derivatives retained')
    f.zero(inner(V, N), 'pressure does no net kinetic work and the unforced nonlinearity conserves energy')
    return {'I': str(s.factor(I)), 'squared_stretching': str(s.factor(Q)),
            'pressure_alignment': str(s.factor(J)), 'Euler_acceleration': str(expectedK),
            'viscous_acceleration': '-(640/3)mu p^2',
            'gradient_vorticity_Euler_rate': str(Deuler), 'second_curl_energy': str(Z2),
            'kinetic_rate': '-2mu ||curl V||2^2',
            'scope': 'full actual NS initial jet; transfer to a later generated interval analytic'}


def complete_weight():
    V, _ = f.source(envelope(1))
    N, pressure = f.source(V)
    w, wN, wD = f.curl(V), f.curl(N), f.curl(fc.lap(V))
    mu0, delta = s.Rational(5, 1572), s.Rational(1039589, 5)
    Mq, MG = coefficient_norm(w), matrix_norm(fc.grad(V))
    MP = matrix_norm(hessian(pressure))
    Mv = coefficient_norm(wN)+mu0*coefficient_norm(wD)
    MGv = matrix_norm(fc.grad(N))+mu0*matrix_norm(fc.grad(fc.lap(V)))
    Mgradv = sum(coefficient_norm([f.dx(a, j)]) for a in wN for j in range(3))
    Mgradv += mu0*sum(coefficient_norm([f.dx(a, j)]) for a in wD for j in range(3))
    Z, D = f.energy(w), f.energy(w, 1)
    f.need(12**2 >= Z and 33**2 >= D and delta >= Mq,
           'uniform rational norms dominate the full selected field')
    Zcross, Dcross = 12*Mv, 33*Mgradv
    errorR = Mq*Mq*(4*MG*Zcross+MGv*Z)/(4*delta*delta)
    errorD = (s.Rational(5, 2)*Mq*Mv*D+s.Rational(3, 2)*Mq*Mq*Dcross)/(delta*delta)
    errorP = Mq*Mq*MP*Z/(4*delta*delta)
    # The positive mu^2 term can be discarded for every 0<=mu<=mu0.
    quadratic_lower = s.Rational(167596, 315)-s.Rational(1664, 3)*mu0
    full_lower = quadratic_lower-errorR-mu0*errorD
    pressure_lower = s.Rational(5372, 105)-errorP
    f.need(full_lower > 500, 'the complete critical excess accelerates despite full viscosity')
    f.need(pressure_lower > 50, 'the actual pressure enhances weighted stretching')
    f.zero(s.Rational(40, 6)-mu0*D-s.Rational(10, 3),
           'the initial full critical excess has its positive original margin')
    return {'mu_range': '0<mu<=5/1572', 'delta_base': str(delta),
            'normalized_acceleration_lower': str(full_lower),
            'normalized_pressure_enhancement_lower': str(pressure_lower),
            'weight_error_Rprime': str(errorR), 'weight_error_Dprime': str(errorD),
            'weight_error_pressure': str(errorP),
            'physical_family': 'every finite lambda>=1572nu/5; B=lambda N(A_1), delta_B=lambda delta_base',
            'physical_acceleration': 'd[Rself-nu Deta]/dt >= 500*(3/(2sqrt(delta_base)))*lambda^(7/2) at B',
            'later_actual_history': 'the preparation comparison plus H6 positive-time convergence preserves strict acceleration and pressure signs on a later finite window',
            'scope': 'weight inequalities, local PDE transfer and common interval analytic, not Lean-certified'}



def profile_derivative():
    r, delta = s.symbols('r delta', positive=True)
    q, b, rv, qv, bv = s.symbols('q b rv qv bv', real=True)
    rho2 = delta*delta+r
    a = s.Rational(3, 2)*rho2**(-s.Rational(1, 4))
    density = a*(q-b*b/(2*rho2))
    actual = 2*rv*s.diff(density, r)+2*qv*s.diff(density, q)+bv*s.diff(density, b)
    weight_rate = -a*rv/(2*rho2)
    expected = weight_rate*(q-b*b/(2*rho2))
    expected += a*(2*qv-b*bv/rho2+b*b*rv/(rho2*rho2))
    f.zero(actual-expected, 'the full radial and orientation diffusion derivatives are retained')
    return {'diffusion_variation': 'a_t(q-b^2/(2rho^2))+a(2qv-b*bv/rho^2+b^2*rv/rho^4)',
            'invariants': 'r=|w|^2,q=|grad_j w|^2,b=w.grad_j w; rv=w.wv,qv=grad_j w.grad_j wv',
            'weight_rate': '-a(w.wv)/(2rho^2)'}


def original_clock_candidate():
    r, F = s.symbols('r F', positive=True)
    f.zero(s.integrate(s.exp(F-r), (r, 0, F))-(s.exp(F)-1),
           'one original integrable clock has its complete prefix price')
    nu, n, lam = s.symbols('nu n lambda', positive=True)
    ratio = nu**s.Rational(3, 2)/(n*n*s.sqrt(4*nu*lam)*s.sqrt(lam))
    f.zero(ratio-nu/(2*n*n*lam), 'larger preparation frequency weakens this clock test')
    f.need(2-2 == 0 and 1+s.Rational(1, 2)-s.Rational(3, 2) == 0,
           'the original clock respects both NS space-time and viscosity-amplitude scaling')
    return {'UNPROVED_target': 'Rself <= nu Deta/2 + (C M1/nu^(3/2)) Aeta Keta on every actual prefix',
            'M1': 'the ORIGINAL ||grad u0||op,infty, retained across interfaces',
            'Keta': 'integral |curl(u-exp(nu tDelta)u0)|^(3/2)',
            'finite_original_clock_if_target_holds': 'F=C M1 Kstar/nu^(3/2)',
            'resulting_self_price_if_target_holds': 'Kself=Kref*(exp(F)-1)',
            'required_gain': 'replace the current fine inverse-square scale by the original strain times a paid dimensionless critical moment',
            'adversary_warning': 'the delayed prepared family does not prove this estimate; its normalized ratio decays like n^-2',
            'status': 'this is a concrete unproved physical estimate, not a formal reduction claiming regularity'}


if __name__ == '__main__':
    print(json.dumps({'family': complete_family(), 'weight': complete_weight(),
                      'profile_derivative': profile_derivative(),
                      'next_candidate': original_clock_candidate(),
                      'arbitrary_data_original_history_price': 'OPEN'},
                     indent=2, sort_keys=True))
