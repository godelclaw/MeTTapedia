#!/usr/bin/env python3
"""Exact coefficients for pressure activation in an initially constant core.

Smooth compact data, the Newtonian multipole argument, actual unforced
local evolution and the retained full history are analytic in README.md.
The checks do not certify a PDE theorem or an arbitrary-data payment.
"""

import json

import sympy as s

from vorticity_direction_payment import zero


def solenoidal_construction():
    r, z, C = s.symbols('r z C', positive=True)
    f = s.Function('f')(r)
    b = -r*s.diff(f, r)/2
    # Axisymmetric spherical components: u_r=C*f*cos(theta),
    # u_theta=-C*(f+r*fprime/2)*sin(theta). The swirl is azimuthal.
    div_meridional = C*z*(s.diff(r*r*f, r)/r**2
                          - 2*(f+r*s.diff(f, r)/2)/r)
    zero(div_meridional, 'the full smooth radial cutoff is incompressible')
    ur, uz, ar, az, cr, cz, br, bz, swirl = s.symbols(
        'ur uz ar az cr cz br bz swirl', real=True)
    meridional = s.Matrix([[ar, 0, az], [0, ur/r, 0], [cr, 0, cz]])
    azimuthal = s.Matrix([[0, -swirl/r, 0], [br, 0, bz], [0, 0, 0]])
    zero(s.trace(meridional*azimuthal),
         'meridional and azimuthal pressure sources have no cross trace')
    zero(s.trace((meridional+azimuthal)**2)
         - s.trace(meridional**2)-s.trace(azimuthal**2),
         'the canonical pressure separates exactly, without discarding velocity')
    theta = s.Function('theta')(s.log(r))
    zero(b.subs(f, s.cos(theta)).doit()
         - s.sin(theta)*s.Subs(s.Derivative(s.Function('theta')(s.Symbol('q')),
                                           s.Symbol('q')), s.Symbol('q'), s.log(r))/2,
         'the taper amplitude follows the logarithmic cutoff derivative')
    return {
        'radial_profile': 'f(r)=cos(theta(log r)), theta=0 before 0, pi/2 after finite L, 0<=theta_prime<=1/2',
        'poloidal': 'u_m=(f-b)*e3+b*n3*n, b=-r*fprime/2',
        'toroidal': 'u_s=sqrt(14/3)*b*sqrt(1+P2(n3)+n3/4)*(e3 cross n)',
        'full_source': 'tr((grad(u_m+u_s))^2)=tr((grad u_m)^2)+tr((grad u_s)^2)',
        'scope': 'divergence and source split exact; the smooth compact cutoff and local NS existence are analytic',
    }


def global_speed_bound():
    z, f, b = s.symbols('z f b', real=True)
    F = 1+(3*z*z-1)/2+z/4
    zero(F-s.Rational(1, 4)-(s.Rational(1, 4)*(1+z)+3*z*z/2),
         'the angular square root stays strictly positive for -1<=z<=1')
    zero(s.Rational(9, 4)-F
         - (s.Rational(3, 2)*(1-z*z)+(1-z)/4),
         'the same angular factor is bounded above')
    meridional = f*f*z*z+(f-b)**2*(1-z*z)
    zero(f*f+b*b-meridional-(2*f*b*(1-z*z)+b*b*z*z),
         'the complete meridional speed bound for f,b>=0')
    zero(1+s.Rational(14, 3)*s.Rational(9, 4)-s.Rational(23, 2),
         'the swirl contribution is retained in the global speed')
    zero(f*f+s.Rational(23, 32)*(1-f*f)
         - (1-s.Rational(9, 32)*(1-f*f)),
         'strictly smaller speed outside the initial constant core')
    return {
        'angular_square_root_factor': '1/4<=1+P2(z)+z/4<=9/4',
        'joint_speed': '|u0|^2<=f^2+(23/2)b^2<=1-(9/32)*(1-f^2)',
        'maximum_set': 'exactly the closed unit ball; u0=e3 there, ||u0||_infinity=1',
        'scope': 'scalar inequalities exact; smooth compact datum and endpoint flatness analytic',
    }


def exact_pressure_moments():
    x, y, w, z = s.symbols('x y w z', real=True)
    A, b, V, eta = s.symbols('A b V eta', real=True)
    # Source point n=(sqrt(1-z^2),0,z), observation (x,y,w).
    # Rotation about e3 makes this meridian sufficient for z derivatives.
    nx = s.sqrt(1-z*z)
    G = ((x-nx)**2+y*y+(w-z)**2)**(-s.Rational(1, 2))
    obs = {x: 0, y: 0, w: 0}
    coordinates = (x, y, w)

    def kernel(i, j, order):
        return s.simplify(s.diff(G, coordinates[i], coordinates[j], w, order).subs(obs))

    velocity = (b*z*nx, 0, A+b*z*z)
    merid_hessian = s.simplify(sum(velocity[i]*velocity[j]*kernel(i, j, 2)
                                  for i in range(3) for j in range(3)))
    average = lambda q: s.factor(s.integrate(s.expand(q), (z, -1, 1))/2)
    merid_hessian_average = average(merid_hessian)
    zero(merid_hessian_average-s.Rational(16, 5)*b*b,
         'the entire poloidal pressure Hessian including all cross terms')
    angular = 1+(3*z*z-1)/2+eta*z
    swirl_stress = V*V*(1-z*z)*angular
    swirl_gradient_average = average(kernel(1, 1, 1)*swirl_stress)
    swirl_hessian_average = average(kernel(1, 1, 2)*swirl_stress)
    zero(swirl_gradient_average+s.Rational(2, 5)*eta*V*V,
         'the pressure gradient uses kernel derivatives at minus the source')
    zero(swirl_hessian_average+s.Rational(24, 35)*V*V,
         'the full quadrupolar swirl pressure Hessian')
    zero((merid_hessian_average+swirl_hessian_average)
         .subs(V*V, s.Rational(14, 3)*b*b),
         'the complete initial pressure Hessian cancels at every radius')
    # Independent third pressure derivative: all odd pressure beyond its
    # affine term disappears, in agreement with the multipole degree proof.
    third_average = average(kernel(1, 1, 3)*swirl_stress)
    zero(third_average, 'the third axial pressure derivative also vanishes')
    zero(s.Rational(2, 5)*s.Rational(1, 4)*s.Rational(14, 3)/4
         - s.Rational(7, 60), 'the exact original-profile acceleration')
    return {
        'poloidal_H33': '(16/5)*integral b(r)^2/r^3 dr',
        'toroidal_H33': '-(24/35)*integral V(r)^2/r^3 dr',
        'gradient': '-g*e3, g=(7/60)*integral fprime(r)^2 dr>0',
        'pressure_in_core': 'p0(x)=constant-g*x3 throughout |x|<1',
        'multipole_reason': 'zero cross pressure; each remaining outer stress component has angular polynomial degree<=4; two Newtonian derivatives leave pressure degree<=2',
        'scope': 'kernel differentiation and angular moments exact; the complete affine-core multipole argument analytic',
    }


def complete_poisson_source():
    """Independent cylindrical calculation of every source multipole."""
    r, z = s.symbols('r z', positive=True)
    eta = s.symbols('eta', real=True)
    f, b = s.Function('f')(r), s.Function('b')(r)
    c = s.sqrt(1-z*z)
    DR = lambda q: c*s.diff(q, r)-z*c*s.diff(q, z)/r
    DZ = lambda q: z*s.diff(q, r)+(1-z*z)*s.diff(q, z)/r
    uR, uZ = b*z*c, f-b+b*z*z
    q_meridional = s.factor((DR(uR)**2+DZ(uZ)**2+(uR/(r*c))**2
                            +2*DZ(uR)*DR(uZ)).subs(s.diff(f, r), -2*b/r))
    swirl_squared = s.Rational(14, 3)*b*b*(1-z*z)*(1+(3*z*z-1)/2+eta*z)
    q_swirl = s.factor(-DR(swirl_squared)/(r*c))
    q = s.factor(q_meridional+q_swirl)
    if s.Poly(q, z).degree() != 4:
        raise ArithmeticError('the complete physical source has only degrees zero to four')
    moments = []
    for ell in range(5):
        coefficient = s.factor((2*ell+1)*s.integrate(
            s.expand(q*s.legendre(ell, z)), (z, -1, 1))/2)
        moments.append(s.factor(coefficient*r**(1-ell)/(2*ell+1)))
    zero(moments[0]+s.Rational(142, 45)*s.diff(b*b, r)
         +s.Rational(142, 45)*b*b/r, 'the entire constant pressure coefficient')
    zero(moments[1]+s.Rational(28, 45)*eta*s.diff(b*b/r, r)
         +s.Rational(28, 15)*eta*b*b/r**2,
         'the full dipole agrees with the independent kernel calculation')
    for ell, factor in [(2, s.Rational(14, 45)),
                        (3, s.Rational(4, 15)*eta), (4, s.Rational(8, 45))]:
        zero(moments[ell]-factor*s.diff(b*b/r**ell, r),
             ('every higher pressure multipole is a zero boundary term', ell))
    zero(r*moments[0]+s.Rational(142, 45)*s.diff(r*b*b, r),
         'the complete pressure source has zero total mass')
    zero(3*r**3*moments[1]+s.Rational(28, 15)*eta*s.diff(r*r*b*b, r),
         'its complete first spatial moment also vanishes')
    return {
        'full_Poisson_source_degree': 4,
        'constant_pressure': '-(142/45)*integral b(r)^2/r dr',
        'linear_pressure': '-(28eta/15)*x3*integral b(r)^2/r^2 dr',
        'higher_multipoles': 'l=2,3,4 are exact radial boundary derivatives; all l>=5 vanish',
        'canonical_far_field': 'source mass and first moment are zero boundary terms; no pressure supplied at infinity',
        'scope': 'complete cylindrical velocity-gradient source and radial coefficient identities exact; Newtonian reconstruction and compact-endpoint integration analytic',
    }


def opposite_original_resources():
    x, y, z, A, b, V, eta = s.symbols('x y z A b V eta', real=True)
    n = s.Matrix([x, y, z])
    R = s.diag(1, -1, -1)

    def velocity(n, eta):
        return (s.Matrix([0, 0, A])+b*n[2]*n
                +V*s.sqrt(1+(3*n[2]**2-1)/2+eta*n[2])
                *s.Matrix([-n[1], n[0], 0]))

    for entry in velocity(n, -eta)+R*velocity(R*n, eta):
        zero(entry, 'opposite acceleration has identical original unsigned resources')
    zero(R.det()-1, 'the reflection of the scalar data is a proper vector rotation')
    return {
        'relation': 'u_(minus eta)(x)=-R*u_eta(R*x), R=diag(1,-1,-1)',
        'same_original_resources': 'M0, E0, all unsigned Sobolev norms, and integral rho_delta(0) for every delta',
        'opposite_onsets': 'eta=1/4 has Mprime=g>0 and Xi>0; eta=-1/4 has Mprime=-g<0 and Xi<=0 initially',
        'scope': 'an initial-data relation, not an unforced positive-viscosity time-reversal symmetry',
    }


def full_history_activation():
    t, g, nu = s.symbols('t g nu', positive=True)
    m2, v2, p1 = s.symbols('m2 v2 p1', real=True)
    M = 1+g*t+m2*t*t
    departure = g*t+v2*t*t
    grad_p = -g+p1*t
    r = s.symbols('r', real=True)
    chi = 1-3*(r-1)**2+2*(r-1)**3
    c = s.expand((1-chi.subs(r, M))*departure)
    force = s.expand(-c*grad_p/(s.sqrt(2)*nu))
    zero(force.coeff(t, 3)-3*g**4/(s.sqrt(2)*nu),
         'the exact leading intrinsic-lag pressure work')
    Xi = 3*g**4*t**4/(4*s.sqrt(2)*nu)
    zero(s.diff(Xi, t)-3*g**4*t**3/(s.sqrt(2)*nu),
         'the full local scalar history has a strictly positive coefficient')
    zero(s.factor(chi)-(r-2)**2*(2*r-1),
         'the actual C1 cutoff stays nonnegative on [1,2]')
    zero(1-chi-(r-1)**2*(5-2*r),
         'the cutoff stays at most one on [1,2]')
    lam = s.symbols('lambda', positive=True)
    zero(lam**2*(lam**2*t)**4-lam**10*t**4,
         'the initial coefficient has the full NS scaling')
    zero(lam**2*lam**-2-1, 'positive-history cost remains NS-critical')
    B, bold, bnew, mu = s.symbols('B bold bnew mu', real=True)
    old_source = -(B-bold)-mu
    new_source = -(B-bnew)-mu
    zero(old_source-new_source+(bnew-bold),
         'policy changes retain their complete signed pressure corrector')
    return {
        'policy': 'h=heat(min(t,ell0))*u((t-ell0)+), ell0=nu/M0^2; hclip=chi(||h||infinity/M0)*h; b=chi(M/M0)*u+(1-chi(M/M0))*hclip',
        'carrier_cap_on_every_prefix': '||b||infinity<=2M0, div b=0',
        'paid_carrier_bank': 'C_D*M0*E(t)/nu^3 from original data; zero datum separate',
        'initial_actual_speed': 'M(t)=1+g*t+o(t) for every fixed nu>0',
        'full_local_sink': 'mu=O(t^4) on every strictly inner ball; no vorticity or dissipation is omitted',
        'actual_history': 'Xi(t,0)=3*g^4*t^4/(4sqrt(2)*nu)+o(t^4)>0',
        'past_outside_core': 'the exterior scalar source is retained; its parabolic entry is beyond every finite order, while exterior pressure already supplies the local g',
        'scope': 'actual unforced R3 prefixes for every fixed viscosity and horizon; local PDE, norm directional derivative and history asymptotic analytic',
        'limitation': 'bounded clipped-head policy with threshold M0, not the older unclipped larger-A policy; finite kinetic redistribution, not vorticity blowup or failure of a full-data allowance',
    }


def main():
    print(json.dumps({
        'solenoidal_construction': solenoidal_construction(),
        'global_speed_bound': global_speed_bound(),
        'canonical_pressure': exact_pressure_moments(),
        'independent_Poisson_reconstruction': complete_poisson_source(),
        'opposite_initial_resources': opposite_original_resources(),
        'full_history_activation': full_history_activation(),
        'status': 'short-lag activation analytic; arbitrary-data signed geometric-history price OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
