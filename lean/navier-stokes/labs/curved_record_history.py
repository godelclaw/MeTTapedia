"""Curved vorticity directions, record scaling and a geometric reserve.

The accompanying analytic construction uses a stated smooth Euler growth
theorem and a full PDE stability argument. These exact identities do not
simulate that history or certify the literature theorem in Lean.
"""
import json

import sympy as s


def exact(value, label):
    if s.simplify(value) != 0:
        raise ArithmeticError(label)


def circle_geometry():
    x, y, q = s.symbols('x y q', real=True)
    dq = s.symbols('qx qy qz', real=True)
    K = s.Matrix([-y, x, 0])
    derivatives = [s.Matrix([0, 1, 0]), s.Matrix([-1, 0, 0]), s.zeros(3, 1)]
    w = q*K
    numerator = sum(w.cross(dq[j]*K+q*derivatives[j]).dot(
                    w.cross(dq[j]*K+q*derivatives[j])) for j in range(3))
    exact(numerator-q**4*(x*x+y*y), 'all scalar derivatives cancel in the angular density')
    exact(w.dot(w)-q*q*(x*x+y*y), 'the physical curl has magnitude r times the quotient')
    return {'pointwise_density':'sum_j |xi cross partial_j omega|^2 = q^2',
            'active_bound':'D_b(omega)<=M=||q||_2^2; Q_b<=M^(2/3)',
            'domain':'whole space, smooth axisymmetric no-swirl actual flow'}


def scalar_equation_and_axis_flux():
    r = s.symbols('r', positive=True)
    z = s.symbols('z', real=True)
    q = s.Function('q')(r, z)
    h = s.Function('h')(r, z)
    omega = r*q
    lap_theta = s.diff(omega, r, 2)+s.diff(omega, r)/r+s.diff(omega, z, 2)-omega/r**2
    lap_q = s.diff(q, r, 2)+3*s.diff(q, r)/r+s.diff(q, z, 2)
    exact(lap_theta-r*lap_q, 'the scalar diffusion retains its extra radial drift')
    radial_flux = r*q*s.diff(q, r)+q*q
    exact(r*q*(s.diff(q, r, 2)+3*s.diff(q, r)/r)
          -s.diff(radial_flux, r)+r*s.diff(q, r)**2,
          'integration by parts retains the nonnegative axis loss')
    exact(s.diff((r*h)**2, z)/r**2-s.diff(h*h, z), 'the full swirl source in the quotient equation')
    return {'unforced_no_swirl':'D_t q=nu(q_rr+3q_r/r+q_zz)',
            'energy_identity':'Mprime+2nu||grad q||_2^2+4pi nu integral_axis q^2 dz=0',
            'with_swirl_extra_source':'partial_z[(u_theta/r)^2]',
            'with_swirl_extra_energy_work':'-2 integral q_z (u_theta/r)^2 dx'}


def remaining_reserve():
    M, T, nu, G, axis = s.symbols('M T nu G axis', positive=True)
    bank = T*M**s.Rational(2, 3)
    negative = s.diff(bank, T)+s.diff(bank, M)*2*nu*(G+2*s.pi*axis)
    exact(negative-M**s.Rational(2, 3)
          -s.Rational(4, 3)*nu*T*M**(-s.Rational(1, 3))*(G+2*s.pi*axis),
          'one nonnegative current quotient bank pays the full sufficient cost')
    return {'reserve':'(H-t)||omega_theta(t)/r||_2^(4/3)',
            'initial_cap':'H||omega_theta(0)/r||_2^(4/3)',
            'scope':'all available no-swirl prefixes; zero M by continuity; no reset at joins'}


def actual_swirl_generation():
    x, y, z = s.symbols('x y z', real=True)
    coordinates = [x, y, z]
    R = x*x+y*y
    gaussian = s.exp(-R-z*z)
    u = s.Matrix([-y*gaussian, x*gaussian, 0])
    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])
    exact(sum(s.diff(u[j], coordinates[j]) for j in range(3)), 'actual initial fluid is incompressible')
    w = curl(u)
    exact(-y*w[0]+x*w[1], 'initial azimuthal vorticity quotient is identically zero')
    convection = s.Matrix([sum(u[j]*s.diff(u[i], coordinates[j]) for j in range(3))
                           for i in range(3)])
    eta = -curl(convection)
    source = s.simplify((-y*eta[0]+x*eta[1])/R)
    exact(source+4*z*gaussian**2, 'the full curl source creates meridional parent vorticity')
    a = s.symbols('a', positive=True)
    gaussian_z2 = s.pi**s.Rational(3, 2)/(2*a**s.Rational(5, 2))
    exact(16*gaussian_z2.subs(a, 4)-s.pi**s.Rational(3, 2)/4,
          'the new quotient energy has a strictly positive second-order coefficient')
    return {'initial_velocity':'(-y,x,0)exp(-|x|^2)',
            'q_initial':0, 'q_time_derivative':'-4z exp(-2|x|^2)',
            'M_short_time':'(pi^(3/2)/4)t^2+O(t^3) for every fixed nu>0',
            'meaning':'the no-swirl charge cannot be extended by omitting generated swirl work'}


def concentration_and_records():
    lam, nu, E, H, tbase, M, bill = s.symbols('lam nu E H tbase M bill', positive=True)
    A = lam**s.Rational(3, 2)/s.sqrt(E)
    mu = nu*lam/A
    exact(A*A/lam**3*E-1, 'all concentrated original data have exactly unit energy')
    exact(mu-nu*s.sqrt(E)/s.sqrt(lam), 'physical viscosity stays fixed while the base comparison viscosity decreases')
    physical_time = tbase/(A*lam)
    exact(physical_time-s.sqrt(E)*tbase/lam**s.Rational(5, 2), 'the entire selected Euler prefix fits the physical horizon')
    Dfactor = A*A*lam
    Qfactor = Dfactor**s.Rational(2, 3)
    exact(s.powsimp(Qfactor/(A*lam), force=True)-lam**s.Rational(1, 6)/E**s.Rational(1, 6),
          'the sufficient angular action grows despite the shrinking physical interval')
    qenergy = A*A*lam*M
    exact(qenergy-lam**4*M/E, 'the full initial relative-vorticity resource is not energy bounded')
    exact(s.diff(physical_time, lam)+s.Rational(5, 2)*s.sqrt(E)*tbase/lam**s.Rational(7, 2),
          'the physical concentration clock is correctly oriented')
    j = s.symbols('j', integer=True, positive=True)
    margin = 2**(j+1)-s.Rational(1, 2)-2**j
    exact(margin-(2**j-s.Rational(1, 2)), 'a fixed C1 margin preserves every finite record target')
    return {'scaling':'u_lambda(t,x)=A v_mu(A lambda t,lambda x), A=lambda^(3/2)/sqrt(E_U)',
            'physical_parameters':'initial energy1; fixed nu>0 and H>0',
            'base_viscosity':'mu=nu sqrt(E_U)lambda^(-1/2)',
            'original_threshold':'b_lambda=A lambda ||curl U||_infinity',
            'record_ratio':'unchanged; finite N chosen before lambda',
            'energy_loss':'(2mu/E_U) integral_0^T ||curl v_mu||_2^2 = O_T(mu)',
            'large_record_angular_action':'lambda^(1/6) E_U^(-1/6) times a strictly positive base-interval cost',
            'initial_quotient_energy':'lambda^4 M_U/E_U',
            'not_proved':'infinite records for one datum, positive Rhigh history, or arbitrary-data regularity'}


def main():
    print(json.dumps({'circle_geometry':circle_geometry(),
                      'quotient_equation':scalar_equation_and_axis_flux(),
                      'original_reserve':remaining_reserve(),
                      'swirl_generation':actual_swirl_generation(),
                      'actual_history_scaling':concentration_and_records(),
                      'new_Lean_certificate':False,
                      'arbitrary_R3_T3_history_payment':'OPEN'}, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
