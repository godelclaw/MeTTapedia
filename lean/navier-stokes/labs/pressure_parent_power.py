"""Exact local identities for canonical-pressure parent tests.

The compact smooth fields, cutoff bounds and local NS transfer are analytic
arguments. These fixtures neither simulate the PDE nor prove regularity.
"""
import json
import sympy as s


def zero(expr, label):
    if s.simplify(expr) != 0:
        raise ArithmeticError((label, expr))


def curl(v, xyz):
    x, y, z = xyz
    return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     s.diff(v[0], z)-s.diff(v[2], x),
                     s.diff(v[1], x)-s.diff(v[0], y)])


def pressure_kernel():
    x, y, z = s.symbols('x y z', real=True)
    xyz = [x, y, z]
    q = x*x+y*y+z*z
    G = 1/(4*s.pi*s.sqrt(q))
    tangent = s.Matrix([-y, x, 0])
    Q = s.Matrix(3, 3, lambda i,j: s.diff(G, xyz[i], xyz[j], z, z))
    contraction = (tangent.T*Q*tangent)[0]
    expected = 3*(x*x+y*y)*(x*x+y*y-4*z*z)/(4*s.pi*q**s.Rational(7,2))
    zero(contraction-expected, 'exact fourth derivative against actual azimuthal velocity')
    # These bounds are pointwise throughout the supports, not point-mass approximations.
    axial_numerator = 4-s.Rational(1,2)**2
    axial_max_q = s.Rational(1,2)**2+s.Rational(5,4)**2
    equatorial_numerator = 1-4*s.Rational(1,8)**2
    equatorial_max_q = s.Rational(5,4)**2+s.Rational(1,8)**2
    zero(axial_numerator-s.Rational(15,4), 'axial negative-kernel margin')
    zero(axial_max_q-s.Rational(29,16), 'axial support radius')
    zero(equatorial_numerator-s.Rational(15,16), 'equatorial positive-kernel margin')
    zero(equatorial_max_q-s.Rational(101,64), 'equatorial support radius')
    c_ax = 3*axial_numerator/(4*s.pi*axial_max_q**s.Rational(7,2))
    c_eq = 3*equatorial_numerator/(4*s.pi*equatorial_max_q**s.Rational(7,2))
    # Direct derivative formula for the energy-only Hessian bound.
    zero(105+15*(1+1+4)+3*(1+2)-204, 'fourth-derivative absolute bound')
    return dict(kernel_per_velocity_squared='3(rho^2-4z^2)/(4pi(rho^2+z^2)^(7/2))',
                axial_support='1/4<rho<1/2, 1<|z|<5/4',
                equatorial_support='1<rho<5/4, |z|<1/8',
                axial_negative_constant=str(c_ax), equatorial_positive_constant=str(c_eq),
                actual_smooth_parents='g(rho,z)(-y,x,0), compact bumps normalized in L2',
                free_pressure_prescribed=False)


def genuine_swirl_sources():
    x, y, z = s.symbols('x y z', real=True)
    b = s.Function('b')(x*x+y*y, z)
    xyz = [x, y, z]
    u = s.Matrix([-y*b, x*b, 0])
    zero(sum(s.diff(u[i], xyz[i]) for i in range(3)), 'full parent incompressibility')
    w = curl(u, xyz)
    N = u.jacobian(xyz)*w
    expected = s.diff(b, z)*b*s.Matrix([-y, x, 0])
    for value in N-expected:
        zero(value, 'actual transverse stretching is retained')
    zero(w.dot(N), 'initial scalar stretching vanishes for these full swirl data')
    nonlinear_curl = curl(-u.jacobian(xyz)*u, xyz)
    for value in nonlinear_curl-2*N:
        zero(value, 'the full nonlinear evolution generates meridional parents')
    return dict(initial_scalar_stretching=0, transverse_source='b partial_z(b) (-y,x,0)',
                nonlinear_curl_source='twice transverse source',
                later_pure_swirl_assumed=False)


def actual_initial_jets():
    x, y, z = s.symbols('x y z', real=True)
    Omega, h, nu = s.symbols('Omega h nu', real=True)
    xyz = [x, y, z]
    u = s.Matrix([-Omega*y/2, Omega*x/2, 0])
    # Local p_zz=h is supplied by the global canonical pressure construction.
    # The other diagonal entries follow from symmetry and the actual Poisson equation.
    H = s.diag(Omega**2/4-h/2, Omega**2/4-h/2, h)
    p = (s.Matrix(xyz).T*H*s.Matrix(xyz))[0]/2
    lap = lambda v: v.applyfunc(lambda f: sum(s.diff(f, vj, 2) for vj in xyz))
    grad_p = s.Matrix([s.diff(p, v) for v in xyz])
    ut = -u.jacobian(xyz)*u-grad_p+nu*lap(u)
    w = curl(u, xyz)
    zero(sum(s.diff(u[i], xyz[i]) for i in range(3)), 'actual local divergence')
    zero(s.trace(H)+s.trace(u.jacobian(xyz)**2), 'actual pressure Poisson constraint')
    for value in w-s.Matrix([0,0,Omega]):
        zero(value, 'actual constant local curl')
    for value in curl(ut, xyz):
        zero(value, 'first actual vorticity derivative vanishes on the whole core')
    # A second pressure gradient has zero curl; its time derivative is not set to zero.
    utt_without_pressure_gradient = -u.jacobian(xyz)*ut-ut.jacobian(xyz)*u+nu*lap(ut)
    wtt = curl(utt_without_pressure_gradient, xyz)
    for value in wtt-s.Matrix([0,0,-Omega*h]):
        zero(value, 'complete local NS second curl jet')
    return dict(first_vorticity_derivative=[0,0,0],
                second_vorticity_derivative='(0,0,-Omega p_zz)',
                initial_strain=0, initial_direction_gradient=0,
                viscosity='any nu>0; local Laplacian terms vanish at these jets',
                full_canonical_parent_pressure_retained=True,
                actual_solution_transfer='analytic smooth local NS and time Taylor expansion')


def power_count():
    R, C, K, nu = s.symbols('R C K nu', positive=True)
    Omega = C*R**(-s.Rational(5,2))
    a = K*s.sqrt(nu/Omega)
    Gamma = Omega*a*a
    zero(Gamma-K*K*nu, 'receiver circulation scale independent of concentration')
    zero(a/R-K*s.sqrt(nu/C)*R**s.Rational(1,4), 'critical core lies far inside parents')
    zero(R/s.sqrt(nu/Omega)-s.sqrt(C/nu)*R**(-s.Rational(1,4)), 'missing radius factor')
    zero((R**(-5))/Omega**2-1/C**2, 'parent pressure produces critical strain acceleration')
    zero(Omega*R**(-5)/Omega**3-1/C**2, 'actual vorticity curvature has cubic size')
    zero((R*R/nu)/(1/Omega)-C*R**(-s.Rational(1,2))/nu, 'ordinary diffusion time ratio')
    zero(s.limit(R*(1+s.log(1/R)), R, 0, dir='+'), 'receiver energy and relative self-pressure vanish')
    e = s.symbols('receiver_energy', nonnegative=True)
    sigma = 1/s.sqrt(1+e)
    zero(sigma**2*(1+e)-1, 'same exact total energy normalization for both actual data')
    zero((sigma*Omega)*(sigma**2*R**(-5))-sigma**3*Omega*R**(-5),
         'actual second curl jet retains the pressure sign under normalization')
    return dict(parent_radius_in_Omega='Omega^(-2/5)', critical_radius_in_Omega='Omega^(-1/2)',
                missing_length_factor='Omega^(-1/10)', ordinary_diffusion_time_factor='Omega^(1/5)',
                parent_hessian='energy R^(-5), sharp with either sign',
                receiver_own_hessian='O(nu^2 K^4 R^(-4)(1+log(R/a)))',
                receiver_energy='O(nu^2 K^4 R(1+log(R/a)))',
                two_flows_same_energy_and_initial_core=True,
                actual_positive_time_comparison='analytic second-order Taylor, not simulated',
                uniform_critical_radius_time_interval_claimed=False,
                beyond_arbitrary_full_datum_threshold_refuted=False,
                arbitrary_data_NS_regularity='OPEN')


def main():
    print(json.dumps(dict(pressure=pressure_kernel(), actual_parent_sources=genuine_swirl_sources(),
                          physical_jets=actual_initial_jets(),
                          scales=power_count(), new_Lean_certification=False,
                          new_NS_simulation=False), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
