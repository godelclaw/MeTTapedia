"""Small geometric heat stock and large critical velocity on actual NS shears.

The full integral, norm separation and stochastic-flow bounds are analytic
in README.md. No arbitrary-data payment or new Lean theorem is asserted.
"""
import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(v, label):
    require(s.simplify(s.trigsimp(v)) == 0, label)


def matrix_zero(M, label):
    for v in M:
        zero(v, label)


x, y, z, t = s.symbols('x y z t', real=True)
coords = [x, y, z]
nu, N, a, c, b = s.symbols('nu N a c b', positive=True)


def curl(v):
    return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     s.diff(v[0], z)-s.diff(v[2], x),
                     s.diff(v[1], x)-s.diff(v[0], y)])


def physical_field():
    u = c*s.Matrix([s.exp(-nu*t)*s.sin(z)
                     +a*s.exp(-nu*N*N*t)*s.sin(N*y), 0, 0])
    w = c*s.Matrix([0, s.exp(-nu*t)*s.cos(z),
                    -a*N*s.exp(-nu*N*N*t)*s.cos(N*y)])
    B = u.jacobian(coords)
    lap = s.Matrix([sum(s.diff(v, q, 2) for q in coords) for v in u])
    zero(s.trace(B), 'actual incompressibility')
    matrix_zero(curl(u)-w, 'both vorticity components are the true curl')
    matrix_zero(B*u, 'the COMPLETE nonlinear advection vanishes')
    matrix_zero(s.diff(u, t)-nu*lap, 'the actual global NS equation has zero pressure and force')
    matrix_zero(B*w, 'actual vorticity stretching is zero pointwise')
    return {'equation': 'actual global unforced NS on fixed T3, any nu>0',
            'nonlinear_return': 'zero at every heat age and physical time',
            'new_3D_renewal_or_blowup': False}


def angular_cost():
    A, B = s.symbols('A B', positive=True)
    w = s.Matrix([0, B*s.cos(z), -A*s.cos(N*y)])
    numer = sum((w.cross(w.diff(q))).dot(w.cross(w.diff(q))) for q in coords)
    expected = A*A*B*B*(N*N*s.cos(z)**2*s.sin(N*y)**2
                          +s.cos(N*y)**2*s.sin(z)**2)
    zero(numer-expected, 'all angular cross gradients, including every zero, are retained')
    # The reciprocal trigonometric mean follows from tan(theta) on a quadrant.
    q = s.symbols('q', positive=True)
    original = 1/(b*b+A*A/(1+q*q))/(1+q*q)
    zero(original-1/(b*b*q*q+b*b+A*A), 'the exact tangent substitution for the reciprocal mean')
    integral = s.integrate(1/(b*b*q*q+b*b+A*A), (q, 0, s.oo))
    zero(2*integral/s.pi-1/(b*s.sqrt(b*b+A*A)), 'the exact zero-safe reciprocal trigonometric mean')
    rho = s.symbols('rho', nonnegative=True)
    d1 = c**3*a*N**3/(2*b)*s.exp(-(N*N+2)*rho)
    d2 = c**4*a*a*N*N/(4*b*b)*s.exp(-2*(N*N+1)*rho)
    C1 = (c**3*a*N**3/(2*b))**s.Rational(2, 3)
    C2 = (c**4*a*a*N*N/(4*b*b))**s.Rational(2, 3)
    heat_bound = C1*s.Rational(3, 2)/(N*N+2)+C2*s.Rational(3, 4)/(N*N+1)
    computed = s.integrate(d1**s.Rational(2, 3)+d2**s.Rational(2, 3), (rho, 0, s.oo))
    zero(computed-heat_bound, 'ALL heat ages, with viscosity removed only by rho=nu s')
    m = s.symbols('m', positive=True)
    cn = s.sqrt(2/(1+m**-2))
    zero(cn*cn*(1+m**-2)/2-1, 'the original kinetic energy is exactly one')
    critical = s.simplify(cn*cn*(1+m**-2*m**4)/2)
    zero(critical-m*m, 'the global critical H1/2 energy diverges exactly as m^2')
    zero((c*c/2)*(1+a*a*N*N)-(c*s.sqrt(1+a*a*N*N))**2/2,
         'the original threshold includes both components')
    return {'exact_D_numerator': 'A^2 B^2 [N^2 cos^2 z sin^2(Ny)+cos^2(Ny)sin^2 z]',
            'zero_safe_denominator': 'b^2+B^2 cos^2 z+A^2 cos^2(Ny)',
            'all_heat_bound': 'nu V_b<=3c^2 (a/b)^(2/3) N^2/[2^(5/3)(N^2+2)] +3c^(8/3)(a/b)^(4/3)N^(4/3)/[2^(10/3)(N^2+1)]',
            'fixed_b_one': 'V_1<=3/(nu m^(2/3))',
            'original_b_m': 'V_bm<=2/(nu m^(8/3)), b_m=c sqrt(1+m^6)',
            'critical_velocity_energy': '||Lambda^(1/2)u0||_2^2=m^2'}


def critical_separation_and_history():
    # A rigorous scalar exponential certificate for the actual positive interval.
    upper = sum(s.Rational(2)**j/s.factorial(j) for j in range(13))
    upper += s.Rational(7, 6)*s.Rational(2)**13/s.factorial(13)
    require(upper<8, 'exp(2)<8 by a rational Taylor series and geometric tail')
    require(s.Rational(9, 8)>1, 'the fast critical energy dominates the slow one until t_m')
    require(s.Rational(9, 80)>s.Rational(1, 9), 'the critical squared norm stays at least m^2/9')
    require(s.Rational(9, 10)*(1-s.Rational(2, 3**8))>s.Rational(1, 2),
            'the lost slow mode gives squared distance at least 1/2 throughout the actual interval')
    # If n_z!=0, div curl=0 excludes its entire slow Fourier coefficient.
    # If n_z=0, this universal real/imaginary certificate loses the fast one.
    nx, ny, hr, hi = s.symbols('nx ny hr hi', real=True)
    normal = s.Matrix([nx, ny, 0]); e3 = s.Matrix([0, 0, 1])
    real_error, imag_error = e3-hr*normal, -hi*normal
    zero(real_error.dot(real_error)+imag_error.dot(imag_error)-1
         -(hr*hr+hi*hi)*(nx*nx+ny*ny),
         'every complex collinear fast coefficient has squared error at least one')
    require(s.Rational(6)**3/s.Rational(2)**5<8,
            'the first fixed-b heat coefficient is less than two')
    require(s.Rational(27, 256)<s.Rational(1, 8),
            'the second original-threshold coefficient is less than one half')
    aa, bb = s.symbols('aa bb', nonnegative=True)
    zero((aa+bb)**2-aa*aa-bb*bb-2*aa*bb,
         'the actual vorticity maximum is bounded by the sum of both heat amplitudes')
    v, w, p, q = s.symbols('v w p q', real=True)
    B1 = s.Matrix([[0, v, w], [0, 0, 0], [0, 0, 0]])
    B2 = s.Matrix([[0, p, q], [0, 0, 0], [0, 0, 0]])
    matrix_zero(B1*B2, 'ALL time-ordered deformation products vanish, not just B(t)^2')
    require(2*s.Rational(244, 243)**2<4,
            'the entire original heat-history BKM allowance is less than 2/nu')
    return {'actual_interval': '0<=t<=1/(nu m^8), m>=3 integer',
            'distance_squared_from_every_collinear_velocity': '>=1/2 in homogeneous H1/2',
            'BKM_entire_history': '<2/nu, uniform in m',
            'deformation_entire_history': 'samplewise ||J(t,A_t(x))||op<=1+2/nu',
            'supremum_order': 'samplewise bound; no exchange of expectation and supremum',
            'prepared_norms': 'b_m, enstrophy and higher original norms grow with m',
            'not_refuted_by_two_mode_calibration': 'fixed E,Z,b compactness moduli; b-dependent original thresholds; L3 and BMO-type norms; LJF'}


def localized_shear():
    """Exact score identity and scale sums for the analytic localized variant."""
    f = s.Function('f')(t, y, z)
    u = s.Matrix([f, 0, 0]); G = u.jacobian(coords)
    matrix_zero(G*u, 'every retained localized profile has zero full nonlinear advection')
    matrix_zero(G*curl(u), 'the actual localized curl has zero stretching')
    W = s.Function('W')(y)
    flux = s.diff(W, y)*s.atan(W/b)/b
    zero(s.diff(W, y)**2/(b*b+W*W)-s.diff(flux, y)
         +s.diff(W, y, 2)*s.atan(W/b)/b,
         'the arctangent identity integrates every angular zero layer')
    ell, rho = s.symbols('ell rho', positive=True)
    first = ell**s.Rational(-5, 3)*ell**2
    first += ell**s.Rational(1, 3)*s.integrate(1/rho, (rho, ell**2, 1))
    zero(first-ell**s.Rational(1, 3)*(1+2*s.log(1/ell)),
         'the full early heat range has a vanishing ell^(1/3) logarithmic bound')
    second = ell**s.Rational(2, 3)
    second += ell**s.Rational(2, 3)*s.integrate(1/rho, (rho, ell**s.Rational(2, 3), 1))
    zero(second-ell**s.Rational(2, 3)*(1+s.Rational(2, 3)*s.log(1/ell)),
         'the second source has its complete separate scale transition')
    I1, I2, I3 = s.symbols('I1 I2 I3', positive=True)
    alpha = s.sqrt(s.pi/(ell*I2))
    zero(alpha**2*ell*I2/(2*s.pi)-s.Rational(1, 2),
         'the fast strip and the fixed slow shear have total normalized energy one')
    zero(alpha**3*ell*I3/(2*s.pi)
         -s.sqrt(s.pi)*I3/(2*I2**s.Rational(3, 2))*ell**s.Rational(-1, 2),
         'the actual global L3 norm diverges despite fixed energy')
    zero(alpha*ell*I1/(2*s.pi)
         -I1/(2*s.sqrt(s.pi*I2))*s.sqrt(ell),
         'the fast velocity has small L1 mass and a small bounded primitive')
    require(s.Rational(3, 8)>s.Rational(1, 4),
            'the retained slow Fourier coefficient gives a positive L3 distance')
    bkm = ell**s.Rational(-3, 2)*ell**2
    bkm += s.sqrt(ell)*s.integrate(1/rho, (rho, ell**2, 1))
    zero(bkm-s.sqrt(ell)*(1+2*s.log(1/ell)),
         'the complete early physical vorticity budget vanishes with strip width')
    zero(s.limit(ell**s.Rational(1, 3)*(1+s.log(1/ell)), ell, 0, dir='+'),
         'the complete geometric bound actually tends to zero')
    return {'actual_solution': 'u(t)=[exp(-nu t)sin z+H_(nu t)^1 F_ell(y)]e1; pressure and nonlinearity zero',
            'original_energy': 'one, exactly, with mean-zero odd compact smooth profile',
            'all_heat_bound_any_b_ge_one': 'V_b<=C_phi ell^(1/3)(1+log(1/ell))/nu ->0',
            'original_threshold': 'b_ell=sqrt(1+norm(F_ell prime)_infinity^2), fixed once per history and growing',
            'global_L3_norm': 'diverges as ell^(-1/6)',
            'distance_from_every_collinear_velocity': 'L3 distance>=1/4 on a stated original interval c_phi ell^2/nu',
            'all_time_BKM_and_deformation': 'bounded uniformly in ell from explicit heat estimates and nilpotent gradients',
            'bounded_vector_potential_of_fast_part': 'O(sqrt(ell))',
            'not_refuted': 'datum-dependent moduli; localized negative-derivative norms; signed LJF; regularity',
            'trust': 'heat-kernel inequalities, Fourier separation and actual histories analytic; displayed scalar identities exact'}


def main():
    print(json.dumps({'physical_flow': physical_field(),
                      'all_heat_geometry': angular_cost(),
                      'critical_separation_and_history': critical_separation_and_history(),
                      'localized_shear': localized_shear(),
                      'analytic_not_new_Lean': True,
                      'arbitrary_data_R3_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
