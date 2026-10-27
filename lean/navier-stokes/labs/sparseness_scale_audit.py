"""Exact scale tests for the analytic-sparseness continuation route.

Sources: Bradshaw--Farhat--Grujic, arXiv:1704.05546v4, Theorems 19/26;
Grujic, arXiv:2511.00725v3, Theorem 4.6 and Remark 5.1. The tests retain
the missing dynamic sparseness assumption and the intense tube's length.
They are not a proof of the PDE theorems or an unforced blowup construction.
The helical heat fixture is an actual smooth unforced NS solution.
"""

import json

import sympy as s


def zero(expr, label):
    if s.simplify(expr) != 0:
        raise ArithmeticError((label, expr))


def contraction_constants():
    M = s.Rational(65, 64)
    lam = 1 / (2 * M)
    interior = s.Rational(15, 16)
    harnack = (1 + interior) / (1 - interior)
    contraction = ((harnack - 1) * M + s.Rational(1, 2)) / harnack
    zero(lam - s.Rational(32, 65), 'same signed-component cutoff')
    zero(harnack - 31, 'Poisson kernel Harnack ratio')
    zero(contraction - s.Rational(991, 992), 'strict analytic contraction')
    if not (contraction < 1 and s.Rational(3, 4) < interior**3):
        raise ArithmeticError('contraction or compatible 3D density failed')
    if not s.Rational(3, 4) * (1 + lam) > 1:
        raise ArithmeticError('negative Sobolev lemma density restriction failed')
    return dict(M=str(M), cutoff=str(lam), line_density_strictly_below=str(interior),
                contraction=str(contraction), compatible_volume_density='3/4',
                status='nonsharp Poisson/Harnack variant, not the paper constants')


def fixed_energy_scales():
    A, nu = s.symbols('A nu', positive=True)
    omega = A**5
    core = A**(-2)
    analytic = s.sqrt(nu / omega)
    zero(core - omega**(-s.Rational(2, 5)), 'prepared core saturates 2/5 exponent')
    zero(core / analytic - s.sqrt(A / nu), 'critical radius loses to prepared core')
    zero(omega**2 * core**5 - 1, 'fixed velocity energy scaling')
    zero(omega * core**s.Rational(5, 2) - 1, 'fixed curl H-minus-one scaling')
    zero(s.Rational(1, 2) - s.Rational(2, 5) - s.Rational(1, 10),
         'missing one-tenth exponent in LENGTH')
    return dict(energy_exponent=0, initial_vorticity='A^5', core_width='A^-2',
                critical_radius='sqrt(nu)*A^-5/2',
                core_over_critical='sqrt(A/nu)', missing_length_gain='Omega^-1/10',
                implication='an original-data threshold must retain prepared concentration',
                not_claimed='a counterexample at later escape levels of one datum')


def tube_geometry():
    a, R, z = s.symbols('a R z', positive=True)
    # Integrate spherical cross sections outside the centered axial cylinder.
    outside = 2 * s.integrate(s.pi * (R**2 - z**2 - a**2),
                              (z, 0, s.sqrt(R**2 - a**2)))
    ball = 4 * s.pi * R**3 / 3
    zero(outside / ball - (1 - (a / R)**2)**s.Rational(3, 2),
         'ball fraction outside a cylinder, 0<a<=R')
    omega, circulation, nu = s.symbols('Omega Gamma nu', positive=True)
    core = s.sqrt(circulation / (s.pi * omega))
    analytic = s.sqrt(nu / omega)
    zero(core / analytic - s.sqrt(circulation / (s.pi * nu)),
         'critical exponent does not settle the circulation/viscosity constant')
    # Volume ~ length * width^2. No fixed intense length is inferred from
    # the macroscopic radius of an otherwise weak vortex ring.
    b, ell_exp = s.symbols('b ell_exp', real=True)
    width_exp = (b - ell_exp) / 2
    zero(width_exp.subs({b: s.Rational(3, 2), ell_exp: 0}) - s.Rational(3, 4),
         'weak-L3/2 volume plus fixed intense length')
    zero(width_exp.subs({b: s.Rational(3, 2), ell_exp: s.Rational(1, 2)})
         - s.Rational(1, 2), 'shrinking intense tip leaves only critical width')
    phi, volume_const, length = s.symbols('phi C length', positive=True)
    width = s.sqrt(volume_const * phi / (omega * length))
    zero(width / analytic - s.sqrt(volume_const * phi / (nu * length)),
         'logarithmic gain must also retain the intense axial length')
    return dict(centered_infinite_cylinder_density='1-(1-(a/R)^2)^(3/2), R>=a',
                best_centered_line_density='min(a/R,1), transverse direction',
                fixed_circulation_core_over_analytic='sqrt(Gamma/(pi*nu))',
                volume_model='V ~ intense_length * core_width^2',
                weak_L3_over_2_fixed_length_width='Omega^-3/4',
                weak_L3_over_2_length_Omega_minus_half_width='Omega^-1/2',
                improved_volume_width_over_analytic='sqrt(C*phi/(nu*intense_length))',
                scope='kinematic cylinder/tube tests; actual evolving geometry is an obligation')


def viscous_helical_fixture():
    x, y, z, t = s.symbols('x y z t', real=True)
    nu, k, a = s.symbols('nu k a', positive=True)
    xyz = (x, y, z)
    u = s.Matrix([a*s.exp(-nu*k*k*t)*s.sin(k*z),
                  a*s.exp(-nu*k*k*t)*s.cos(k*z), 0])
    lap = u.applyfunc(lambda f: sum(s.diff(f, q, 2) for q in xyz))
    nonlinear = u.jacobian(xyz) * u
    curl = s.Matrix([s.diff(u[2], y)-s.diff(u[1], z),
                     s.diff(u[0], z)-s.diff(u[2], x),
                     s.diff(u[1], x)-s.diff(u[0], y)])
    zero(sum(s.diff(u[j], xyz[j]) for j in range(3)), 'incompressibility')
    for j in range(3):
        zero(nonlinear[j], 'zero advective term in the exact NS fixture')
        zero(s.diff(u[j], t)-nu*lap[j], 'positive-viscosity NS with constant pressure')
        zero(curl[j]-k*u[j], 'actual vorticity')
    n, rho = s.symbols('n rho', positive=True)
    complex_peak = curl[1].subs({nu: n**-2, k: n, a: 1/n, t: 1, z: s.I*rho})
    zero(complex_peak - s.exp(-1)*s.cosh(n*rho), 'normalization test at nu=1/n^2')
    c = s.symbols('c', positive=True)
    zero(complex_peak.subs(rho, c/n)-s.exp(-1)*s.cosh(c),
         'sqrt(nu) analytic width keeps a uniform complex bound')
    return dict(domain='fixed 2pi torus with positive integer k',
                velocity='a exp(-nu k^2 t)(sin(kz),cos(kz),0)',
                actual_unforced_NS=True, pressure='constant',
                initial_max_component_vorticity='1 at a=1/n,k=n,nu=1/n^2',
                complex_component_at_t_one='exp(-1)cosh(n*rho)',
                complex_component_at_rho_c_sqrt_nu='exp(-1)cosh(c)',
                implication='a viscosity-uniform complex bound needs the sqrt(nu) radius factor',
                not_claimed='a refutation of a theorem with viscosity-dependent constants')


def amplifying_dense_NS_initial_jet():
    x, y, z = s.symbols('x y z', real=True)
    A, nu, eps = s.symbols('A nu eps', positive=True)
    xyz = (x, y, z)
    u = A*s.Matrix([s.sin(y), s.sin(z), s.sin(x)])
    curl = s.Matrix([s.diff(u[2], y)-s.diff(u[1], z),
                     s.diff(u[0], z)-s.diff(u[2], x),
                     s.diff(u[1], x)-s.diff(u[0], y)])
    zero(sum(s.diff(u[j], xyz[j]) for j in range(3)), 'cyclic datum is divergence free')
    lap = curl.applyfunc(lambda f: sum(s.diff(f, q, 2) for q in xyz))
    # Curl of the actual NS equation: pressure drops out, with no applied force.
    curl_t = nu*lap-curl.jacobian(xyz)*u+u.jacobian(xyz)*curl
    at_zero = {x: 0, y: 0, z: 0}
    for j in range(3):
        zero(curl[j].subs(at_zero)+A, 'each signed component starts at its global maximum')
        zero(-curl_t[j].subs(at_zero)-A*(A-nu), 'positive actual initial growth if A>nu')
        for q in xyz:
            zero(s.diff(curl[j], q).subs(at_zero), 'zero initial angular derivative at the peak')
    phi = s.sqrt(eps**2+curl.dot(curl))
    phi_t = curl.dot(curl_t)/phi
    passive_t = nu*sum(s.diff(phi, q, 2) for q in xyz)-s.Matrix(
        [s.diff(phi, q) for q in xyz]).dot(u)
    beta_t = ((phi_t-passive_t)/phi).subs(at_zero)
    zero(beta_t-3*A**3/(eps**2+3*A**2), 'actual amplification over the passive scalar is positive')
    omega, c = s.symbols('Omega c', positive=True)
    radius = c*s.sqrt(nu/omega)
    relative_variation = 2*A*radius/omega
    zero(relative_variation.subs(omega, A)-2*c*s.sqrt(nu/A),
         'short-time gradient continuity controls density near every actual peak')
    zero((2*c*s.sqrt(nu/A)).subs(A, 64*c*c*nu)-s.Rational(1, 4),
         'every smaller critical ball is full above three quarters of the maximum')
    return dict(domain='fixed 2pi torus', velocity_datum='A(sin y,sin z,sin x)',
                actual_NS_initial_jet=True,
                initial_max_component_vorticity='A',
                negative_component_growth_at_origin='A(A-nu)>0 for A>nu',
                beta_growth_at_origin='3A^3/(epsilon^2+3A^2)>0',
                actual_history_transfer='local smooth NS existence and C1 vorticity continuity, analytic',
                short_time_gradient_bound='2A for each component; actual Omega(t)>A',
                critical_radius='c sqrt(nu/Omega(t))',
                density_condition='A>=64c^2nu and A>nu',
                signed_component_on_entire_critical_ball='at least (3/4)Omega(t) at any attained component peak',
                refuted='positive beta or growth beyond the initial vorticity alone forces critical sparseness',
                not_refuted='sparseness after crossing a larger threshold fixed from the full original datum')


def main():
    report = dict(contraction=contraction_constants(), energy_scaling=fixed_energy_scales(),
                  tube_geometry=tube_geometry(), helical_NS=viscous_helical_fixture(),
                  amplifying_NS_jet=amplifying_dense_NS_initial_jet(),
                  dynamic_gap='supply critical-scale signed-component sparseness at later renewed peaks',
                  PDE_sources_imported_as_Lean_theorems=False)
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
