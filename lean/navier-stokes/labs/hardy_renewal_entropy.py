"""Exact local calculus for signed Hardy/BMO renewal accounting.

The CLMS endpoint estimate, its periodic maximal-function proof and the
space-time entropy law are analytic arguments, not certified by this
finite-jet checker. No arbitrary-data coherence or sparseness is assumed
to follow from these identities.
"""

import json

import sympy as s


def zero(expr, label):
    if s.simplify(expr) != 0:
        raise ArithmeticError((label, expr))


def entropy_jet():
    r, B = s.symbols('r B', positive=True)
    F = r*s.log(r/B)-r+B
    zero(s.diff(F, r)-s.log(r/B), 'gradient coefficient above threshold')
    zero(s.diff(F, r, 2)-1/r, 'radial diffusion coefficient')
    zero(F.subs(r, B), 'zero value at threshold')
    zero(s.diff(F, r).subs(r, B), 'continuous zero gradient at threshold')
    a, b, c = s.symbols('a b c', positive=True)
    w = s.Matrix([a, b, c])
    mag = s.sqrt(w.dot(w))
    xi = w/mag
    E = mag*s.log(mag/B)-mag+B
    hess = s.hessian(E, [a, b, c])
    expected = xi*xi.T/mag+s.log(mag/B)*(s.eye(3)-xi*xi.T)/mag
    for e in hess-expected:
        zero(e, 'full tensor Hessian retains direction diffusion')
    g = s.Matrix(s.symbols('g1:4', real=True))
    radial = xi.dot(g)
    direction = (g-xi*radial)/mag
    zero((g.T*hess*g)[0]-(radial**2/mag+mag*s.log(mag/B)*direction.dot(direction)),
         'radial plus angular dissipation')
    lam = s.symbols('lam', positive=True)
    zero((lam**2*r)*s.log((lam**2*r)/(lam**2*B))-lam**2*r+lam**2*B-lam**2*F,
         'datum threshold scales with the vorticity')
    if F.subs({r: B}) != 0:
        raise ArithmeticError('prepared state is not charged')
    return dict(entropy_above_B='r log(r/B)-r+B', entropy_below_B=0,
                initial_entropy_when_B_bounds_initial_vorticity=0,
                observer='xi log_+(|omega|/B)',
                diffusion='1_(r>B)[|grad r|^2/r+r log(r/B)|grad xi|^2]',
                threshold_surface_delta=False,
                scaling_of_spatial_integral='lambda^-1 under R3 concentration or domain rescaling',
                fixed_torus_replication_conflated_with_concentration=False,
                algebraic_sparseness_gain_proved=False)


def physical_and_averaged_sources():
    x, y, z = s.symbols('x y z', real=True)
    X = [x, y, z]
    u = s.Matrix([s.sin(y), s.sin(z), s.sin(x)])
    Du = u.jacobian(X)

    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])

    w = curl(u)
    N = Du*w
    transport = w.jacobian(X)*u
    curl_B = -curl(Du*u)  # curl removes the actual Leray pressure gradient
    for e in curl_B+transport-N:
        zero(e, 'actual material vorticity source')
    for i in range(3):
        flux = u[i]*w
        zero(sum(s.diff(flux[j], X[j]) for j in range(3))-N[i],
             'divergence-free times gradient pairing')
        mean = s.integrate(N[i], *[(a, -s.pi, s.pi) for a in X])
        zero(mean, 'signed component source has zero mean')
    # An allowed order-zero output multiplier -Id preserves energy
    # cancellation but changes the physical-u material source. This is
    # a structural test, not Tao's particular blowup operator or solution.
    R = -curl_B+transport-N
    for e in R+2*curl_B:
        zero(e, 'residual left by sign-reversed output multiplier')
    for e in R.subs({x: 0, y: 0, z: 0})-s.Matrix([2, 2, 2]):
        zero(e, 'nonzero averaged-source residual')
    return dict(signed_component_source='(-cos x cos y,-cos y cos z,-cos z cos x)',
                component_means=[0, 0, 0],
                CLMS_product_bound_survives_solenoidal_averaged_flows=True,
                averaged_material_residual='curl(B_tilde-B)(u,u)',
                sign_multiplier_fixture_residual_at_origin=[2, 2, 2],
                fixture_is_Tao_blowup_operator=False,
                residual_Hardy_estimate_claimed=False)


def actual_initial_activation():
    x, y, z = s.symbols('x y z', real=True)
    A, nu = s.symbols('A nu', positive=True)
    X = [x, y, z]
    u = A*s.Matrix([s.sin(y), s.sin(z), s.sin(x)])
    w = -A*s.Matrix([s.cos(z), s.cos(x), s.cos(y)])
    r = s.sqrt(w.dot(w))
    N = u.jacobian(X)*w
    rate = N-w.jacobian(X)*u+nu*w.applyfunc(lambda f: sum(s.diff(f, q, 2) for q in X))
    at0 = {x: 0, y: 0, z: 0}
    B = s.sqrt(3)*A
    a = A/(2*s.sqrt(3))
    v = s.sqrt(3)*A*(A-nu)
    qnl = s.sqrt(3)*A**2
    zero((w.dot(rate)/r).subs(at0)-v, 'actual viscous radial amplification at an initial maximum')
    zero((w.dot(N)/r).subs(at0)-qnl, 'signed source at that maximum')
    for e in s.hessian(r, X).subs(at0)+2*a*s.eye(3):
        zero(e, 'spatial peak curvature')
    for e in (w/r).jacobian(X).subs(at0):
        zero(e, 'direction derivative initially zero at the maximum')
    zero(qnl-v-6*nu*a, 'viscosity pays the leading activation deficit')
    Y = s.symbols('Y', nonnegative=True)
    zero(s.integrate(Y**2*(1-Y**2)**2, (Y, 0, 1))-s.Rational(8, 105),
         'quadratic entropy integrated over a birth ball')
    zero(s.integrate(Y**2*(1-Y**2), (Y, 0, 1))-s.Rational(2, 15),
         'source pairing integrated over a birth ball')
    zero(s.Rational(7, 2)*s.Rational(16, 105)-s.Rational(8, 15),
         'entropy derivative leading coefficient')
    zero(s.Rational(16, 5)/s.Rational(8, 15)-6,
         'radial diffusion leading coefficient')
    return dict(data='A(sin y,sin z,sin x), A>nu', entropy_threshold='B=sqrt(3) A',
                peak_radial_rate=str(v), spatial_quadratic_coefficient=str(a),
                growing_initial_maxima=4,
                entropy_leading='64 pi v^(7/2)/(105 B a^(3/2)) t^(7/2)',
                per_peak_source_leading='8 pi qnl v^(5/2)/(15 B a^(3/2)) t^(5/2)',
                per_peak_radial_diffusion_leading='16 pi v^(5/2)/(5 B sqrt(a)) t^(5/2)',
                per_peak_direction_diffusion_order='O(t^(7/2))',
                PDE_Taylor_transfer='analytic on the actual local NS solution',
                history_kept_in_a_closed_finite_mode_system=False,
                arbitrary_larger_full_datum_threshold_refuted=False)


def main():
    print(json.dumps(dict(entropy=entropy_jet(), source=physical_and_averaged_sources(),
                          actual_activation=actual_initial_activation(),
                          dynamic_original_data_observer_bound='OPEN',
                          volume_to_critical_slice_bridge='OPEN',
                          full_periodic_CLMS_Lean_certification='NOT YET'),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
