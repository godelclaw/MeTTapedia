"""Exact identities for curl-consistent pinched cores and a flux barrier.

The smooth periodic cutoff, uniform integral bounds, local NS transfer
and divergence theorem are analytic inputs described in the lab catalogue.
The checker does not construct an NS trajectory, prove late-time coherence,
or refute the full Moffatt--Kimura conditional scenario theorem. It tests
the weaker volume-to-width inference and retains generated parent motion.
"""

import json

import sympy as s


def zero(expr, label):
    if s.simplify(expr) != 0:
        raise ArithmeticError((label, expr))


def physical_core(p):
    r, z, eps, a0, G, nu = s.symbols('r z eps a0 G nu', positive=True)
    q = a0**2*(eps**2+s.sin(z)**(2*p))
    V = G*(1-s.exp(-r*r/q))/(2*s.pi*r)
    W = G*s.exp(-r*r/q)/(s.pi*q)
    c = s.diff(q, z)/(2*q)
    zero(s.diff(V, r)+V/r-W, 'actual axial curl')
    zero(-s.diff(V, z)-c*r*W, 'actual radial return component')
    zero(s.diff(c*r*W, r)+c*W+s.diff(W, z), 'solenoidality of the actual curl')
    chi = s.Function('chi')(r)
    zero(s.diff(chi*V, r)+chi*V/r-chi*W-s.diff(chi, r)*V,
         'outer cutoff vorticity is retained')
    zero(-s.diff(chi*V, z)+chi*s.diff(V, z), 'cutoff radial component')
    omega = s.Matrix([-s.diff(V, z), 0, s.diff(V, r)+V/r])
    Du = s.Matrix([[0, -V/r, 0], [s.diff(V, r), 0, s.diff(V, z)], [0, 0, 0]])
    stretch = Du*omega
    zero(omega.dot(stretch), 'zero initial scalar self-stretching')
    zero(stretch[1]-V*s.diff(V, z)/r, 'nonzero transverse stretching is not discarded')
    zero(s.diff(V*V/r, z)-2*stretch[1], 'full nonlinear curl generates an extra parent')
    zero(s.diff(V*V, r)/r-2*V*s.diff(V, r)/r, 'actual pressure Poisson source')
    lapW = s.diff(W, r, 2)+s.diff(W, r)/r+s.diff(W, z, 2)
    peak_rate = s.simplify(nu*s.limit(lapW, r, 0, dir='+').subs(z, 0))
    q2 = s.diff(q, z, 2).subs(z, 0)
    zero(peak_rate+nu*G*(4+q2)/(s.pi*a0**4*eps**4), 'positive-viscosity initial peak jet')
    return dict(profile_order=p, squared_radius='a0^2(eps^2+sin(s)^(2p))',
                axial_curl='Gamma exp(-r^2/q)/(pi q)',
                radial_curl='(q_s/(2q)) r omega_s',
                cutoff_curl='chi omega + chi_r V e_s',
                initial_peak_rate=str(peak_rate),
                initial_scalar_stretching=0,
                nonlinear_parent_source='2V V_s/r e_theta',
                pressure='actual periodic Leray projection, not an imposed force',
                later_pure_swirl_assumed=False)


def scale_and_coherence():
    p = s.symbols('p', positive=True, integer=True)
    volume_exp = 1+1/(2*p)
    angle_exp = 1-1/p
    zero(volume_exp.subs(p, 1)-s.Rational(3, 2), 'weak-critical volume at p=1')
    zero(volume_exp.subs(p, 2)-s.Rational(5, 4), 'stronger-than-log volume at p=2')
    zero(angle_exp.subs(p, 1), 'sharp-core angle does not decay')
    zero(angle_exp.subs(p, 2)-s.Rational(1, 2), 'flatter-core intense angle decreases')
    lower_c = s.Rational(3, 16)*s.Rational(1, 2)/(1+s.Rational(5, 8)**2)
    if not lower_c > s.Rational(1, 16):
        raise ArithmeticError('cube direction slope lower bound')
    high_fraction = 1/(1+s.Rational(5, 8)**2)*(1-s.Rational(1, 32))
    zero(high_fraction-s.Rational(62, 89), 'the coherence cube lies INSIDE intense vorticity')
    if not high_fraction > s.Rational(2, 3) > s.Rational(32, 65):
        raise ArithmeticError('intense coherence cube threshold')
    zero(s.Rational(1, 2)*s.Rational(1, 16)*s.Rational(1, 16)/2
         - s.Rational(1, 1024), 'mean direction oscillation lower coefficient')
    Om, G, phi = s.symbols('Omega Gamma phi', positive=True)
    width = s.sqrt(G/(s.pi*Om))
    zero(s.sqrt(phi/Om)/width-s.sqrt(s.pi*phi/G), 'improved-volume proposed radius/actual width')
    nu, c = s.symbols('nu c', positive=True)
    zero(c*s.sqrt(nu/Om)/width-c*s.sqrt(s.pi*nu/G), 'critical radius constant retains circulation')
    return dict(high_volume_exponent='1+1/(2p)', core_width_exponent='1/2',
                axial_length_epsilon_exponent='1/p', intense_angle_epsilon_exponent='1-1/p',
                p1_weighted_BMO_lower='a0/[1024 phi(a0 eps/8)]',
                coherence_lower_bound_is_inside_high_set=True,
                p2_global_weighted_BMO_bound_claimed=False,
                improved_radius_over_actual_width='sqrt(pi phi(Omega)/Gamma)',
                critical_radius_over_actual_width='c sqrt(pi nu/Gamma)',
                full_original_datum_allowance_refuted=False)


def circular_covector_transport():
    X, Y, z = s.symbols('X Y s', real=True)
    R = s.symbols('R', positive=True)
    b = s.Function('b')(X*X+Y*Y, z)
    d = 1-X/R
    # Columns of D Phi in the physical (e_r,e_theta,e_z) frame.
    D = s.Matrix([[0, -1, 0], [d, 0, 0], [0, 0, 1]])
    U = s.Matrix([0, -Y*b, X*b])  # reference coordinates (s,X,Y)
    raw = s.Matrix([Y*b, 0, X*b])
    for value in D.T*raw-U:
        zero(value, 'transport the velocity COVECTOR')
    zero(D.det()-d, 'fixed tubular chart Jacobian')
    Bref = s.Matrix([s.diff(X*b, X)+s.diff(Y*b, Y), -s.diff(X*b, z), -s.diff(Y*b, z)])
    Bphys = s.Matrix([R*s.diff(raw[2], z)/(R-X),
                      s.diff(raw[0], Y)+s.diff(raw[2], X),
                      -R*s.diff(raw[0], z)/(R-X)])
    for value in Bphys-D*Bref/d:
        zero(value, 'curl/Piola transport commutes exactly')
    div_raw = -s.diff(raw[0], X)+raw[0]/(R-X)+s.diff(raw[2], Y)
    zero(div_raw-Y*b/(R-X), 'raw covector transport needs solenoidal projection')
    zero(raw.dot(raw)-U.dot(U), 'energy before the fixed Jacobian factor')
    return dict(curl_transport='curl(DPhi^-T U)=(DPhi/detDPhi)curl U',
                Jacobian='1-X/R, bounded away from zero on the tube',
                raw_divergence='Y b/(R-X), generally nonzero',
                actual_velocity='P_Leray(raw)-mean(P_Leray(raw))',
                physical_curl_preserved=True,
                nonlinear_NS_evolution_conjugacy_claimed=False)


def critical_cone_flux():
    R, ell, c, C = s.symbols('R ell c C', positive=True)
    r, z = s.symbols('r z', nonnegative=True)
    annular = s.integrate(2*s.pi*c/r, (r, ell, R))
    top = s.integrate(2*s.pi*r*C/(r*r+R*R), (r, 0, R))
    side = s.integrate(2*s.pi*R*C/(R*R+z*z), (z, 0, R))
    zero(annular-2*s.pi*c*s.log(R/ell), 'bottom critical cone flux')
    zero(top-s.pi*C*s.log(2), 'available top flux')
    zero(side-s.pi**2*C/2, 'available side flux')
    K = C*(1+s.log(2)+s.pi/2)/(2*c)
    zero(2*s.pi*c*K-(top+side+s.pi*C), 'bounded-core negative flux is retained')
    x, y = s.symbols('x y', real=True)
    q = x*x+y*y+z*z
    div_input = s.diff(C/q, z)
    zero(div_input+2*C*z/q**2, 'unidirectional point input is not an actual curl')
    u = C*s.Matrix([-y, x, 0])/q
    curl_u = s.Matrix([-s.diff(u[1], z), s.diff(u[0], z), s.diff(u[1], x)-s.diff(u[0], y)])
    for value in curl_u-2*C*z*s.Matrix([x, y, z])/q**2:
        zero(value, 'actual curl differs from the prescribed operator input')
    return dict(analytic_input='divergence theorem for actual C1 solenoidal vorticity',
                hypotheses='critical full-cylinder upper bound, positive bottom-annulus component, bounded core flux',
                logarithmic_bound='log(R/ell)<=C0(1+log 2+pi/2)/(2c)',
                consequence='positive lower bound on ell for fixed profile/cone constants',
                arbitrary_data_hypotheses_derived=False,
                auxiliary_input_divergence='-2C z/|x|^4',
                operator_input_is_physical_vorticity=False)


def main():
    result=dict(physical_profiles=[physical_core(p) for p in (1, 2)],
                scales=scale_and_coherence(), circular_embedding=circular_covector_transport(),
                flux_barrier=critical_cone_flux(),
                uniform_energy_bound='Gamma^2[1/4+log(Rcut/a0)+p log 2]',
                all_fixed_logarithmic_vorticity_moments_uniform='analytic Gaussian/log-sine integrals',
                actual_positive_time_transfer='local smooth NS existence and continuity, analytic',
                complete_renewal_payment='OPEN', new_Lean_theorems=False)
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
