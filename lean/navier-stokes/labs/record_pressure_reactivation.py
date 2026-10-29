"""Exact ingredients for an actual same-history pressure reactivation.

Compact support, the ordered finite-parameter construction and the common
forward NS interval are analytic in README.md. These checks certify finite
identities, not the PDE existence/interval argument in Lean.
"""

import json

import sympy as s


CHECKS = []


def require(condition, label):
    if not condition:
        raise ValueError(label)
    CHECKS.append(label)


def zero(value, label):
    entries = list(value) if isinstance(value, s.MatrixBase) else [value]
    require(all(s.simplify(v) == 0 for v in entries), label)


def curl(v, xyz):
    x, y, z = xyz
    return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     s.diff(v[0], z)-s.diff(v[2], x),
                     s.diff(v[1], x)-s.diff(v[0], y)])


def compact_peak():
    x, y, z = xyz = s.symbols('x y z', real=True)
    r2 = x*x+y*y+z*z
    a = s.symbols('a', real=True)
    phi = s.Function('phi')
    f, fp = phi(r2), s.diff(phi(a), a).subs(a, r2)
    W = s.Matrix([-y*f, x*f, 0])
    w = curl(W, xyz)
    zero(s.trace(W.jacobian(xyz)), 'the compact radial swirl is solenoidal')
    zero(w-s.Matrix([-2*x*z*fp, -2*y*z*fp, 2*f+2*(x*x+y*y)*fp]),
         'the physical curl is computed from the velocity')
    identity = (1-(x*x+y*y)/r2)*f*f+(x*x+y*y)/r2*(f+r2*fp)**2
    zero(w.dot(w)/4-identity, 'a convex combination controls the GLOBAL curl maximum')
    q = s.symbols('q', nonnegative=True)
    h = s.exp(-q)*(1-q-q*q)
    zero(s.diff(h, q)-s.exp(-q)*(q-2)*(q+1), 'all extrema of the bump curl profile are explicit')
    zero(h.subs(q, 2)+5*s.exp(-2), 'the negative extremum is -5exp(-2)')
    require(sum(s.Rational(2)**j/s.factorial(j) for j in range(4)) > 5,
            'the exponential series gives exp(2)>5 strictly')
    bump = s.exp(-r2/(1-r2))
    wb = curl(s.Matrix([-y*bump, x*bump, 0]), xyz)
    origin = dict.fromkeys(xyz, 0)
    zero(wb.subs(origin)-s.Matrix([0, 0, 2]), 'the central curl value is 2e3')
    zero(s.hessian(wb.dot(wb), xyz).subs(origin)-s.diag(-32, -32, -16),
         'the strict global peak is nondegenerate')
    zero(sum((wb.diff(v, 2) for v in xyz), s.zeros(3, 1)).subs(origin)
         +20*s.Matrix([0, 0, 1]), 'the full central vorticity diffusion is retained')
    D = s.diag(-s.Rational(1, 2), -s.Rational(1, 2), 1)
    X = s.Matrix(xyz)
    zero(curl(-X.cross(D*X)/3, xyz)-D*X, 'the compact strain potential has the required affine core')
    source = s.trace(W.jacobian(xyz)**2)
    zero(source+2*f*f+4*(x*x+y*y)*f*fp, 'the canonical pressure source has the stated radial form')
    t = s.symbols('t', real=True)
    angular = 2*s.pi*s.integrate((3*t*t-1)*(1-t*t), (t, -1, 1))
    zero(angular+16*s.pi/15, 'the anisotropic angular integral has its full sign')
    central_pressure = s.Rational(2, 3)-4*angular/(4*s.pi)*(-s.Rational(1, 4))
    zero(central_pressure-s.Rational(2, 5), 'the core axial pressure curvature is 2/5')
    return {'initial_global_peak': '2 at the origin only',
            'Hessian_of_curl_squared': [-32, -32, -16],
            'initial_relative_diffusion': '-10nu',
            'initial_core_Pzz': '2/5'}


def reflection_and_pressure():
    x, y, z = xyz = s.symbols('x y z', real=True)
    d, r, M, L = s.symbols('d r M L', positive=True)
    G = 1/(4*s.pi*s.sqrt(x*x+y*y+z*z))
    zero(sum(s.diff(G, a, 2) for a in xyz), 'the exterior Newtonian potential is harmonic')
    K = s.hessian(s.diff(G, z, 2), xyz)
    at_c = {x: d, y: 0, z: d}
    K13 = s.simplify(K[0, 2].subs(at_c))
    zero(K13-15*s.sqrt(2)/(128*s.pi*d**5), 'the mixed fourth derivative is POSITIVE at (d,0,d)')
    P_T = s.simplify(-6*M*r**5*K[1, 1].subs(at_c))
    zero(P_T-27*s.sqrt(2)*M*r**5/(32*s.pi*d**5), 'all six hidden parents have positive initial axial pressure')
    equatorial = s.simplify(-M*r**5*K[2, 2].subs({x: d, y: 0, z: 0}))
    zero(equatorial+9*M*r**5/(4*s.pi*d**5), 'each equatorial e3 parent has negative axial pressure')
    theta = s.symbols('theta', positive=True)
    ring = s.simplify(6*equatorial.subs(r, theta*d))
    zero(ring+27*M*theta**5/(2*s.pi), 'one ring supplies a distance-independent finite curvature')
    R = s.diag(1, -1, 1)
    C = s.Matrix([[-s.Rational(1, 2), -s.sqrt(3)/2, 0],
                  [s.sqrt(3)/2, -s.Rational(1, 2), 0], [0, 0, 1]])
    e1, e2, e3 = (s.eye(3)[:, i] for i in range(3))
    zero(C**3-s.eye(3), 'the proper threefold rotation closes')
    zero(C.det()-1, 'the rotation preserves the curl orientation')
    zero(R*C*R-C.T, 'reflection reverses the rotation')
    Z = s.Matrix(xyz)
    zero(e3.cross(R*Z)+R*e3.cross(Z), 'the e3 swirl has negative reflection parity')
    zero((-e2).cross(R*Z)-R*((-e2).cross(Z)), 'the tangential swirl has positive reflection parity')
    hidden = [(s.simplify(sign*C**j*s.Matrix([d, 0, d])), s.simplify(-C**j*e2))
              for j in range(3) for sign in (-1, 1)]
    for c, n in hidden:
        require(any(s.simplify(R*c-cc) == s.zeros(3, 1)
                    and s.simplify(-R*n-nn) == s.zeros(3, 1) for cc, nn in hidden),
                'each reflected hidden parent has the positive-parity axis')
        require(any(s.simplify(-c-cc) == s.zeros(3, 1)
                    and n == nn for cc, nn in hidden), 'opposite centers have the same axis, preserving odd velocity')
    cross = s.Matrix([[0, 0, -1], [0, 0, 0], [1, 0, 0]])  # (-e2) cross
    for j in range(3):
        zero(sum(s.diff(K[i, j], xyz[k])*cross[i, k] for i in range(3) for k in range(3)),
             'the differentiated-kernel moment cancels by antisymmetry')
    h = s.symbols('h', real=True)
    H = s.diag(-h/2, -h/2, h)
    contraction = sum((K*H)[i, k]*cross[i, k] for i in range(3) for k in range(3))
    zero(contraction+3*h*K[0, 2]/2, 'the constant exterior Hessian has the stated tangential moment')
    zero(sum((H*K)[i, k]*cross[i, k] for i in range(3) for k in range(3))+contraction,
         'the differentiated pressure-source calculation gives the same stress-response sign')
    zero(sum((K*K)[i, k]*cross[i, k] for i in range(3) for k in range(3)),
         'the exact core-pressure contribution to this moment is zero')
    coefficient = s.simplify((-12*L*contraction).subs(at_c).subs(h, -s.Rational(2, 5)))
    zero(coefficient+27*s.sqrt(2)*L/(32*s.pi*d**5), 'the six-patch pressure TIME response is strictly negative')
    require(coefficient.is_negative, 'the ordered finite-parameter construction has a nonzero sign margin')
    return {'exterior_swirl_pressure': '-M partial_nn G, M=int phi^2 x1^2>0',
            'hidden_parent_axis': '-Rz(2pi j/3)e2, same axis at opposite centers',
            'K13_at_d_0_d': str(K13),
            'hidden_Pzz': str(P_T),
            'pressure_time_response_over_r5_ordered_limit': str(coefficient),
            'limit_order': 'fix finite N, choose finite large D1, then finite small r, then finite small circulation a'}


def phase_and_forward_interval():
    N_S, N_T, S, T = s.symbols('NS NT S T', commutative=False)
    b = s.symbols('b', real=True)
    expansion = s.expand((S+b*T)*(N_S+b*b*N_T)+(N_S+b*b*N_T)*(S+b*T))
    require(max(t.as_powers_dict().get(b, 0) for t in s.Add.make_args(expansion)) == 3,
            'the complete pressure-time stress retains degrees zero through three')
    zero(expansion.coeff(b, 1)-(T*N_S+N_S*T), 'the linear phase term comes from the physical background acceleration')
    zero(expansion.coeff(b, 2)-(S*N_T+N_T*S), 'the even phase term has negative reflection parity at the observation')
    c0, delta = s.symbols('c0 delta', positive=True)
    t1, t2 = delta/(2*c0), 4*delta/c0
    zero(-delta+5*c0*t1/4+3*delta/8, 'the initial decline persists at t1')
    zero(-delta+3*c0*t2/4-2*delta, 'the actual rate has reversed at t2')
    zero(-delta*t2+3*c0*t2*t2/8-2*delta*delta/c0, 'the reached stretching exceeds its ORIGINAL value')
    eta, mu = s.symbols('eta mu', positive=True)
    require((eta-10*mu).subs(mu, eta/20).is_positive, 'the same interval can keep the global vorticity record increasing')
    Cb, X, Pt = s.symbols('Cb X Pt', positive=True)
    beta2 = (X+eta*eta+b*b*Pt-delta)/Cb
    zero(X+b*b*Pt-Cb*beta2-(delta-eta*eta), 'the initial canonical pressure is retuned exactly')
    zero(-eta*eta-(delta-eta*eta)+delta, 'the complete initial scalar rate equals -delta')
    A, nu = s.symbols('A nu', positive=True)
    zero((A*A*mu-nu*A).subs(A, nu/mu), 'amplitude/time scaling gives any prescribed viscosity')
    E, Z, Z0, Pal, g = s.symbols('E Z Z0 Pal g', positive=True)
    kappa = 2**36*Z0/mu**3
    physical_kappa = 2**36*(A*A*Z0)/(A*mu)**3
    zero(physical_kappa-kappa/A, 'the original physical kappa scales with the SAME datum')
    zero(physical_kappa*A*A*E/(2*A*mu)-kappa*E/(2*mu), 'the original exponential weight is invariant')
    zero(2*A**3*g-(A*mu)*A*A*Pal-physical_kappa*(A*A*Z)**2
         -A**3*(2*g-mu*Pal-kappa*Z**2), 'the complete original physical price retains its sign')
    return {'actual_forward_times': ['delta/(2c0)', '4delta/c0'],
            'reached_alpha_gain_lower_bound': '2delta^2/c0',
            'matched_initial_observations': ['entire canonical pressure', 'all local velocity/curl jets',
                                             'energy, enstrophy and integer-order quadratic Sobolev norms',
                                             'local first physical time derivative'],
            'alpha_second_derivatives': 'opposite strict signs for the two initial hidden phases',
            'common_interval': 'analytic high-Sobolev local NS, continuous jets and persistent strict global maximum',
            'physical_viscosity_scaling': 'u(t,x)=(nu/mu) v((nu/mu)t,x)'}


def main():
    report = {'compact_physical_peak': compact_peak(),
              'canonical_pressure_and_phase': reflection_and_pressure(),
              'same_history_unfolding': phase_and_forward_interval(),
              'scope': 'one actual finite unforced R3 pressure/strain reactivation, using an analytic PDE interval argument',
              'global_enstrophy_growth_claimed': False,
              'indefinite_renewal_constructed': False,
              'original_credit_pays_constructed_event': 'analytic small-viscosity choice and common-interval continuity',
              'new_positive_critical_gain': False,
              'finite_original_Bphys_refuted': False,
              'new_Lean_certification': False,
              'arbitrary_data_R3_and_T3_regularity': 'OPEN'}
    report['exact_checks'] = len(CHECKS)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
