"""Exact operator constraints and covariance identities for flat NS noise.

The all-prefix stochastic comparison is analytic in README.md. This does
not prove an original-data deformation cap or new Lean theorem.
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


x = s.symbols('x0:3', real=True)
X = s.Matrix(x)


def curl(v):
    return s.Matrix([s.diff(v[2], x[1])-s.diff(v[1], x[2]),
                     s.diff(v[0], x[2])-s.diff(v[2], x[0]),
                     s.diff(v[1], x[0])-s.diff(v[0], x[1])])


def div(v):
    return sum(s.diff(v[j], x[j]) for j in range(3))


def lap(v):
    return s.Matrix([sum(s.diff(a, q, 2) for q in x) for a in v])


def lie(a, v):
    return v.jacobian(x)*a-a.jacobian(x)*v


def realizable_jets():
    g = s.symbols('g0:8', real=True)
    G = s.Matrix([[g[0], g[1], g[2]], [g[3], g[4], g[5]],
                  [g[6], g[7], -g[0]-g[4]]])
    v = G*X
    zero(div(v), 'every tracefree first jet is solenoidal')
    matrix_zero(curl(-X.cross(v)/3)-v,
                'a cutoff of this potential realizes the physical first curl jet')
    directions = [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]
    for axes in directions:
        k = sum((s.eye(3)[:, j] for j in axes), s.zeros(3, 1))
        other = next(j for j in range(3) if j not in axes)
        a = s.eye(3)[:, other]
        v = a*k.dot(X)**2/2
        zero(div(v), 'the transverse quadratic jet is divergence-free')
        matrix_zero(curl(-X.cross(v)/4)-v,
                    'each principal-symbol test is a genuine local curl')
    return {'tracefree_first_jets': 8, 'transverse_quadratic_tests': 6,
            'physical_realization': 'cutoff vector potential then curl; solenoidal velocity by Hodge projection'}


def operator_expansion():
    sigma = s.Matrix([s.Function('s'+str(i))(*x) for i in range(3)])
    v = s.Matrix([s.Function('v'+str(i))(*x) for i in range(3)])
    B, G = sigma.jacobian(x), v.jacobian(x)
    principal = s.Matrix([sum(sigma[j]*sigma[k]*s.diff(a, x[j], x[k])
                              for j in range(3) for k in range(3)) for a in v])
    material_B = s.Matrix(3, 3, lambda i, j:
                          sum(sigma[k]*s.diff(B[i, j], x[k]) for k in range(3)))
    rhs = principal+G*(B*sigma)-2*B*(G*sigma)+(B*B-material_B)*v
    matrix_zero(lie(sigma, lie(sigma, v))-rhs,
                'every principal, first-order and zeroth-order Lie-square coefficient is retained')
    return True


def first_order_rigidity():
    C = s.symbols('c0:27')
    beta = s.symbols('beta0:3')
    def cc(k, i, m):
        return C[9*k+3*i+m]
    basis = []
    for m in range(3):
        for k in range(3):
            if m != k:
                G = s.zeros(3); G[m, k] = 1; basis.append(G)
    for m in range(2):
        G = s.zeros(3); G[m, m] = 1; G[2, 2] = -1; basis.append(G)
    constraints = []
    for G in basis:
        for i in range(3):
            constraints.append(sum((-2*cc(k, i, m)+beta[k]*int(i == m))*G[m, k]
                                   for m in range(3) for k in range(3)))
    for m in range(3):
        for i in range(3):
            for k in range(i, 3):
                constraints.append(cc(k, i, m)+cc(i, k, m))
    for k in range(3):
        constraints.append(sum(cc(k, i, i) for i in range(3)))
    A, rhs = s.linear_eq_to_matrix(constraints, C+beta)
    require(rhs == s.zeros(45, 1), 'the exact jet constraints are homogeneous')
    require(A.shape == (45, 30) and A.rank() == 30 and not A.nullspace(),
            'all general solenoidal-jet constraints force C=0 and beta=0')
    return {'exact_constraint_matrix': '45x30', 'rank': 30,
            'necessary_coefficients': 'sum sigma tensor sigma=I, C=0, beta=0',
            'scope': 'operator identity on ALL solenoidal tests, not a single tailored solution'}


def moment_algebra():
    v = s.Matrix(s.symbols('w0:3', real=True))
    G = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    sigmas = [s.Matrix(s.symbols('s'+str(k)+'_0:3', real=True)) for k in range(3)]
    Bs = [s.Matrix(3, 3, s.symbols('b'+str(k)+'_0:9', real=True)) for k in range(3)]
    K = sum((a*a.T for a in sigmas), s.zeros(3))
    actual = sum(((G*a-B*v)*(G*a-B*v).T for a, B in zip(sigmas, Bs)), s.zeros(3))
    extra = sum(((B*v)*(B*v).T for B in Bs), s.zeros(3))
    mixed = s.Matrix(3, 3, lambda i, j:
                     sum(v[m]*(G[i, k]*sum(a[k]*B[j, m] for a, B in zip(sigmas, Bs))
                               +G[j, k]*sum(a[k]*B[i, m] for a, B in zip(sigmas, Bs)))
                         for k in range(3) for m in range(3)))
    matrix_zero(actual-G*K*G.T-extra+mixed,
                'the full covariance identity uses precisely the operator connection')
    B = Bs[0]
    L = s.Matrix(3, 3, s.symbols('l0:9', real=True))
    a = s.Matrix(s.symbols('a0:3', real=True))
    zero((a.T*B*L*L.T*B.T*a)[0]-(L.T*B.T*a).dot(L.T*B.T*a),
         'the remaining matrix source is positive for every positive covariance')
    return {'quadratic_variation': 'grad v grad v^T+sum (grad sigma_l v)tensor(grad sigma_l v)',
            'source_PSD': True, 'comparison_direction': 'C_frame>=C_additive, same actual fluid and initial law',
            'first_moment_ordering_from_covariance_alone': False}


def actual_shear_and_valid_frame():
    z = x[2]
    bad = [s.Matrix([s.cos(z), s.sin(z), 0]),
           s.Matrix([-s.sin(z), s.cos(z), 0]), s.Matrix([0, 0, 1])]
    for a in bad:
        zero(div(a), 'the rotating frame is volume-preserving')
    matrix_zero(sum((a*a.T for a in bad), s.zeros(3))-s.eye(3),
                'the rotating frame has the ordinary Brownian principal symbol')
    scalar = s.Function('f')(*x)
    grad = lambda f: s.Matrix([s.diff(f, q) for q in x])
    zero(sum(a.dot(grad(a.dot(grad(scalar)))) for a in bad)
         -sum(s.diff(scalar, q, 2) for q in x),
         'the scalar position generator is exactly Delta')
    v = s.Matrix([0, 0, s.sin(x[0])])
    residual = sum((lie(a, lie(a, v)) for a in bad), s.zeros(3, 1))-lap(v)
    matrix_zero(residual-s.Matrix([0, -2*s.cos(x[0]), 0]),
                'the same frame has a nonzero MATERIAL-CURL generator defect')
    zero(div(residual), 'the spurious curl rate is solenoidal')
    nu, t = s.symbols('nu t', positive=True)
    u = s.exp(-nu*t)*s.Matrix([0, -s.cos(x[0]), 0])
    zero(div(u), 'the reference is actual incompressible unforced shear')
    matrix_zero(s.diff(u, t)+u.jacobian(x)*u-nu*lap(u),
                'the complete reference NS equation has zero pressure and force')
    matrix_zero(curl(u)-s.exp(-nu*t)*v, 'the mean target is the true physical curl')
    good = [s.Matrix([s.cos(x[1]), 0, 0]), s.Matrix([s.sin(x[1]), 0, 0]),
            s.Matrix([0, 1, 0]), s.Matrix([0, 0, 1])]
    for a in good:
        zero(div(a), 'the nonconstant phase-pair frame is incompressible')
    matrix_zero(sum((a*a.T for a in good), s.zeros(3))-s.eye(3),
                'the proper nonconstant frame has the same principal symbol')
    for k in range(3):
        for i in range(3):
            for m in range(3):
                zero(sum(a[k]*s.diff(a[i], x[m]) for a in good),
                     'the proper nonconstant frame cancels every connection coefficient')
    w = s.Matrix(s.symbols('q0:3', real=True))
    extra = sum(((a.jacobian(x)*w)*(a.jacobian(x)*w).T for a in good), s.zeros(3))
    matrix_zero(extra-s.diag(w[1]**2, 0, 0),
                'a valid NONCONSTANT frame retains positive material covariance production')
    return {'bad_frame_particle_diffusion': 'correct', 'bad_frame_vorticity_diffusion': 'wrong',
            'actual_shear_extra_mean_curl_rate_at_zero': '(0,-2nu cos x,0)',
            'valid_nonconstant_frames_exist': True,
            'new_NS_singularity_or_force': False}


def one_particle_tangent_law():
    """Check the extra algebra used by the analytic conditional Jensen proof."""
    sigma = s.Matrix([s.Function('a'+str(i))(*x) for i in range(3)])
    B = sigma.jacobian(x)
    J = s.Matrix(3, 3, s.symbols('j0:9', real=True))
    flat_J = list(J)
    D = s.Matrix(3, 3, lambda i, m:
                 sum(sigma[k]*s.diff(B[i, m], x[k]) for k in range(3)))
    for inverse in [False, True]:
        tangent_noise = -J*B if inverse else B*J
        flat_noise = s.Matrix(list(tangent_noise))
        correction = (flat_noise.jacobian(x)*sigma
                      +flat_noise.jacobian(flat_J)*flat_noise)
        expected = J*(B*B-D) if inverse else (D+B*B)*J
        matrix_zero(correction-s.Matrix(list(expected)),
                    'all spatial and matrix parts of the tangent Ito correction')

    good = [s.Matrix([s.cos(x[1]), 0, 0]), s.Matrix([s.sin(x[1]), 0, 0]),
            s.Matrix([0, 1, 0]), s.Matrix([0, 0, 1])]
    for inverse in [False, True]:
        tangent_columns = [s.Matrix(list(-J*a.jacobian(x) if inverse
                                        else a.jacobian(x)*J)) for a in good]
        cross = sum((a*v.T for a, v in zip(good, tangent_columns)), s.zeros(3, 9))
        matrix_zero(cross, 'the actual position and tangent have zero cross diffusion')
        joint = sum((a.col_join(v)*a.col_join(v).T
                     for a, v in zip(good, tangent_columns)), s.zeros(12))
        vertical = sum((v*v.T for v in tangent_columns), s.zeros(9))
        matrix_zero(joint-s.diag(s.eye(3), vertical),
                    'the full one-particle generator admits independent horizontal and vertical noise')

    E12, E21 = s.zeros(3), s.zeros(3)
    E12[0, 1], E21[1, 0] = 1, 1
    dt = s.symbols('dt', positive=True)
    steps = [s.eye(3)+dt*E12, s.eye(3)+dt*E21]
    forward = s.eye(3)
    for step in steps:
        forward = step*forward
    backward_derivative = reverse_right = reverse_wrong_left = s.eye(3)
    for step in reversed(steps):
        backward_derivative = step.inv()*backward_derivative
        reverse_right = reverse_right*step
        reverse_wrong_left = step*reverse_wrong_left
    matrix_zero(forward-backward_derivative.inv(),
                'the inverse of the actual reversed map derivative is the forward tangent')
    matrix_zero(backward_derivative.inv()-reverse_right,
                'reverse inverse tangents multiply on the right in the correct order')
    require(forward != reverse_wrong_left,
            'noncommuting parents expose an incorrect reverse tangent ordering')

    q, z = s.symbols('q z', real=True)
    e2 = s.eye(3)[:, 1]
    R = s.eye(3)+(q+z)*E12
    zero((R*e2).dot(R*e2)-(1+q*q+2*q*z+z*z),
         'the actual shear retains both the parent and the vertical fluctuation')
    f = s.sqrt(1+z*z)
    zero(s.diff(f, z, 2)-(1+z*z)**s.Rational(-3, 2),
         'strict first-moment increase follows from convexity, not variance order alone')
    return {'Ito_forward_correction': 'sum ((sigma.grad)B_l+B_l^2)J=0',
            'Ito_reverse_correction': 'sum R(B_l^2-(sigma.grad)B_l)=0',
            'position_tangent_cross_diffusion': 'zero in both directions',
            'conditioning': 'analytic equality of one-particle laws and conditional Jensen',
            'Eulerian_observer': 'forward tangent at the SAME inverse label',
            'first_moment_minimum': 'sup_x E norm(J_add(A_add(x))) <= sup_x E norm(J_frame(A_frame(x)))',
            'spatial_supremum_inside_expectation_ordered': False,
            'original_data_upper_bound': False}


def main():
    print(json.dumps({'realizable_jets': realizable_jets(),
                      'full_operator_expansion': operator_expansion(),
                      'exact_rigidity': first_order_rigidity(),
                      'moment_identity': moment_algebra(),
                      'actual_physical_test': actual_shear_and_valid_frame(),
                      'convex_deformation': one_particle_tangent_law(),
                      'scope': 'finite smooth deterministic operator-exact incompressible frames on flat domains',
                      'whole_prefix_comparison': 'analytic with existence, moment and positive-propagator hypotheses',
                      'arbitrary_data_LJF_JF3_R3_T3_regularity': 'OPEN',
                      'new_Lean_certification': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
