#!/usr/bin/env python3
"""Exact covariance and kinetic-energy checks for Gaussian induction profiles.

The affine driver has infinite kinetic energy; the induction field is not
its physical vorticity. This is not an NS singularity. Its exact Gaussian
norms instead give an analytic exclusion and signed-overlap bound for
actual finite-energy NS prefixes. The PDE construction, integration by
parts and family asymptotics are analytic in README.md, not Lean proofs.
"""

import json
import sympy as q


def zero(value, label):
    value = q.simplify(q.expand(value))
    if value != 0:
        raise ArithmeticError((label, value))


def curl(v, x):
    return q.Matrix([q.diff(v[2], x[1])-q.diff(v[1], x[2]),
                     q.diff(v[0], x[2])-q.diff(v[2], x[0]),
                     q.diff(v[1], x[0])-q.diff(v[0], x[1])])


def seed_and_physical_defect():
    x = q.symbols('x1 x2 x3', real=True)
    gaussian = q.exp(-sum(z*z for z in x)/2)
    potential = q.Matrix([0, x[0]*gaussian, 0])
    a0 = curl(potential, x)
    B0 = curl(a0, x)
    zero(sum(q.diff(a0[i], x[i]) for i in range(3)), 'the initial velocity is solenoidal')
    zero(sum(q.diff(B0[i], x[i]) for i in range(3)), 'the initial induction field is a true curl')
    energy = q.expand(sum(a*a for a in a0)/gaussian**2)
    for z in x:
        energy = q.integrate(energy*q.exp(-z*z), (z, -q.oo, q.oo))
    zero(energy-q.pi**q.Rational(3, 2), 'the full initial velocity has finite exact energy')
    alpha = q.symbols('alpha', positive=True)
    A = q.diag(alpha, -q.Rational(1, 2), q.Rational(1, 2)-alpha)
    actual_nonlinear = a0.jacobian(x)*B0-B0.jacobian(x)*a0
    model_nonlinear = A*B0-B0.jacobian(x)*A*q.Matrix(x)
    point = dict(zip(x, (0, 1, 0)))
    actual = actual_nonlinear.subs(point)
    model = model_nonlinear.subs(point)
    for component in actual:
        zero(component, 'the actual unforced NS initial nonlinear vorticity tangent')
    for component in model-q.Matrix([-alpha*q.exp(-q.Rational(1, 2)), 0, 0]):
        zero(component, 'the comparison has an explicit nonzero physical identification defect')
    return {
        'seed_velocity': [str(z) for z in a0],
        'initial_energy': str(energy),
        'seed_status': 'a0 and curl a0 are smooth solenoidal Schwartz fields',
        'actual_NS_nonlinear_curl_tangent_at_0_1_0': [str(z) for z in actual],
        'model_nonlinear_tangent_at_same_point': [str(z) for z in model],
        'viscosity': 'the same nu*Delta B0 is present in both and cancels from the identification defect',
    }


def full_covariance_and_gaussian():
    s, nu = q.symbols('s nu', positive=True)
    A0 = q.diag(q.Rational(3, 2), -q.Rational(1, 2), -1)
    J = q.diag(s**(-q.Rational(3, 2)), q.sqrt(s), s)
    C = q.diag(nu*(1-s**4)/2, 2*nu*q.log(1/s), 2*nu*(1/s-1))
    zero(q.trace(A0), 'the complete parent drift is incompressible')
    zero(J.det()-1, 'the material Jacobian preserves volume exactly')
    for z in -J.diff(s)-A0*J/s:
        zero(z, 'the full deformation ODE')
    for z in -C.diff(s)-2*nu*J.inv()*J.inv().T:
        zero(z, 'the full diffusion covariance ODE without orientation averaging')
    y = q.symbols('y1 y2 y3', real=True)
    sigma = q.symbols('sigma1 sigma2 sigma3', positive=True)
    heat_gaussian = q.exp(-sum(y[i]**2/(2*sigma[i]) for i in range(3)))
    heat_gaussian /= q.sqrt(q.prod(sigma))
    psi = y[0]*heat_gaussian/sigma[0]
    for i in range(3):
        zero((q.diff(psi, sigma[i])-q.diff(psi, y[i], 2)/2)/heat_gaussian,
             'the entire anisotropic Gaussian heat equation')
    Bheat = curl(curl(q.Matrix([0, psi, 0]), y), y)
    evaluated = q.simplify(Bheat[0].subs({y[0]: 0, y[1]: q.sqrt(sigma[1]), y[2]: 0}))
    expected = -q.exp(-q.Rational(1, 2))*sigma[0]**(-q.Rational(3, 2))
    expected /= sigma[1]*q.sqrt(sigma[2])
    zero(evaluated-expected, 'the full curl field at the actual passive peak')
    sig = [1+C[i, i] for i in range(3)]
    magnitude = q.exp(-q.Rational(1, 2))*s**(-q.Rational(3, 2))
    magnitude /= sig[0]**q.Rational(3, 2)*sig[1]*q.sqrt(sig[2])
    normalized = q.simplify(s*q.log(1/s)*magnitude)
    limit = q.limit(normalized, s, 0, dir='+')
    desired = q.exp(-q.Rational(1, 2))/((1+nu/2)**q.Rational(3, 2)*(2*nu)**q.Rational(3, 2))
    zero(limit-desired, 'strictly positive logarithmic BKM asymptotic for every nu>0')
    R = q.symbols('R', positive=True)
    zero(q.integrate(1/R, R)-q.log(R), 'the resulting BKM integral diverges logarithmically')
    return {
        'comparison_equation': 'B_t+(A(t)x).grad B=A(t)B+nu Delta B, A(t)=diag(3/2,-1/2,-1)/(1-t)',
        'full_solution': 'B(t,x)=J(t)[Gaussian_C(t)*B0](J(t)^(-1)x)',
        'J': [str(J[i, i]) for i in range(3)],
        'C': [str(C[i, i]) for i in range(3)],
        'point': 'x(t)=(0,sqrt(s*(1+2nu log(1/s))),0), s=1-t',
        'component_magnitude': str(magnitude),
        'limit_s_log_times_component': str(limit),
        'critical_rescaled_strain_cap': '3/2 in operator norm',
        'decision': 'no finite BKM allowance from the full initial seed and a critical strain cap alone in this comparison class',
    }


def physical_boundary_checks():
    s, nu, R, tau = q.symbols('s nu R tau', positive=True)
    x = q.symbols('x1 x2 x3', real=True)
    A0 = q.diag(q.Rational(3, 2), -q.Rational(1, 2), -1)
    velocity = A0*q.Matrix(x)/s
    pressure = -(q.Matrix(x).dot((A0+A0*A0)*q.Matrix(x)))/(2*s*s)
    residual = -velocity.diff(s)+velocity.jacobian(x)*velocity
    residual += q.Matrix([q.diff(pressure, z) for z in x])
    for component in residual:
        zero(component, 'the affine driver is unforced only in its non-admissible infinite-energy class')
    for component in curl(velocity, x):
        zero(component, 'its actual vorticity is zero, not the transported B')
    frobenius = sum(z*z for z in A0)
    zero(frobenius-q.Rational(7, 2), 'all three strain directions remain')
    ball_energy = 4*q.pi*frobenius*R**5/(15*s*s)
    radius = q.sqrt(s*(1+2*nu*q.log(1/s)))
    local_energy = q.simplify(ball_energy.subs(R, radius))
    zero(q.limit(local_energy, s, 0, dir='+'), 'energy on the moving comparison ball tends to zero')
    dissipation_bound = 0
    for n in range(3):
        coefficient = q.expand((1+2*nu*tau)**2).coeff(tau, n)
        dissipation_bound += coefficient*q.integrate(tau**n*q.exp(-tau/2), (tau, 0, q.oo))
    zero(dissipation_bound-(2+16*nu+64*nu*nu), 'local strain dissipation is integrable')
    return {
        'parent_status': 'not an admissible NS driver: infinite global kinetic energy and nondecaying quadratic pressure',
        'physical_curl_status': 'curl(A(t)x)=0; B is not the driver vorticity',
        'pressure': str(pressure),
        'moving_ball_energy': str(local_energy),
        'local_dissipation_upper': '(14pi/3)*(2+16nu+64nu^2)',
        'localization_limit': 'weak local energy/dissipation checks alone do not identify an actual finite-energy NS history',
        'scope': 'an exact comparison-model counterexample, not an unforced NS singularity or a failure of the current full physical reserve',
    }


def complete_energy_obstruction_family():
    y = q.symbols('y1 y2 y3', real=True)
    sigma = q.symbols('S1 S2 S3', positive=True)
    G = q.exp(-sum(y[i]**2/(2*sigma[i]) for i in range(3)))/q.sqrt(q.prod(sigma))
    psi = y[0]*G/sigma[0]
    B = curl(curl(q.Matrix([0, psi, 0]), y), y)
    polynomial = [q.simplify(z/G) for z in B]

    def moment(poly):
        result = 0
        for exponents, coefficient in q.Poly(q.expand(poly), *y).terms():
            if any(n % 2 for n in exponents):
                continue
            result += coefficient*q.prod(
                q.factorial(n)*sigma[i]**(n//2)/(4**(n//2)*q.factorial(n//2))
                for i, n in enumerate(exponents))
        return q.factor(result)

    mass = [moment(p*p) for p in polynomial]
    gradient = [[moment((q.diff(polynomial[i], y[j])-polynomial[i]*y[j]/sigma[j])**2)
                 for j in range(3)] for i in range(3)]
    S1, S2, S3 = sigma
    expected_mass = [3/(8*S1*S1*S2),
                     3*(S1*S1+2*S1*S3+5*S3*S3)/(8*S1**3*S3*S3),
                     1/(8*S1*S2*S3)]
    expected_gradient = [
        [15/(16*S1**3*S2), 9/(16*S1*S1*S2*S2), 3/(16*S1*S1*S2*S3)],
        [3*(3*S1*S1+10*S1*S3+35*S3*S3)/(16*S1**4*S3*S3),
         3*(S1*S1+2*S1*S3+5*S3*S3)/(16*S1**3*S2*S3*S3),
         3*(5*S1*S1+6*S1*S3+5*S3*S3)/(16*S1**3*S3**3)],
        [3/(16*S1*S1*S2*S3), 3/(16*S1*S2*S2*S3), 3/(16*S1*S2*S3*S3)],
    ]
    for i in range(3):
        zero(mass[i]-expected_mass[i], 'the full Gaussian curl norm component')
        for j in range(3):
            zero(gradient[i][j]-expected_gradient[i][j], 'every physical derivative norm')
    s, nu, b = q.symbols('s nu b', positive=True)
    alpha = 1+b
    A = q.diag(alpha, -q.Rational(1, 2), q.Rational(1, 2)-alpha)
    J = q.diag(s**(-alpha), q.sqrt(s), s**(alpha-q.Rational(1, 2)))
    C = q.diag(2*nu*(1-s**(2*alpha+1))/(2*alpha+1),
               2*nu*q.log(1/s), nu*(s**(-2*b)-1)/b)
    for entry in -J.diff(s)-A*J/s:
        zero(entry, 'the whole one-parameter deformation family')
    for entry in -C.diff(s)-2*nu*J.inv()*J.inv().T:
        zero(entry, 'the entire family retains full viscosity covariance')
    zero(J.det()-1, 'every member is volume preserving')
    S = 1+2*nu/(2*alpha+1)
    N_limit = q.pi**q.Rational(3, 2)*q.sqrt(b)/(q.sqrt(2)*nu*q.sqrt(S))
    Z_limit = N_limit*3/(8*S*S*2*nu)
    D_limit = b*Z_limit/(2*nu)
    energy_limit = q.factor(Z_limit*Z_limit/D_limit)
    desired = 3*q.pi**q.Rational(3, 2)/(8*q.sqrt(2)*nu*q.sqrt(b)*S**q.Rational(5, 2))
    zero(energy_limit-desired, 'the leading kinetic-energy coefficient for every alpha>1')
    # Every moment coefficient is a polynomial with positive coefficients
    # in the inverse variances, which justifies the rational interval bound.
    inverse = q.symbols('h1 h2 h3', positive=True)
    for entry in mass+[z for row in gradient for z in row]:
        poly = q.Poly(q.expand(entry.subs(dict(zip(sigma, [1/h for h in inverse])))), *inverse)
        if any(c < 0 for c in poly.coeffs()):
            raise ArithmeticError('the full Gaussian norm bounds must retain positivity')

    # Each inverse-variance monomial has an explicit power of s and tau.
    # Audit every term, rather than guessing dominance from one component.
    j_power = [-alpha, q.Rational(1, 2), alpha-q.Rational(1, 2)]

    def dominant_terms(entries, leading_power):
        leading = []
        checked = 0
        for i, j, entry in entries:
            polynomial_entry = q.Poly(q.expand(entry.subs(
                dict(zip(sigma, [1/h for h in inverse])))), *inverse)
            for exponents, coefficient in polynomial_entry.terms():
                checked += 1
                if coefficient <= 0:
                    raise ArithmeticError('all norm monomials must be strictly positive')
                s_power = b+2*j_power[i]+2*b*exponents[2]
                if j is not None:
                    s_power -= 2*j_power[j]
                gap = q.expand(s_power-leading_power)
                tau_power = -q.Rational(1, 2)-exponents[1]
                if gap == 0:
                    if tau_power > -q.Rational(3, 2):
                        raise ArithmeticError('an unaccounted logarithmic leading term')
                    if tau_power == -q.Rational(3, 2):
                        leading.append((i, j, exponents))
                else:
                    coefficients = q.Poly(gap, b).all_coeffs()
                    if any(c < 0 for c in coefficients) or not any(c > 0 for c in coefficients):
                        raise ArithmeticError('a norm term is not lower order for every b>0')
        return leading, checked

    leading_mass, mass_terms = dominant_terms(
        [(i, None, mass[i]) for i in range(3)], -alpha-1)
    leading_gradient, gradient_terms = dominant_terms(
        [(i, j, gradient[i][j]) for i in range(3) for j in range(3)], -alpha-2)
    if leading_mass != [(0, None, (2, 1, 0))]:
        raise ArithmeticError('the full vorticity norm has the wrong leading component')
    if leading_gradient != [(0, 2, (2, 1, 1))]:
        raise ArithmeticError('the full derivative norm has the wrong leading component')
    r = q.symbols('r', positive=True)
    zero(1/r-q.Rational(4, 3)+4*r/9-(2*r-3)**2/(9*r),
         'a tangent lower bound proves log(2)>2/3')
    zero((3-r)/2-1/r+(r-1)*(r-2)/(2*r),
         'a chord upper bound proves log(2)<3/4')
    physical_s = q.Rational(1, 64)
    physical_S1 = 1+(1-physical_s**4)/2
    if not q.Rational(149, 100) < physical_S1 < q.Rational(3, 2):
        raise ArithmeticError('exact first variance interval')
    J_squared = [physical_s**-3, physical_s, physical_s**2]
    lower_mass = J_squared[0]*mass[0].subs({S1: q.Rational(3, 2), S2: 10})
    upper_gradient = sum(J_squared[i]/J_squared[j]*gradient[i][j].subs({
        S1: q.Rational(149, 100), S2: 9, S3: 127})
        for i in range(3) for j in range(3))
    if not q.Rational(3, 2)*10*127 < 44**2:
        raise ArithmeticError('the exact Gaussian normalization lower bound')
    energy_ratio_lower = q.factor(lower_mass**2/(44*upper_gradient))
    if not energy_ratio_lower > 3:
        raise ArithmeticError('the whole profile must cost over three initial energies')
    if not energy_ratio_lower*q.Rational(14, 25)**2 > 1:
        raise ArithmeticError('actual NS must lose the stated signed overlap')
    initial_Z = q.pi**q.Rational(3, 2)*sum(z.subs(dict.fromkeys(sigma, 1)) for z in mass)
    initial_D = q.pi**q.Rational(3, 2)*sum(z.subs(dict.fromkeys(sigma, 1)) for row in gradient for z in row)
    zero(initial_Z-q.Rational(7, 2)*q.pi**q.Rational(3, 2), 'complete original vorticity norm')
    zero(initial_D-q.Rational(63, 4)*q.pi**q.Rational(3, 2), 'complete original vorticity derivative norm')
    lam = q.symbols('lambda', positive=True)
    zero((lam*initial_Z)**2/(lam**3*initial_D)
         - initial_Z**2/(lam*initial_D),
         'the critical concentrating alternative has decreasing kinetic cost')
    return {
        'family': 'A0=diag(alpha,-1/2,1/2-alpha), alpha>1',
        'full_Gaussian_norm_normalization': 'N=pi^(3/2)/sqrt(S1*S2*S3)',
        'all_component_mass_coefficients_divided_by_N': [str(z) for z in mass],
        'all_component_gradient_coefficients_divided_by_N': [[str(z) for z in row] for row in gradient],
        'exact_norms': 'Z=N*sum_i J_i^2*mass_i; D=N*sum_ij J_i^2/J_j^2*gradient_ij',
        'leading_Z': 'C_Z*s^(-alpha-1)*tau^(-3/2), tau=log(1/s)',
        'leading_D': '[(alpha-1)/(2nu)]*C_Z*s^(-alpha-2)*tau^(-3/2)',
        'asymptotic_dominance': {
            'positive_mass_monomials_checked': mass_terms,
            'positive_gradient_monomials_checked': gradient_terms,
            'unique_leading_mass_component': 'B1',
            'unique_leading_gradient_component': 'partial_x3 B1',
            'scope': 'every other term has a positive power of s for all b=alpha-1>0, or an additional negative power of tau',
        },
        'energy_requirement': 'every finite-energy velocity with curl=B has E>=Z^2/D ~ C_E*s^(-alpha)*tau^(-3/2) -> infinity',
        'C_E_with_alpha_equal_1_plus_b': str(energy_limit),
        'finite_original_energy_witness': {
            'parameters': 'nu=1, alpha=3/2, t=63/64',
            'initial_energy': 'pi^(3/2)',
            'required_energy_divided_by_initial_energy_lower': str(energy_ratio_lower),
            'strict_conclusion': '>3, using all three field components and all nine spatial gradient components',
            'actual_signed_overlap_conclusion': '|<curl u,B>/Z_B|<14/25 on every actual unforced prefix reaching t=63/64 with original seed energy',
            'variance_bounds': '149/100<S1<3/2, 9<S2<10, S3=127; Gaussian normalization N>pi^(3/2)/44',
        },
        'actual_NS_consumer': 'unforced energy E(t)<=E0 rules out this WHOLE TOTAL-vorticity profile on any terminal interval',
        'sharp_actual_overlap_bound': '|<curl u,B>/Z_B| <= sqrt(E0*D_B)/Z_B; this is an instantaneous feasibility constraint, not a cumulative renewal payment',
        'overlap_asymptotic': 'O(s^(alpha/2)*tau^(3/4)); arbitrary rigid time-dependent rotations preserve all the norm costs',
        'limits': 'not a componentwise price; coherent cancellation by hidden parents changes the total profile and is not excluded; not an arbitrary-data history estimate',
        'critical_dilation_filter': 'for B_lambda(x)=lambda^2 B0(lambda x), Z_lambda^2/D_lambda=(7pi^(3/2)/9)/lambda ->0; this comparison cannot exclude concentrating NS histories',
        'trust': 'all norm/covariance coefficients exact; integration-by-parts energy bound and general asymptotic comparison analytic',
    }


def rotating_complete_profiles():
    theta, phi, theta_rate, phi_rate = q.symbols('theta phi theta_rate phi_rate', real=True)
    Rz = q.Matrix([[q.cos(theta), -q.sin(theta), 0],
                   [q.sin(theta), q.cos(theta), 0], [0, 0, 1]])
    Rx = q.Matrix([[1, 0, 0], [0, q.cos(phi), -q.sin(phi)],
                   [0, q.sin(phi), q.cos(phi)]])
    R = Rz*Rx
    Rt = R.diff(theta)*theta_rate+R.diff(phi)*phi_rate
    j = q.symbols('j1 j2 j3', positive=True)
    a = q.symbols('a1 a2 a3', real=True)
    J, A = q.diag(*j), q.diag(*a)
    F = R*J
    complete_rate = Rt*J+R*A*J
    complete_driver = Rt*R.T+R*A*R.T
    for z in R.T*R-q.eye(3):
        zero(q.trigsimp(z), 'the complete frame rotation is orthogonal')
    zero(q.trigsimp(R.det())-1, 'the frame rotation preserves curl orientation')
    for z in complete_rate-complete_driver*F:
        zero(q.trigsimp(z), 'the rotation rate is retained in the full drift and reaction')
    inverse_F = J.inv()*R.T
    for z in inverse_F*inverse_F.T-J.inv()*J.inv().T:
        zero(q.trigsimp(z), 'the full material covariance is unchanged by left rotation')
    return {
        'rotated_profile': 'B_R(t,x)=R(t)*B(t,R(t)^T*x), R(t) in SO(3)',
        'full_comparison_driver': 'A_R=Rprime*R^T+R*A*R^T; the rotation term is not discarded',
        'complete_covariance': 'J_R=R*J, J_R^(-1)*J_R^(-T)=J^(-1)*J^(-T)',
        'checked_rotation_fixture': 'Rz(theta)*Rx(phi), with both angular rates retained; general rigid-rotation invariance follows analytically from orthogonality',
        'physical_obstruction': 'Z, D, kinetic cost and actual signed-overlap bounds are invariant under every rigid time-dependent rotation',
        'limits': 'nonuniform folding or changes of material-axis geometry are not covered; the rotating driver is still a comparison model',
    }


def actual_overlap_history():
    nu = q.symbols('nu', positive=True)
    amplitude, zz, zp, pp, zt, pt, nonlinear_zz, nonlinear_zp = q.symbols(
        'a grad_z2 grad_z_dot_grad_psi grad_psi2 z_dot_psi_t psi_dot_psi_t Nzz Nzp', real=True)
    energy_rate = -2*nu*(zz+2*amplitude*zp+amplitude**2*pp)
    # Pressure cancels against a solenoidal Schwartz test. The two other
    # mixed convection terms vanish by div z=div psi=0.
    moment_rate = nonlinear_zz+amplitude*nonlinear_zp+zt+amplitude*pt
    moment_rate -= nu*(zp+amplitude*pp)
    test_norm_rate = 2*pt
    residual_rate = energy_rate-2*amplitude*moment_rate+amplitude**2*test_norm_rate
    complete_relative_rate = -2*nu*zz-2*amplitude*nonlinear_zz
    complete_relative_rate -= 2*amplitude*(zt+nu*zp+amplitude*nonlinear_zp)
    zero(residual_rate-complete_relative_rate,
         'the full actual residual-energy identity keeps the template defect and all nonlinear cross terms')
    return {
        'physical_test': 'psi=curl B; I=<u,psi>=<curl u,B>, D=||psi||_2^2',
        'actual_moment_rate': "I'=integral (u tensor u):grad psi + <u,psi_t+nu Delta psi>",
        'nonnegative_residual': 'a=I/D, z=u-a psi, J=||z||_2^2=E-I^2/D>=0',
        'complete_residual_rate': "J'=-2nu||grad z||_2^2-2a integral (z tensor z):grad psi-2a<z,psi_t-nu Delta psi+a(psi.grad)psi>",
        'pressure_status': 'actual pressure cancels by the genuine divergence-free test; it is not replaced by an independently supplied force',
        'unpaid_terms': 'signed residual strain and the complete template evolution defect; J alone does not control BKM',
        'trust': 'integration by parts is analytic; the complete coefficient cancellation is exact symbolic arithmetic',
    }


if __name__ == '__main__':
    print(json.dumps({
        'seed_and_actual_identification_defect': seed_and_physical_defect(),
        'complete_covariance_comparison': full_covariance_and_gaussian(),
        'physical_boundary_checks': physical_boundary_checks(),
        'physical_energy_obstruction': complete_energy_obstruction_family(),
        'rotating_complete_profiles': rotating_complete_profiles(),
        'actual_overlap_history': actual_overlap_history(),
        'status': 'matrix-only comparison rejected; whole Gaussian profile excluded by original energy and curl compatibility; arbitrary NS payment OPEN',
    }, sort_keys=True, indent=2))
