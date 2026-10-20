#!/usr/bin/env python3
"""Exact critical-pair balances and a joint-sampling control obstruction.

Both particle marginals use the same actual NS fluid. Complete constant
cross-covariances give no extra physical dissipation after the separation
kernel is retained. An actual unforced heat flow tests an adaptive
coupling whose joint density cannot be forgotten. PDE, SDE, integration
and continuation arguments are analytic in README.md, not Lean proofs.
"""

import json

import sympy as s

from solenoidal_geometric_cost import f, pm, Q, harmonic, velocity_time_jets
from green_history_payment import datum


def zero(value, label):
    if s.simplify(s.expand(value)) != 0:
        raise ArithmeticError((label, value))


ORIGIN6 = (0,)*6


def lift(poly, side):
    return {(k+(0,)*3 if side == 0 else (0,)*3+k): a for k, a in poly.items()}


def mean6(poly):
    value = poly.get(ORIGIN6, f.ZERO)
    if value.y:
        raise ArithmeticError('a physical pair integral must be real')
    return s.Rational(value.x)


def pair_fixture():
    u = datum(-1)
    jets, pressures = velocity_time_jets(u, Q(2, 3), 1)
    if not pressures[0]:
        raise ArithmeticError('the three-dimensional pressure must be retained')
    U, V = ([lift(p, side) for p in u] for side in (0, 1))
    du = [f.add(a, f.scale(-1, b)) for a, b in zip(U, V)]
    dudt = [f.add(lift(p, 0), f.scale(-1, lift(p, 1))) for p in jets[1]]
    K = {ORIGIN6: Q(5)}
    for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)]:
        K[k+tuple(-x for x in k)] = Q(1, 2)
        K[tuple(-x for x in k)+k] = Q(1, 2)
    square = f.dot(du, du)
    transport = mean6(f.scale(Q(1, 2), f.mul(square, f.dot(du, [f.diff(K, j) for j in range(3)]))))
    pressure_difference = [f.add(lift(p, 0), f.scale(-1, lift(p, 1)))
                           for p in f.grad(pressures[0])]
    pressure_work = -mean6(f.mul(K, f.dot(du, pressure_difference)))
    zero(pressure_work, 'the entire pressure cancels in this quadratic pair observation')
    gradients = [[f.diff(p, j) for j in range(3)] for p in u]
    independent, cross, synchronous = {}, {}, {}
    for row in gradients:
        for entry in row:
            a, b = lift(entry, 0), lift(entry, 1)
            independent = f.add(independent, f.mul(a, a), f.mul(b, b))
            cross = f.add(cross, f.mul(a, b))
            difference = f.add(a, f.scale(-1, b))
            synchronous = f.add(synchronous, f.mul(difference, difference))
    Dind = mean6(f.mul(K, independent))
    C = mean6(f.mul(K, cross))
    Dsync = mean6(f.mul(K, synchronous))
    lapK = f.add(*(f.diff(f.diff(K, j), j) for j in range(3)))
    kernel_work = mean6(f.mul(lapK, square))
    zero(kernel_work-2*C, 'the complete separation-kernel correction')
    zero(Dind-kernel_work-Dsync, 'independent and synchronous diffusion agree after the correction')
    rate = mean6(f.mul(K, f.dot(du, dudt)))
    zero(rate+s.Rational(2, 3)*Dsync-transport, 'the literal full actual NS pair balance')
    theta = s.symbols('theta', real=True)
    Dtheta = Dind-2*theta*C
    zero(Dtheta-(1-theta)*kernel_work-Dsync, 'every constant scalar correlation has the same physical dissipation')
    matrix_correlation = s.Matrix(3, 3, s.symbols('c0:9', real=True))
    matrix_D, matrix_H = Dind, kernel_work
    for i in range(3):
        for j in range(3):
            cross_ij = mean6(f.mul(K, f.add(*(f.mul(lift(f.diff(p, i), 0),
                                                   lift(f.diff(p, j), 1)) for p in u))))
            hess_ij = mean6(f.mul(f.diff(f.diff(K, i), j), square))
            zero(hess_ij-2*cross_ij, 'every cross-direction retains the kernel correction')
            matrix_D -= 2*matrix_correlation[i, j]*cross_ij
            matrix_H -= matrix_correlation[i, j]*hess_ij
    zero(matrix_D-matrix_H-Dsync, 'the complete matrix correlation has the same physical cost')
    return {
        'datum': 'u=(cos y+cos z,0,cos x-sin x cos y)',
        'viscosity': '2/3',
        'complete_pressure_modes': len(pressures[0]),
        'full_tangent_modes': len(set().union(*(p.keys() for p in jets[1]))),
        'transport': str(transport),
        'pressure_work': str(pressure_work),
        'D_independent': str(Dind),
        'D_synchronous': str(Dsync),
        'separation_kernel_work': str(kernel_work),
        'physical_rate': str(rate),
        'constant_correlation_identity': 'D_theta-(1-theta)H=D_sync',
        'matrix_correlation_identity': 'D_C-H_(I-sym C)=D_sync for every spatially constant cross-covariance C with ||C||op<=1',
        'scope': 'the entire six-dimensional pair integral and full actual initial NS tangent are retained; the general prefix law is analytic',
    }


def critical_kernel():
    r, eps, k, a, b, theta = s.symbols('r eps k a b theta', positive=True)
    K = 1/(r*r+eps*eps)**2
    zero(s.diff(K, r, 2)+2*s.diff(K, r)/r
         -12*(r*r-eps*eps)/(r*r+eps*eps)**4, 'the full radial kernel Laplacian')
    mass = s.integrate(4*s.pi*r*r*K, (r, 0, s.oo))
    zero(mass-s.pi**2/eps, 'the exact divergent kernel mass')
    laplace = s.symbols('laplace', positive=True)
    gaussian_transform = s.pi**s.Rational(3, 2)*s.integrate(
        laplace**(-s.Rational(1, 2))*s.exp(-eps**2*laplace-k*k/(4*laplace)),
        (laplace, 0, s.oo))
    zero(gaussian_transform-s.pi**2*s.exp(-eps*k)/eps,
         'the complete Fourier multiplier from the Gaussian Laplace mixture')
    multiplier = s.pi**2*s.exp(-eps*k)/eps
    weight = s.pi**2/eps-multiplier
    zero(s.limit(weight, eps, 0, dir='+')-s.pi**2*k, 'the complete limiting critical multiplier')
    E_k = s.symbols('E_k', positive=True)
    independent = 2*s.pi**2*k*k*E_k/eps
    kernel_term = 2*k*k*multiplier*E_k
    synchronous = 2*k*k*weight*E_k
    zero(independent-kernel_term-synchronous, 'both divergent terms cancel at every physical mode')
    zero(s.limit(synchronous, eps, 0, dir='+')-2*s.pi**2*k**3*E_k,
         'the exact remaining critical viscous cost')
    zero((independent-theta*kernel_term)-(1-theta)*kernel_term-synchronous,
         'constant correlation cannot manufacture extra physical dissipation')
    return {
        'torus_convention': 'normalized x,y volume; K_eps=(2pi)^3 sum_m (|z+2pi m|^2+eps^2)^(-2)',
        'kernel_multiplier': 'pi^2 exp(-eps|k|)/eps',
        'critical_stock': 'F_eps=sum pi^2(1-exp(-eps|k|))/eps * |u_hat(k)|^2 -> pi^2||Lambda^(1/2)u||_2^2',
        'physical_viscous_cost': 'D_sync -> 2pi^2||Lambda^(3/2)u||_2^2',
        'unrenormalized_terms': 'D_ind=2pi^2||grad u||_2^2/eps and H have the SAME divergent leading term',
        'exact_prefix_law': "F_eps'+nu D_sync=(1/2)integral K_gradient dot delta_u * |delta_u|^2; pressure cancels",
        'unpaid': 'the complete nonlinear separation transport; this is the same critical energy source already known to grow on actual flows',
        'trust': 'kernel mass, multiplier limit and coefficient cancellation exact; Fourier transform, integrability and the general physical law analytic',
    }


def adaptive_joint_law():
    r, t, nu, sigma = s.symbols('r t nu sigma', real=True)
    a, b, z = s.symbols('a b z', positive=True)
    coordinates = s.symbols('x y zcoord', real=True)
    x, y, zz = coordinates
    u = s.exp(-nu*t)*s.Matrix([s.sin(zz), s.cos(zz), 0])
    grad = u.jacobian(coordinates)
    for value in u.diff(t)+grad*u-nu*u.applyfunc(lambda p: sum(s.diff(p, c, 2) for c in coordinates)):
        zero(value, 'the same actual unforced heat-Beltrami velocity, with pressure zero')
    zero(s.trace(grad), 'the actual example is incompressible')
    theta = sigma*s.cos(r)
    density_rate = -2*nu*s.diff(theta, r, 2)
    zero(density_rate-2*nu*sigma*s.cos(r), 'uniform joint density is not preserved by adaptive correlation')
    relative = 1-s.cos(r)
    uniform_mean = lambda p: s.integrate(s.expand_trig(p), (r, -s.pi, s.pi))/(2*s.pi)
    sampling_rate = uniform_mean(-2*nu*relative+2*nu*(1-theta)*s.diff(relative, r, 2))
    zero(sampling_rate+2*nu+nu*sigma, 'the complete actual pair observation has a nonzero joint-law defect')
    sigma_a = 2*a/(1+a*a)
    q = (1-a*a)/(1-2*a*s.cos(r)+a*a)
    zero((1-sigma_a*s.cos(r))*q-(1-a*a)/(1+a*a), 'the exact stationary joint density')
    zero(1-sigma_a-(1-a)**2/(1+a*a), 'the joint covariance is strictly positive for 0<a<1')
    # Unit-circle averages of Poisson kernels, with all interior poles.
    P = lambda c: (1-c*c)*z/((z-c)*(1-c*z))
    def residue_at(expr, pole):
        return s.cancel(expr*(z-pole)).subs(z, pole)
    normalization = residue_at(P(a)/z, a)
    zero(normalization-1, 'the stationary joint law has unit mass and uniform marginals')
    unweighted = (1-(z+1/z)/2)*P(a)/z
    unweighted_mean = residue_at(unweighted, a)+s.limit(z*unweighted, z, 0)
    zero(unweighted_mean-(1-a), 'matching physical marginals can hide most pair variation')
    critical = (1-(z+1/z)/2)*P(a)*P(b)/z
    critical_mean = residue_at(critical, a)+residue_at(critical, b)
    expected = (1-a)*(1-b)/(1-a*b)
    zero(critical_mean-expected, 'the exact critical-observer bias at finite resolution')
    ratio = s.cancel(critical_mean/(1-b))
    zero(ratio-(1-a)/(1-a*b), 'the complete normalized bias')
    delta = s.symbols('delta', positive=True)
    coupled_limit = s.cancel(ratio.subs({a: 1-delta**2, b: 1-delta}))
    zero(coupled_limit-delta/(1+delta-delta*delta), 'an adaptive cutoff choice collapses the apparent critical stock')
    zero(s.limit(coupled_limit, delta, 0, dir='+'), 'the false observed critical stock can tend to zero')
    zero(s.limit(ratio, b, 1, dir='-')-1, 'fixed joint law and vanishing cutoff have a different order of limits')
    inverse = 1/q
    zero(inverse.subs(r, s.pi)-(1+a)/(1-a), 'the required exact reconstruction weight loses a uniform cap')
    zero(q*inverse-1, 'retaining the full joint density restores the physical observation exactly')
    return {
        'actual_fluid': 'u=e^(-nu t)(sin z,cos z,0), p=0, any nu>0',
        'adaptive_cross_correlation': 'only the third noises are correlated: theta=sigma*cos(x3-y3), |sigma|<1',
        'correct_marginals': 'each label has actual drift u and diffusivity nu; its uniform one-particle law is preserved',
        'uniform_joint_density_rate': '2nu*sigma*cos(x3-y3), not zero',
        'sampling_bias_at_product_start': 'd/dt E_pair[|delta u|^2/2]=-2nu-nu*sigma at t=0; the true product observation has rate -2nu',
        'stationary_joint_law': 'sigma=2a/(1+a^2), q_a=(1-a^2)/(1-2a*cos r+a^2), 0<a<1',
        'unweighted_observation_ratio': '1-a',
        'critical_regularized_observation_ratio': '(1-a)/(1-a*b), b=exp(-eps)',
        'changing_scale_test': 'a=1-(1-b)^2 gives ratio (1-b)/(1+(1-b)-(1-b)^2) ->0 while the actual critical stock stays positive',
        'noncommuting_limits': 'eps->0 at fixed a gives ratio 1; taking a->1 first at fixed eps gives zero',
        'exact_joint_reconstruction': 'integral product_observation=E_q[observation/q_a]; sup 1/q_a=(1+a)/(1-a)',
        'scope': 'the fluid is actual, unforced and globally regular; this is a counterexample to forgetting the joint sampling law, not to NS regularity or to the full signed-history price',
        'trust': 'identities and contour rational coefficients exact; the SDE law, stationarity, periodic kernels and their limiting observer are analytic',
    }


def force_and_doubling_filters():
    eps, radius, dilation = s.symbols('eps radius dilation', positive=True)
    weight = lambda r, e: s.pi**2*(1-s.exp(-e*r))/e
    zero(weight(dilation*radius, eps)-dilation*weight(radius, dilation*eps),
         'the same full nonlinear critical problem survives NS dilation')
    # Use the equal-energy integer-radius 3-4-5 initial carriers. This is
    # an energy-conserving force diagnostic, not an unforced solution.
    A = s.symbols('A', positive=True)
    energies = [A*A/2]*3
    radii = [s.Integer(3), s.Integer(4), s.Integer(5)]
    energy_work = sum((r-4)*e for r, e in zip(radii, energies))
    critical_work = 2*sum(s.pi**2*r*(r-4)*e for r, e in zip(radii, energies))
    zero(energy_work, 'zero kinetic force work does not remove the pair forcing')
    zero(critical_work-2*s.pi**2*A*A, 'the retained critical force work is strictly positive')
    return {
        'forced_pair_term': 'integral K_eps delta_u dot delta_f =2 sum_k w_eps(k) Re(u_hat(k)^* f_hat(k))',
        'energy_only_force_fixture': 'f=(Lambda-4)u on equal-energy carrier pairs of radii 3,4,5: <u,f>=0, critical force work=2pi^2 A^2>0',
        'dilation': 'positive integer N, u_N=N v(N^2 t,Nx), F_eps(u_N)=N^3 F_(N eps)(v), D_eps and nonlinear transport scale by N^5 on the normalized fixed torus',
        'decision': 'neither correlation selection nor energy conservation removes the full nonlinear separation transport; no easier closed dynamics has been produced',
    }


def original_joint_budget():
    x, y = s.symbols('x y', real=True)
    C = s.Function('C')(x, y)
    q = s.Function('q')(x, y)
    expanded = C*s.diff(q, x, y)+s.diff(C, x)*s.diff(q, y)
    expanded += s.diff(C, y)*s.diff(q, x)+s.diff(C, x, y)*q
    zero(s.diff(C*q, x, y)-expanded, 'the complete mixed diffusion adjoint retains its density production')
    g, time, nu, frequency, duration = s.symbols('g time nu frequency duration', positive=True)
    fraction = s.symbols('fraction', nonnegative=True)
    c = g*(2*fraction-1)
    lower, upper = s.exp(-g*time), s.exp(g*time)
    zero(s.diff(lower, time)-c*lower+2*g*fraction*lower,
         'the lower barrier is a subsolution when 0<=fraction<=1')
    zero(s.diff(upper, time)-c*upper-2*g*(1-fraction)*upper,
         'the upper barrier is a supersolution when 0<=fraction<=1')
    sigma, r = s.symbols('sigma r', real=True)
    density_production = -2*nu*s.diff(sigma*s.cos(frequency*r), r, 2)
    zero(density_production-2*nu*sigma*frequency**2*s.cos(frequency*r),
         'the exact control derivative budget at every integer frequency')
    dilation = s.symbols('dilation', positive=True)
    scale_budget = 2*nu*sigma*(dilation*frequency)**2*duration/dilation**2
    zero(scale_budget-2*nu*sigma*frequency**2*duration,
         'a critical-duration sampling episode has a scale-invariant reconstruction charge')
    stock, spent, cost = s.symbols('stock spent cost', nonnegative=True)
    remaining = stock-spent
    zero(s.diff(remaining, spent)*cost+cost, 'composition carries the same spent logarithmic budget')
    return {
        'hypotheses': 'actual smooth solenoidal periodic fluid prefix; smooth prescribed Markov cross-covariance ||C||op<1; original joint density q0=1; no force is applied to the fluid',
        'joint_Fokker_Planck': 'q_t+u(x).grad_x q+u(y).grad_y q=nu(Delta_x+Delta_y)q+2nu sum_ij partial_xi partial_yj(C_ij q)',
        'density_production': 'c_C=2nu sum_ij partial_xi partial_yj C_ij; fluid drift contributes no zeroth-order compression because div u=0',
        'original_control_condition': '|c_C|<=g(t), with nonnegative continuous g prescribed before the unknown future fluid and integral_0^H g<=B0<infinity',
        'positive_all_prefix_estimate': 'exp(-G(t))<=q(t,x,y)<=exp(G(t)), G(t)=integral_0^t g<=B0, independent of fluid amplitude and derivatives',
        'actual_observation_transfer': 'for every positive pair observation O, exp(-B0) integral_product O <= E_q O <=exp(B0) integral_product O',
        'complete_reconstruction': 'integral_product O=E_q[O/q]; sup 1/q<=exp(B0)',
        'composition': 'carry q and G at the seam; remaining B0-G is nonnegative and receives no new allocation',
        'tested_coupling_from_product': 'theta=sigma*cos r gives B0=2nu|sigma|H; the stationary-law small-ratio limit cannot be reached for free from product volume on a fixed horizon',
        'stationary_law_necessary_price': 'reaching q_a requires G>=log((1+a)/(1-a)); changing the initial joint law already changes the original resource',
        'scale_limit': 'theta=sigma*cos(Nr) over duration c/N^2 has cost 2nu|sigma|c, independent of N; infinitely many comparable critical episodes need an additional budget proof',
        'scope': 'a finite, arbitrary-amplitude periodic-fluid reconstruction bound for the sampling control; it does not pay the actual nonlinear separation flux or establish regularity',
        'trust': 'adjoint, barrier coefficients and scaling exact; SDE/density construction and compact comparison principle analytic, not new Lean proofs',
    }


if __name__ == '__main__':
    print(json.dumps({'pair_fixture': pair_fixture(), 'critical_kernel': critical_kernel(),
                      'adaptive_joint_law': adaptive_joint_law(),
                      'force_and_doubling_filters': force_and_doubling_filters(),
                      'original_joint_budget': original_joint_budget(),
                      'status': 'original control budget pays joint reconstruction on arbitrary smooth fluid prefixes; nonlinear critical separation transport and arbitrary NS payment OPEN'}, sort_keys=True, indent=2))
