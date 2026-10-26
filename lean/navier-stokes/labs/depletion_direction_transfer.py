"""Physical direction, stochastic orientation, and retained cancellation.

The stochastic moment laws and NS transfer arguments are analytic. These
finite exact checks verify their chain rules, tensor projection, a complete
unforced Beltrami fixture, and the identified scaling gap. They do not pay
the arbitrary-data geometric history or add a Lean stochastic theorem.
"""

import json

import sympy as s


def zero(expr, label):
    values = list(expr) if isinstance(expr, s.MatrixBase) else [expr]
    for value in values:
        value = s.factor(s.trigsimp(s.expand(value)))
        if value != 0:
            value = s.simplify(value)
        if value != 0:
            raise ArithmeticError((label, value))


def regularized_chain_rules():
    w = s.Matrix(s.symbols('w0:3', real=True))
    g = s.Matrix(s.symbols('g0:3', real=True))
    eps = s.symbols('eps', positive=True)
    B = s.Matrix(3, 3, s.symbols('b0:9', real=True))
    S = (B+B.T)/2
    r = eps**2+w.dot(w)
    f = s.sqrt(r)
    Q = w*w.T/r
    a = (w.T*S*w)[0]/r
    flow = B*w
    df = sum(s.diff(f, w[i])*flow[i] for i in range(3))
    zero(df-a*f, 'the exact signed material reward')
    dq = Q.applyfunc(lambda v: sum(s.diff(v, w[i])*flow[i] for i in range(3)))
    zero(dq-(B*Q+Q*B.T-2*a*Q), 'physical regularized direction reaction')
    fq = f*Q
    d_fq = fq.applyfunc(lambda v: sum(s.diff(v, w[i])*flow[i] for i in range(3)))
    zero(d_fq-f*(B*Q+Q*B.T-a*Q), 'weighted random direction reaction')
    hess_f = sum(s.diff(f, w[i], w[j])*g[i]*g[j]
                 for i in range(3) for j in range(3))
    dissipation = g.dot(g)/r-w.dot(g)**2/r**2
    zero(hess_f/f-dissipation, 'the physical norm retains its complete viscous Hessian')
    zero(r*r*dissipation-eps**2*g.dot(g)-w.cross(g).dot(w.cross(g)),
         'the complete physical diffusion is a sum of nonnegative radial and angular squares')
    Gw = g*w.dot(g)
    hess_Q = Q.applyfunc(lambda v: sum(s.diff(v, w[i], w[j])*g[i]*g[j]
                                      for i in range(3) for j in range(3)))
    tilt_gradient = Q.applyfunc(lambda v: 2*sum(s.diff(v, w[i])*Gw[i]/r for i in range(3)))
    hess_fq = fq.applyfunc(lambda v: sum(s.diff(v, w[i], w[j])*g[i]*g[j]
                                       for i in range(3) for j in range(3)))
    zero(hess_fq/f-Q*hess_f/f-hess_Q-tilt_gradient,
         'independent moment-quotient diffusion reproduces the transfer defect')
    expected = 2*g*g.T/r-2*(Gw*w.T+w*Gw.T)/r**2
    expected -= 2*g.dot(g)*w*w.T/r**2
    expected += 4*w.dot(g)**2*w*w.T/r**3
    zero(hess_Q+tilt_gradient-expected,
         'initial random/physical tensor separation retains the same-noise tilt gradient')
    return dict(physical_norm='phi=sqrt(eps^2+|omega|^2)',
                physical_reward='a_phi=omega^T S omega/(eps^2+|omega|^2)',
                physical_diffusion='d_eps=sum(|grad_j omega|^2/r-(omega.grad_j omega)^2/r^2)>=0',
                stochastic_reward='bar_a=tr(S R), R=E[F Q]/E F',
                physical_and_random_directions_identified=False)


def cancellation_and_scaling():
    nu = s.symbols('nu', positive=True)
    gm, gp, gb = (s.Matrix(s.symbols(name+'0:3', real=True))
                  for name in ('gm', 'gp', 'gb'))
    bar, physical, d = s.symbols('bar physical d', real=True)
    gap_grad = gm-gp
    gap_L = bar-physical+nu*d+nu*(gm.dot(gm)-gp.dot(gp))
    zero(gap_L-2*nu*gp.dot(gap_grad)
         -(bar-physical+nu*d+nu*gap_grad.dot(gap_grad)),
         'the cancellation-gap law keeps the physical drift and orientation diffusion')
    eta_grad = gm-gb
    beta_grad = gp-gb
    eta_L = bar+nu*(gm.dot(gm)-gb.dot(gb))
    beta_L = eta_L-gap_L
    zero(beta_L-2*nu*gb.dot(beta_grad)
         -(physical-nu*d+nu*beta_grad.dot(beta_grad)),
         'subtracting the gap restores the complete physical HJB potential')
    zero(eta_grad-gap_grad-beta_grad, 'the gap is retained before the nonlinear observation')
    zero((2/s.Integer(2)+3/s.Integer(2))-s.Rational(5, 2), 'energy mixed-norm count')
    zero(s.Rational(5, 2)-2-s.Rational(1, 2), 'the missing half derivative is not supplied by scaling')
    rho, radial, angular, eps = s.symbols('rho radial angular eps', positive=True)
    r = eps**2+rho**2
    zero((radial+rho**2*angular)/r-rho**2*radial/r**2
         -(eps**2*radial/r**2+rho**2*angular/r),
         'the diffusion contains the actual direction-gradient cost')
    return dict(eta='log(m/b)',zeta='log(m/phi)>=0',beta='eta-zeta=log(phi/b)',
                gap_equation='(L-2nu grad log phi.grad)zeta=bar_a-a_phi+nu d_eps+nu|grad zeta|^2',
                physical_HJB='(L-2nu grad log b.grad)beta=a_phi-nu d_eps+nu|grad beta|^2',
                named_spatial_gain='physical 1/2-Holder angular increments change r^-3 to r^-5/2',
                anisotropic_orientation_remainder_has_half_derivative_gain=False,
                arbitrary_data_bound_proved=False)


def angular_tensor_projection():
    vals = s.symbols('r0:6', real=True)
    R = s.Matrix([[vals[0], vals[3], vals[4]], [vals[3], vals[1], vals[5]],
                  [vals[4], vals[5], vals[2]]])
    xi = s.Matrix([0, 0, 1])
    P = xi*xi.T
    parallel = (xi.T*R*xi)[0]
    perpendicular = (s.trace(R)-parallel)/2
    c = parallel-perpendicular
    T = R-perpendicular*s.eye(3)-c*P
    zero(s.trace(T), 'the retained tensor has no isotropic component')
    zero((xi.T*T*xi)[0], 'the retained tensor has no physical rank-one component')
    n = s.Matrix(s.symbols('n0:3', real=True))
    source = s.Matrix(s.symbols('v0:3', real=True))
    D = lambda M: (M*n).dot(n.cross(source))
    zero(D(R)-c*D(P)-D(T), 'the depletion kernel retains the nonaxisymmetric tensor')
    probe = s.diag(s.Rational(1, 2), s.Rational(1, 6), s.Rational(1, 3))
    normal = s.Matrix([1, 1, 0])/s.sqrt(2)
    zero((P*normal).dot(normal.cross(xi)), 'physical coherent direction kills its own angular kernel')
    zero((probe*normal).dot(normal.cross(xi))-s.Rational(1, 6),
         'a normalized positive orientation tensor need not inherit that cancellation')
    return dict(projection='R=r_perp I+c xi tensor xi+T',
                coefficient='c=(3 xi^T R xi-tr R)/2, -1/2<=c<=1',
                exact_stretching='bar_a=c alpha_physical+tr(S T)',
                T_zero_assumed=False,
                algebraic_probe='PSD trace-one tensor only; not declared an NS history')


def actual_unforced_transfer_fixture():
    x, y, z, t = s.symbols('x y z t', real=True)
    A, nu, eps = s.symbols('A nu eps', positive=True)
    coords = (x, y, z)
    U = s.Matrix([5*s.sin(z)-s.cos(y), -s.sin(x)+5*s.cos(z), -s.sin(y)-s.cos(x)])
    curl = lambda v: s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                               s.diff(v[0], z)-s.diff(v[2], x),
                               s.diff(v[1], x)-s.diff(v[0], y)])
    lap = lambda f: sum(s.diff(f, q, 2) for q in coords)
    zero(curl(U)-U, 'the complete three-dimensional Beltrami field')
    zero(U.applyfunc(lap)+U, 'the physical viscosity decay rate')
    a = A*s.exp(-nu*t)
    u = a*U
    pressure = a*a*(27-U.dot(U))/2
    B = u.jacobian(coords)
    gradp = s.Matrix([s.diff(pressure, q) for q in coords])
    zero(B.trace(), 'the actual fluid is incompressible')
    zero(u.diff(t)+B*u+gradp-nu*u.applyfunc(lap), 'full unforced NS including canonical pressure')
    point = {s.sin(x): 0, s.cos(x): 1, s.sin(y): 0, s.cos(y): 1,
             s.sin(z): s.Rational(3, 5), s.cos(z): s.Rational(4, 5)}
    w = A*U.subs(point)
    B0 = B.subs(t, 0).subs(point)
    S0 = (B0+B0.T)/2
    G = B0*B0.T
    zero(w-A*s.Matrix([2, 4, -1]), 'the fixed Eulerian endpoint before noise')
    zero((w.T*S0*w)[0], 'physical stretching vanishes at this point for the entire exact history')
    wt = u.subs(point)
    Bt = B.subs(point)
    zero((wt.T*(Bt+Bt.T)*wt)[0], 'the vanishing physical rate is checked at every time')
    r = eps**2+w.dot(w)
    C = 2*G/r-2*((G*w)*w.T+w*(G*w).T)/r**2
    C -= 2*s.trace(G)*w*w.T/r**2
    C += 4*(w.T*G*w)[0]*w*w.T/r**3
    derivative = s.factor(nu*s.trace(S0*C))
    target = 24*nu*A**3*(eps**2+7*A*A)/(eps**2+21*A*A)**2
    zero(derivative-target, 'positive actual noisy-orientation defect without physical stretching')
    zero(s.limit(target, eps, 0)-8*nu*A/21,
         'the transfer-defect coefficient persists as the regularizer decreases')
    return dict(flow='u=A exp(-nu t)(5sin z-cos y,-sin x+5cos z,-sin y-cos x)',
                pressure='A^2 exp(-2nu t)(27-|U|^2)/2',
                fixed_point='x=y=0, sin z=3/5, cos z=4/5',
                actual_physical_alpha='zero at this point for all times',
                initial_noisy_reward=0,
                noisy_reward_derivative=str(target),
                derivative_coefficient_eps_zero_limit='8nu A/21; no stochastic limit interchange claimed',
                positive_interval='exists delta>0: bar_a(t,x*)>0 for 0<t<delta, analytic',
                regime='actual global unforced positive-viscosity NS, every finite amplitude',
                new_sign_induction_or_invariant_claim=False)


def main():
    print(json.dumps(dict(status='all finite exact checks passed',
        chains=regularized_chain_rules(),gap=cancellation_and_scaling(),
        tensor=angular_tensor_projection(),actual_NS=actual_unforced_transfer_fixture(),
        new_Lean_declarations=0,arbitrary_data_regularity='OPEN'),indent=2))


if __name__ == '__main__':
    main()
