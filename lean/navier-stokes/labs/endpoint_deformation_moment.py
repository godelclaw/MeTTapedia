"""Fixed-endpoint deformation moments on an exact unforced cellular flow.

The backward diffusion, stopping argument, invariant cone and moment
lower bounds are analytic. These finite checks verify their coefficients
and physical identities; they do not certify a stochastic theorem in Lean
or estimate arbitrary NS histories.
"""

import json

import sympy as s


def zero(expr, label):
    value = s.factor(s.trigsimp(s.expand(expr)))
    if value != 0:
        value = s.simplify(value)
    if value != 0:
        raise AssertionError((label, value))


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def actual_fluid():
    x, y, z, t = s.symbols('x y z t', real=True)
    A, nu = s.symbols('A nu', positive=True)
    coords = (x, y, z)
    a = A*s.exp(-2*nu*t)
    u = a*s.Matrix([s.sin(x)*s.cos(y), -s.cos(x)*s.sin(y), 0])
    p = a*a*(s.cos(2*x)+s.cos(2*y))/4
    B = u.jacobian(coords)
    grad = lambda f: s.Matrix([s.diff(f, q) for q in coords])
    lap = lambda f: sum(s.diff(f, q, 2) for q in coords)
    for i, expr in enumerate(u.diff(t)+B*u+grad(p)-nu*u.applyfunc(lap)):
        zero(expr, ('full unforced NS equation', i))
    zero(B.trace(), 'incompressibility')
    w = s.Matrix([s.diff(u[2], y)-s.diff(u[1], z),
                  s.diff(u[0], z)-s.diff(u[2], x),
                  s.diff(u[1], x)-s.diff(u[0], y)])
    for i, expr in enumerate(w-s.Matrix([0, 0, 2*a*s.sin(x)*s.sin(y)])):
        zero(expr, ('actual curl', i))
    for i, expr in enumerate(B*w):
        zero(expr, ('zero physical vortex stretching for the complete history', i))
    for i in range(3):
        zero(B[i, 2], ('the deformation fixes the vertical direction', i))
        zero(B[2, i], ('the vertical flow component decouples', i))
    zero(p.subs(t, 0)-A*A*(s.cos(2*x)+s.cos(2*y))/4,
         'canonical pressure is retained')
    for i, expr in enumerate(w.subs({x: 0, y: 0})):
        zero(expr, ('the fixed endpoint has zero actual vorticity', i))
    c, d = s.symbols('c d', real=True)
    local_B = s.Matrix([[c, -d], [d, -c]])
    eplus, eminus = s.Matrix([1, 1]), s.Matrix([1, -1])
    for expr in local_B.T*local_B*eplus-(c-d)**2*eplus:
        zero(expr, 'first singular-value eigendirection')
    for expr in local_B.T*local_B*eminus-(c+d)**2*eminus:
        zero(expr, 'second singular-value eigendirection')
    zero(s.cos(x)*s.cos(y)+s.sin(x)*s.sin(y)-s.cos(x-y),
         'global gradient operator norm is at most the amplitude')
    zero(s.cos(x)*s.cos(y)-s.sin(x)*s.sin(y)-s.cos(x+y),
         'the other singular value has the same bound')
    energy = a*a/2
    enstrophy = a*a
    zero(s.diff(energy, t)+2*nu*enstrophy, 'exact normalized kinetic-energy identity')
    H = s.symbols('H', positive=True)
    zero(s.integrate(2*a, (t, 0, H))-A*(1-s.exp(-2*nu*H))/nu,
         'actual global BKM cost is linear in A/nu')
    return dict(velocity='A exp(-2 nu t)(sin x cos y,-cos x sin y,0)',
                pressure='A^2 exp(-4 nu t)(cos(2x)+cos(2y))/4',
                normalized_energy='A^2 exp(-4 nu t)/2',
                actual_BKM='A(1-exp(-2 nu H))/nu',
                actual_vorticity_at_fixed_endpoint=0,
                direction='vertical wherever vorticity is nonzero')


def killed_backward_barrier():
    x, y = s.symbols('x y', real=True)
    a, nu, delta, k = s.symbols('a nu delta k', positive=True)
    gaussian = s.exp(-a*y*y/(2*nu))
    psi = gaussian*s.cos(k*x)*s.cos(k*y)
    # In lookback time a'=2 nu a and the drift is the NEGATIVE fluid.
    drift = s.Matrix([-a*s.sin(x)*s.cos(y), a*s.cos(x)*s.sin(y)])
    generator = 2*nu*a*s.diff(psi, a)
    generator += nu*(s.diff(psi, x, 2)+s.diff(psi, y, 2))
    generator += drift.dot(s.Matrix([s.diff(psi, x), s.diff(psi, y)]))
    price = (1+delta*delta)*a+2*nu*k*k
    remainder = a*(delta*delta-y*y)*psi
    remainder += a*a*y*(y-s.cos(x)*s.sin(y))*psi/nu
    remainder += a*k*s.sin(x)*s.cos(y)*s.sin(k*x)*s.cos(k*y)*gaussian
    remainder += a*k*(2*y-s.cos(x)*s.sin(y))*s.sin(k*y)*s.cos(k*x)*gaussian
    zero(s.exp(a*y*y/(2*nu))*(generator+price*psi-remainder),
         'literal nonautonomous killed-generator identity with four nonnegative terms')
    # Positivity of these four terms on |x|,|y|<delta<pi/2 and
    # k=pi/(2delta) is an elementary analytic sine/cosine inequality.
    # Stopping at the first exit gives the probability bound in the proof.
    zero(price.subs({delta: s.Rational(1, 4), k: 2*s.pi})
         -(s.Rational(17, 16)*a+8*s.pi*s.pi*nu),
         'fixed-square survival price')
    return dict(test='exp(-a(s)y^2/(2nu)) cos(pi x/(2delta)) cos(pi y/(2delta))',
                drift='-u(t-s)', amplitude_derivative='2 nu a',
                survival_lower='exp(-(1+delta^2) integral a - nu pi^2 t/(2delta^2))',
                boundary='zero at first exit from the square',
                stochastic_stopping_and_positivity='analytic, not a finite symbolic theorem')


def matrix_cone_and_moments():
    c, d, q, a = s.symbols('c d q a', real=True)
    v1 = s.symbols('v1', positive=True)
    v = s.Matrix([v1, q*v1])
    B = a*s.Matrix([[c, -d], [d, -c]])
    velocity = B.T*v
    ratio_prime = (velocity[1]-q*velocity[0])/v1
    zero(ratio_prime+a*(d*(1+q*q)+2*c*q),
         'the correct right-ordered physical deformation gives the cone ratio law')
    delta = s.symbols('delta', positive=True)
    cone_margin = (1-delta*delta)-s.Rational(5, 4)*delta*delta
    growth = 1-s.Rational(3, 2)*delta*delta
    zero(cone_margin.subs(delta, s.Rational(1, 4))-s.Rational(55, 64),
         'strict inward cone margin')
    zero(growth.subs(delta, s.Rational(1, 4))-s.Rational(29, 32),
         'pathwise stretching lower rate')
    # A noncommuting inverse-Jacobian check prevents replacing J B by B J.
    K = s.Matrix([[2, 1], [1, 1]])
    J = K.inv()
    strain = s.Matrix([[3, -1], [1, -3]])
    Kprime = -strain*K
    for expr in -J*Kprime*J-J*strain:
        zero(expr, 'inverse derivative has RIGHT multiplication by the physical gradient')
    require(J*strain != strain*J, 'the order check is noncommuting')
    p = s.symbols('p', positive=True)
    exponent = p*growth-(1+delta*delta)
    zero(exponent.subs({p: 2, delta: s.Rational(1, 4)})-s.Rational(3, 4),
         'second-moment stretching exceeds the confinement probability cost')
    zero(exponent.subs({p: 1, delta: s.Rational(1, 4)})+s.Rational(5, 32),
         'the same argument does NOT give an exponential first-moment lower bound')
    delta2 = (p-1)/(2+3*p)
    zero(s.expand(p*(1-s.Rational(3, 2)*delta2)-(1+delta2))-(p-1)/2,
         'every fixed p>1 admits a positive exponent with its own fixed square')
    zero(s.Rational(1, 3)-delta2-5/(3*(2+3*p)),
         'the chosen square remains inside the strict cone regime')
    A, nu, t = s.symbols('A nu t', positive=True)
    integrated_a = A*(1-s.exp(-2*nu*t))/(2*nu)
    lower2 = s.Rational(3, 4)*integrated_a-8*s.pi*s.pi*nu*t
    zero(lower2-(3*A*(1-s.exp(-2*nu*t))/(8*nu)-8*s.pi*s.pi*nu*t),
         'fixed-endpoint second-moment exponent')
    root2 = lower2/2
    zero(root2-(3*A*(1-s.exp(-2*nu*t))/(16*nu)-4*s.pi*s.pi*nu*t),
         'RMS exponent retains the correct square-root factors')
    zero((3*A*(1-s.exp(-2*nu*t))/(16*nu)).subs(t, 1/(4*nu))
         -3*(1-s.exp(-s.Rational(1, 2)))*A/(16*nu),
         'lower amplitude exponent on the fixed integration interval')
    zero((-4*s.pi*s.pi*nu*t).subs(t, 1/(2*nu))+2*s.pi*s.pi,
         'lower confinement exponent on that interval')
    zero(1/(2*nu)-1/(4*nu)-1/(4*nu), 'length of the integration interval')
    return dict(second_moment_lower='E||J_t(A_t(0))||op^2 >= exp(3A(1-exp(-2nu t))/(8nu)-8pi^2 nu t)',
                RMS_integral_lower='(4nu)^(-1) exp(3(1-exp(-1/2))A/(16nu)-2pi^2)',
                RMS_integral_horizon='1/(2nu)',
                p_above_one='delta^2=(p-1)/(2+3p); exponent=(p-1) integral a/2 - nu pi^2 t/(2delta^2)',
                first_moment_lower_claimed=False,
                finite_exponential_original_allowance_refuted=False,
                polynomial_higher_moment_prices='excluded for every fixed p>1 and fixed nu',
                actual_Cauchy_vector_bound='|J_t(A_t(0)) omega0(A_t(0))| <= 2A pathwise',
                scope='exact globally regular planar flow embedded in 3D, at every finite amplitude')


def main():
    print(json.dumps(dict(status='all finite exact checks passed',fluid=actual_fluid(),
        backward_barrier=killed_backward_barrier(),deformation=matrix_cone_and_moments(),
        arbitrary_data_regularity='OPEN',new_Lean_theorems=0),indent=2))


if __name__ == '__main__':
    main()
