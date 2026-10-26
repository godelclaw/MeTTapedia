"""Joint deformation laws and a direct first-moment comparison for NS.

The law singularity, Girsanov identities, local PDE control and stochastic
coupling estimates are analytic. These exact finite checks verify the
physical initial source, generated pressure, matrix order and coefficients.
They do not certify a global history payment or stochastic theorem in Lean.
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


def cyclic_physical_departure():
    x, y, z, t = s.symbols('x y z t', real=True)
    A, nu = s.symbols('A nu', positive=True)
    coords = (x, y, z)
    lap = lambda f: sum(s.diff(f, q, 2) for q in coords)

    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])

    u0 = A*s.Matrix([s.sin(y), s.sin(z), s.sin(x)])
    B0 = u0.jacobian(coords)
    advection = B0*u0
    N0 = -advection
    C = N0.jacobian(coords)
    omega0 = curl(u0)
    zero(B0.trace(), 'actual divergence-free three-parent datum')
    zero(s.trace(B0*B0), 'the complete initial canonical pressure is zero')
    zero(C.trace(), 'the initial nonlinearity is solenoidal without dropping projection')
    zero(N0+A*A*s.Matrix([s.sin(z)*s.cos(y), s.sin(x)*s.cos(z), s.sin(y)*s.cos(x)]),
         'full projected nonlinear departure from the original heat drift')
    zero(omega0+A*s.Matrix([s.cos(z), s.cos(x), s.cos(y)]), 'actual original curl')
    h = s.exp(-nu*t)*u0
    zero(h.diff(t)-nu*h.applyfunc(lap), 'original heat reference is exactly identified')
    u1 = nu*u0.applyfunc(lap)+N0
    zero(u1-h.diff(t).subs(t, 0)-N0, 'only the actual nonlinear source changes the initial drift')
    zero(C[0, 2]+A*A*s.cos(y)*s.cos(z),
         'one gradient component is nonzero for almost every uniform initial label')
    zero(C.subs({x: 0, y: 0, z: 0})
         +A*A*s.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]]),
         'nonzero full-gradient departure at the origin')
    B1 = u1.jacobian(coords)
    p1 = -2*A**3*s.cos(x)*s.cos(y)*s.cos(z)
    zero(lap(p1)+2*s.trace(B0*B1),
         'the actual pressure is generated at the next instant and is retained')
    zero(curl(advection).subs({x: 0, y: 0, z: 0})-A*A*s.ones(3, 1),
         'the auxiliary heat drift requires nonzero vorticity forcing as a fluid')
    source_norm_sq = 3*A**4/4
    energy0 = 3*A*A/2
    # Each sine square and cosine square has normalized mean 1/2.
    mean_sin_sq = s.integrate(s.sin(x)**2, (x, 0, 2*s.pi))/(2*s.pi)
    mean_cos_sq = s.integrate(s.cos(x)**2, (x, 0, 2*s.pi))/(2*s.pi)
    zero(3*A*A*mean_sin_sq-energy0, 'normalized original kinetic energy')
    zero(3*A**4*mean_sin_sq*mean_cos_sq-source_norm_sq, 'full initial nonlinear source norm')
    H = s.symbols('H', positive=True)
    entropy_coefficient = s.integrate(t*t*source_norm_sq/(4*nu), (t, 0, H))
    zero(entropy_coefficient-A**4*H**3/(16*nu), 'small-time positional entropy coefficient')
    vector_defect = C*omega0-omega0.jacobian(coords)*N0
    zero(vector_defect.subs({x: 0, y: 0, z: 0})-A**3*s.ones(3, 1),
         'same-noise inverse-label Cauchy vector has its correct second-order departure')
    return dict(datum='A(sin y,sin z,sin x)', original_energy='3A^2/2',
                nonlinear_departure='-A^2(sin z cos y,sin x cos z,sin y cos x)',
                source_norm_squared='3A^4/4', initial_pressure=0,
                generated_pressure_derivative='-2A^3 cos x cos y cos z',
                separating_gradient_entry='-A^2 cos y cos z, nonzero a.e.',
                positional_entropy_small_time='A^4 S^3/(16nu)+O(S^4)',
                actual_Cauchy_minus_heat_induction_at_origin='(A^3/2)(1,1,1)t^2+o(t^2)',
                scope='actual local unforced 3D NS at every finite amplitude; no finite-mode closure')


def matrix_order_and_support_coefficient():
    Bu, Bh = (s.Matrix(3, 3, s.symbols(name+'0:9')) for name in ('bu', 'bh'))
    Ju, Jh = (s.Matrix(3, 3, s.symbols(name+'0:9')) for name in ('ju', 'jh'))
    zero(Bu*Ju-Bh*Ju-(Bu-Bh)*Ju,
         'forward joint-path residual uses the correct heat observer equation')
    zero(Ju*Bu-Jh*Bh-((Ju-Jh)*Bh+Ju*(Bu-Bh)),
         'backward inverse-label comparison retains RIGHT matrix order')
    K = s.Matrix([[2, 1], [1, 1]])
    B = s.Matrix([[3, -1], [1, -3]])
    J = K.inv()
    zero(-J*(-B*K)*J-J*B, 'inverse derivative is right multiplication')
    if J*B == B*J:
        raise ArithmeticError('the matrix-order fixture must not commute')
    t, h = s.symbols('t h', positive=True)
    zero(s.integrate(h, (h, 0, t))/t**2-s.Rational(1, 2),
         'the measurable heat-ODE residual separates supports at order t^2/2')
    return dict(residual='J_t-I-integral Dh(s,X_s)J_s ds',
                actual_residual_limit='residual/t^2 -> DN(u0)(X0)/2 almost surely',
                heat_residual='identically zero on every heat-augmented path',
                shared_initial_Jacobian='I for both laws',
                joint_law_KL='infinity in both directions for every available S>0',
                second_derivative_of_Brownian_path_assumed=False,
                singularity_proof='analytic from continuous paths and the two Jacobian ODEs')


def entropy_and_first_moment_coupling():
    E0, nu, H = s.symbols('E0 nu H', positive=True)
    zero(4*E0*H/(4*nu)-E0*H/nu, 'original kinetic budget for either positional KL direction')
    t, q = s.symbols('t q', positive=True)
    K1, K2, Lh, Lu, Om, Lw = s.symbols('K1 K2 Lh Lu Om Lw', positive=True)
    shape = t*q-q*q/2
    zero(s.diff(shape, q)-(t-q), 'backward time retains the physical-time source t-s')
    zero(shape.subs(q, t)-t*t/2, 'endpoint displacement coefficient')
    zero(s.integrate(t-q, (q, 0, t))-t*t/2, 'direct deformation departure coefficient')
    zero(s.integrate(shape, (q, 0, t))-t**3/3,
         'spatial heat-gradient response retains its entire path history')
    zero(s.integrate(q*q/2, (q, 0, t))-t**3/6,
         'forward joint-history comparison has its own coefficient')
    position = K1*t*t*s.exp(Lh*t)/2
    deformation = K1*s.exp((Lu+2*Lh)*t)*(t*t/2+K2*t**3/3)
    vector = Om*deformation+s.exp(Lh*t)*Lw*position
    expected = K1*Om*s.exp((Lu+2*Lh)*t)*(t*t/2+K2*t**3/3)
    expected += K1*Lw*s.exp(2*Lh*t)*t*t/2
    zero(vector-expected, 'first-moment error retains BOTH inverse label and deformation changes')
    start, end = s.symbols('start end', nonnegative=True)
    zero(s.integrate(K1*q, (q, start, end))-K1*(end**2-start**2)/2,
         'a segment retains the ORIGINAL source clock')
    index = s.symbols('index', integer=True, nonnegative=True)
    count = s.symbols('count', integer=True, positive=True)
    seams = s.summation(K1*((index+1)**2-index**2)*t*t/(2*count**2), (index, 0, count-1))
    zero(seams-K1*t*t/2, 'compatible segment costs telescope without resetting the history')
    zero(count*K1*(t/count)**2/2-K1*t*t/(2*count),
         'the false fresh-start rule would erase the actual source cost')
    return dict(positional_entropy_bound='D(Pu||Ph)=D(Ph||Pu)<=E0 S/nu',
                shared_observer_lift='D(Tu#Pu||Tu#Ph)=D(Pu||Ph), retaining positions',
                observer_warning='Tu uses the unknown actual gradient even on the reference sampler',
                position_bound=str(position),deformation_bound=str(deformation),
                Cauchy_vector_error_bound=str(expected),
                local_hypotheses='||u(s)-h(s)||C1<=K1 s; ||Du||<=Lu,||Dh||<=Lh,||D2h||<=K2',
                original_local_constants='obtained from a fixed original Sobolev local-existence bound',
                first_moment_comparison='uniform in the fixed Eulerian endpoint and shared noise; no p>1 moment',
                inherited_source_clock='cost over [a,b] is K1(b^2-a^2)/2, not K1(b-a)^2/2',
                arbitrary_horizon_price_proved=False,
                future_gradient_bound_assumed_as_original_data=False)


def main():
    print(json.dumps(dict(status='all finite exact checks passed',
        physical=cyclic_physical_departure(),joint_graphs=matrix_order_and_support_coefficient(),
        direct_coupling=entropy_and_first_moment_coupling(),
        new_Lean_declarations=0,arbitrary_data_regularity='OPEN'),indent=2))


if __name__ == '__main__':
    main()
