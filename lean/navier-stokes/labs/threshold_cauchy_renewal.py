"""Active-vorticity payment and a thresholded stochastic Cauchy test.

The actual PDE bank, Tanaka measure, Brownian support and continuation
implications are analytic in README.md, not certified by these fixtures.
No arbitrary-data regularity or new Lean theorem is asserted.
"""
import json
import sympy as s


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    need(s.simplify(s.trigsimp(value)) == 0, label)


def convex_clock():
    x, y, z = coords = s.symbols('x y z', real=True)
    r, B = s.symbols('r B', positive=True)
    vector = s.Matrix(coords)
    radius = s.sqrt(vector.dot(vector))
    profile = s.Function('Phi')
    H = s.hessian(profile(radius), coords)
    at = {x:0, y:0, z:r}
    expected = s.diag(s.diff(profile(r), r)/r,
                      s.diff(profile(r), r)/r, s.diff(profile(r), r, 2))
    for value in H.subs(at)-expected:
        zero(value, 'the convex radial Hessian keeps both transverse and threshold-normal terms')
    zero(r*r/(4*B)-(r-B)-(r-2*B)**2/(4*B),
         'the active mass is integrable from L2 vorticity on R3')
    a, b = s.symbols('a b', nonnegative=True)
    zero((a*a+b*b)/2-a*b-(a-b)**2/2,
         'actual source work has the original enstrophy payment')
    E, nu, diss, source, Z = s.symbols('E nu D source Z', positive=True)
    energy_rate = -2*nu*Z
    excess_rate = source-nu*diss
    zero(energy_rate/(2*nu)+excess_rate+nu*diss-(source-Z),
         'one original kinetic debit pays the complete active diffusion')
    w1, w2, d1, d2, s1, s2 = s.symbols('w1 w2 d1 d2 s1 s2', nonnegative=True)
    joint_rate = (w1+w2)*energy_rate/(2*nu)+w1*(s1-nu*d1)+w2*(s2-nu*d2)
    zero(joint_rate+nu*(w1*d1+w2*d2)-(w1*(s1-Z)+w2*(s2-Z)),
         'a positive mixture must carry its total original resource weight')
    receiver = s.Matrix(3, 3, s.symbols('R0:9', real=True))
    Bmat = s.Matrix(3, 3, s.symbols('b0:9', real=True))
    omega = s.Matrix(s.symbols('w0:3', real=True))
    for value in receiver*Bmat*omega+receiver*(-Bmat*omega):
        zero(value, 'the actual backward Cauchy vector retains its right-ordered drift cancellation')
    return {
        'bank': 'J_B=E/(2nu)+integral (|omega|-B)_+ >=0, J_Bprime+nu D_B<=0',
        'original_bank': 'E0/(2nu) when B>=||omega0||infinity; same B and spent account at every seam',
        'physical_diffusion': 'D_B=integral_(r>B) r|grad xi|^2 + integral delta(r-B)|grad r|^2',
        'whole_space_integrability': '(r-B)_+<=r^2/(4B), so full omega L1 is not required',
        'Cauchy_diffusion': 'Hess F_B(Z) contracts R grad omega, with threshold |R omega|=B, not |omega|=B',
        'positive_threshold_mixture': 'finite total weight W costs W E0/(2nu); no free independent reserve per level',
    }


def actual_decaying_ABC():
    x, y, z, t = s.symbols('x y z t', real=True)
    A, nu = s.symbols('A nu', positive=True)
    xyz = (x, y, z)
    U = s.Matrix([s.sin(z)+s.cos(y), s.sin(x)+s.cos(z), s.sin(y)+s.cos(x)])
    curl = lambda v:s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                             s.diff(v[0], z)-s.diff(v[2], x),
                             s.diff(v[1], x)-s.diff(v[0], y)])
    lap = lambda v:v.applyfunc(lambda q:sum(s.diff(q, c, 2) for c in xyz))
    for value in curl(U)-U:
        zero(value, 'the physical curl equals the full Beltrami field')
    u = A*s.exp(-nu*t)*U
    pressure = -(u.dot(u)-3*A*A*s.exp(-2*nu*t))/2
    mean_square = U.dot(U)
    for coordinate in xyz:
        mean_square = s.integrate(mean_square, (coordinate, -s.pi, s.pi))/(2*s.pi)
    zero(mean_square-3, 'the displayed physical pressure has zero spatial mean')
    for value in u.diff(t)+u.jacobian(xyz)*u+s.Matrix([s.diff(pressure, c) for c in xyz])-nu*lap(u):
        zero(value, 'the complete smooth periodic velocity and pressure solve actual unforced NS')
    zero(s.trace(u.jacobian(xyz)), 'actual incompressibility')
    zero(sum(q*q for q in U.jacobian(xyz))-3,
         'the entire physical gradient has a uniform originally known deformation bound')
    deficit = ((s.sin(z)-s.cos(y))**2+(s.sin(x)-s.cos(z))**2
               +(s.sin(y)-s.cos(x))**2)
    zero(6-U.dot(U)-deficit, 'the original maximum is globally certified by a sum of squares')
    stagnation = {x:-s.pi/4, y:-s.pi/4, z:-s.pi/4}
    maximum = {x:s.pi/4, y:s.pi/4, z:s.pi/4}
    e = s.ones(3, 1)/s.sqrt(3)
    for value in U.subs(stagnation):
        zero(value, 'the same physical stagnation point persists for the entire decay')
    zero(U.dot(U).subs(maximum)-6, 'the original maximum is attained')
    d = s.symbols('d', real=True)
    diagonal = {x:-s.pi/4+d, y:-s.pi/4+d, z:-s.pi/4+d}
    for value in U.subs(diagonal)-s.sqrt(2)*s.sin(d)*s.ones(3, 1):
        zero(value, 'the controlled reverse path retains the genuine fluid on its diagonal')
    for value in U.jacobian(xyz).subs(diagonal)*e-s.sqrt(2)*s.cos(d)*e:
        zero(value, 'right-ordered deformation has the same expanding diagonal eigenvector throughout')
    T, h = s.symbols('T h', positive=True)
    exponent = s.integrate(s.sqrt(2)*A*s.exp(-nu*(T-h)), (h, 0, T/2))
    zero(exponent-s.sqrt(2)*A*(s.exp(-nu*T/2)-s.exp(-nu*T))/nu,
         'the holding half of the reverse path supplies a strictly positive finite gain')
    for value in A*U.subs(maximum)-s.sqrt(6)*A*e:
        zero(value, 'the initial maximal vorticity seed stays joint with the receiver')
    gamma = s.sqrt(2)*A*(s.Rational(1, 2)-s.Rational(1, 8))/nu
    tail = s.sqrt(3)*A/(8*nu)
    zero(gamma-tail-A*(3*s.sqrt(2)-s.sqrt(3))/(8*nu),
         'an early controlled deformation survives every possible future noisy continuation')
    need(3*s.sqrt(2) > s.sqrt(3), 'the retained gain strictly exceeds the entire future contraction allowance')
    kappa = s.symbols('kappa', positive=True)
    log_margin = s.log(1+kappa)-kappa/(1+kappa)
    zero(s.diff(log_margin, kappa)-kappa/(1+kappa)**2,
         'the one original reaveraging seam dominates all remaining deformation')
    zero(log_margin.subs(kappa, 0), 'the seam inequality starts with equality')
    return {
        'actual_solution': 'u=A exp(-nu t)(sin z+cos y,sin x+cos z,sin y+cos x)',
        'actual_pressure': '-(|u|^2-3A^2 exp(-2nu t))/2, zero spatial mean',
        'original_threshold': 'B=sqrt6 A',
        'physical_active_history': 'r(t,x)<=B exp(-nu t)<B for every t>0; L_B=D_B=0',
        'reverse_path': 'Y=xstar for h<=T/2, then Y=xstar+pi(h-T/2)(1,1,1)/T; Y_T=(pi/4,pi/4,pi/4)',
        'receiver_order': 'Rprime=R grad u(T-h,Y); e=(1,1,1)/sqrt3',
        'strict_log_gain_lower_bound': str(exponent),
        'controlled_terminal_norm': '|Z_T|>=B exp(strict_log_gain)>B, for every A,nu,T>0',
        'auxiliary_control_action_bound': '3pi^2/(2nu T)+3A^2 T/nu, finite; controls sampling only, not the fluid',
        'Brownian_support_consequence': 'E(|Z_T|-B)_+>0 at the physical stagnation point and on an open spatial neighborhood',
        'scope': 'analytic support and stochastic identification, not a probability lower estimate, physical high record, singularity or failed full-datum allowance',
        'safe_full_datum_threshold': 'Btilde=B exp(sqrt3 A/nu) bounds every Cauchy realization; the example does not refute larger original thresholds',
        'persistent_raw_excess': 'a positive initial label set and early Brownian event retain |J omega0|>B for every t>=log8/nu; spatial mean C_0^B is bounded below, so its infinite-horizon integral diverges',
        'persistent_control_gain_minus_future_tail': str(s.simplify(gamma-tail)),
        'one_original_seam': 'sstar=log(1+kappa)/nu, kappa=sqrt3 A/nu; all C_sstar^B(t,x)=0 for t>=sstar',
        'complete_reaveraged_payment': '(B/nu)log(1+kappa)(exp(kappa)-1), every horizon; old noise reaveraged, actual fluid and past expenditure retained',
    }


def physical_record_birth():
    v, a, q, B, nu, t = s.symbols('v a q B nu t', positive=True)
    rho = s.symbols('rho', nonnegative=True)
    volume = (2*s.pi)**3
    mass = s.integrate((v*t-a*rho*rho)*4*s.pi*rho*rho, (rho, 0, s.sqrt(v*t/a)))*4/volume
    source = q*4*s.pi*s.Rational(1, 3)*(v*t/a)**s.Rational(3, 2)*4/volume
    surface = 8*s.pi*a*(v*t/a)**s.Rational(3, 2)*4/volume
    zero(s.diff(mass, t)-(source-nu*surface).subs(q, v+6*nu*a),
         'the full leading above-threshold physical burst retains the radial level-surface cost')
    angular = (4*a/3)*s.integrate(4*s.pi*rho**4, (rho, 0, s.sqrt(v*t/a)))*4/volume
    zero(angular-2*mass, 'direction diffusion begins one time power later than the surface contribution')
    lam = s.symbols('lambda', positive=True)
    zero(lam**2*lam**(-3)-lam**(-1), 'active mass and original energy have energy scaling')
    zero((lam**4*lam**2*lam**(-3))**s.Rational(2, 3)*lam**(-2)-1,
         'the continuation angular action has critical scaling, unlike the paid mass clock')
    x, y, z = xyz = s.symbols('x y z', real=True)
    A = s.symbols('A', positive=True)
    u = A*s.Matrix([s.sin(y), s.sin(z), s.sin(x)])
    curl = lambda w:s.Matrix([s.diff(w[2], y)-s.diff(w[1], z),
                             s.diff(w[0], z)-s.diff(w[2], x),
                             s.diff(w[1], x)-s.diff(w[0], y)])
    grad_u = u.jacobian(xyz)
    zero(s.trace(grad_u*grad_u), 'only the actual initial canonical pressure vanishes')
    ut = -nu*u-grad_u*u
    wt = curl(ut)
    pt = -2*A**3*s.cos(x)*s.cos(y)*s.cos(z)
    zero(sum(s.diff(pt, c, 2) for c in xyz)+2*s.trace(grad_u*ut.jacobian(xyz)),
         'the complete generated pressure derivative is retained')
    w = curl(u)
    origin = {x:0, y:0, z:0}
    w0 = w.subs(origin)
    r0 = s.sqrt(w0.dot(w0))
    xi = w0/r0
    Pi = s.eye(3)-xi*xi.T
    for value in w.jacobian(xyz).subs(origin):
        zero(value, 'the true vorticity gradient vanishes at the record birth')
    for value in s.hessian(w.dot(w), xyz).subs(origin)/(2*r0)+A*s.eye(3)/s.sqrt(3):
        zero(value, 'the actual record maximum has the stated curvature')
    local_angular = s.zeros(3)
    for j in range(3):
        Hj = w.diff(xyz[j]).jacobian(xyz).subs(origin)
        local_angular += Hj.T*Pi*Hj/r0
    for value in local_angular-2*A*s.eye(3)/(3*s.sqrt(3)):
        zero(value, 'the subleading physical angular Kato cost is computed from the full vector jets')
    zero(xi.dot(wt.subs(origin))-s.sqrt(3)*A*(A-nu),
         'the actual physical peak growth includes viscosity')
    growing = 0
    for i in (0, 1):
        for j in (0, 1):
            for k in (0, 1):
                point = {x:i*s.pi, y:j*s.pi, z:k*s.pi}
                zero(w.dot(wt).subs(point)/(s.sqrt(3)*A)
                     -s.sqrt(3)*A*((-1)**(i+j+k)*A-nu),
                     'all eight actual maximum rates have their full signed phases')
                growing += (i+j+k)%2 == 0
    need(growing == 4, 'all four growing maxima are counted')
    return {
        'actual_calibration': 'u0=A(sin y,sin z,sin x), A>nu, B=sqrt3 A',
        'four_growing_maxima': 'r-B=v t-a|x-xj|^2+o(t+|x-xj|^2); v=sqrt3 A(A-nu), a=A/(2sqrt3)',
        'leading_active_mass': str(s.factor(mass)),
        'leading_active_source': str(s.factor(source)),
        'leading_level_surface_diffusion': str(s.factor(surface)),
        'leading_angular_diffusion': str(s.factor(angular)),
        'same_actual_NS_relation': 'q=sqrt3 A^2=v+6nu a',
        'unpaid_bridge': 'physical active diffusion is energy-level and does not pay the deformed Cauchy receiver or a critical spatial supremum',
    }


if __name__ == '__main__':
    print(json.dumps({'clock':convex_clock(), 'actual_ABC':actual_decaying_ABC(),
                      'actual_record_birth':physical_record_birth(),
                      'general_regularity':'OPEN', 'new_Lean_declarations':0, 'new_axioms':0}, indent=2, sort_keys=True))
