"""Exact identities for incompressible path laws and their currents.

The actual transition-density competitors and strict entropy improvement
are analytic arguments in README.md. The finite density fixture below is
an algebraic snapshot, not an actual NS transition kernel or Lean proof.
"""
import json
import sympy as s

from current_spectrum_renewal import require, zero
from optimal_cubic_gauge import am, cosine, cross, f, wh
from solenoidal_geometric_cost import harmonic
from solenoidal_geometric_cost import add, eqv, scale
from parent_history_packet import conv, reference_jets
from cyclic_pressure_history import velocity_time_jets


def differential_geometry():
    x = s.symbols('x0:3', real=True)
    r = s.Function('rho')(*x)
    phi = s.Function('phi')(*x)
    u = s.Matrix([s.Function('u'+str(i))(*x) for i in range(3)])
    grad = lambda q: s.Matrix([s.diff(q, z) for z in x])
    div = lambda v: sum(s.diff(v[i], x[i]) for i in range(3))
    curl = lambda v: s.Matrix([s.diff(v[(i+2) % 3], x[(i+1) % 3])
                              -s.diff(v[(i+1) % 3], x[(i+2) % 3]) for i in range(3)])
    z = grad(r).cross(grad(phi))
    zero(div(z), 'every label-conditioned perturbation is divergence free')
    zero(grad(r).dot(z), 'the perturbation is tangent to every conditional-density level')
    zero(div(r*z), 'the complete conditional Fokker--Planck equation is unchanged')
    psi = r*grad(r).dot(curl(u))
    zero(div(phi*r*u.cross(grad(r)))-r*u.dot(z)-phi*psi,
         'full local divergence identity fixes the sign of entropy variation')
    return dict(perturbation='z=chi grad rho cross grad(eta psi), psi=rho grad rho dot curl u',
                general_reference='replace u in psi and the action cross term by u-b_ref; the actual drift in Fokker--Planck remains u',
                exact=['div z=0', 'z dot grad rho=0', 'div(rho z)=0'],
                local_identity='rho u dot z + chi eta psi^2 = div(chi eta psi rho u cross grad rho)',
                scope='generic differential identities; law construction and integrations are analytic')


def mean(q):
    value = q.get(f.ORIGIN, f.ZERO)
    require(value.y == 0, 'the spatial mean is real')
    return s.Rational(value.x)


def finite_density():
    u = [harmonic((0, 1, 0)), {}, {}]
    rho = f.add({f.ORIGIN: f.QQ_I(1)},
                f.scale(s.Rational(1, 4), f.add(cosine((1, 0, 0)),
                   cosine((0, 1, 0)), harmonic((0, 0, 1)))))
    eta = f.add({f.ORIGIN: f.QQ_I(1)}, f.scale(s.Rational(1, 4), cosine((1, 0, 0))))
    grad_r = f.grad(rho)
    omega = f.curl(u)
    psi = f.mul(rho, f.dot(grad_r, omega))
    z = cross(grad_r, f.grad(f.mul(eta, psi)))
    f.equal(f.trace(f.jac(z)), {}, 'complete finite perturbation is solenoidal')
    f.equal(f.dot(grad_r, z), {}, 'complete finite conditional current has zero divergence')
    J = mean(f.mul(eta, f.mul(psi, psi)))
    Q = mean(f.mul(rho, f.dot(z, z)))
    I = mean(f.mul(rho, f.dot(u, z)))
    A = mean(f.mul(rho, f.dot(u, u)))
    require(mean(rho) == 1 and J > 0 and Q > 0 and I == -J,
            'the independent full Fourier integral gives a strict downward variation')
    require(J*J <= A*Q, 'the optimized quadratic action remains nonnegative')
    eps = J/Q
    b = wh.addv(u, wh.scalev(eps, z))
    cost = mean(f.mul(rho, f.dot(b, b)))
    require(cost == A-J*J/Q and 0 <= cost < A, 'finite entropy quadratic decreases strictly')
    return dict(rho='1+(cos x+cos y+sin z)/4 >=1/4', eta='1+cos x/4 >=3/4',
                J=str(J), Q=str(Q), cross=str(I), original_action=str(A),
                epsilon=str(eps), new_action=str(cost), decrease=str(J*J/Q),
                modes_psi=len(psi), modes_z=[len(row) for row in z],
                scope='algebraic snapshot, NOT an actual full-initial-label transition kernel')


def physical_shear():
    x, y, z, t = s.symbols('x y z t', real=True)
    A, nu, H = s.symbols('A nu H', positive=True)
    u = s.Matrix([A*s.exp(-nu*t)*s.sin(y), 0, 0])
    xyz = (x, y, z)
    adv = s.Matrix([sum(u[j]*s.diff(u[i], xyz[j]) for j in range(3)) for i in range(3)])
    lap = s.Matrix([sum(s.diff(u[i], q, 2) for q in xyz) for i in range(3)])
    require(all(s.simplify(v) == 0 for v in u.diff(t)+adv-nu*lap),
            'the actual mean-zero periodic NS shear is unforced with p=0')
    vorticity = -s.diff(u[0], y)
    zero(vorticity+A*s.exp(-nu*t)*s.cos(y), 'actual shear vorticity is nonzero')
    action = s.integrate(A*A*s.exp(-2*nu*t)/2, (t, 0, H))/(4*nu)
    zero(action-A*A*(1-s.exp(-2*nu*H))/(16*nu**2), 'exact original NS path entropy')
    K, h, hz = s.symbols('K h h_z', positive=True)
    rho = K*h
    psi = rho*(-A*s.exp(-nu*t)*s.cos(y)*K*hz)
    zero(psi**2-A*A*s.exp(-2*nu*t)*s.cos(y)**2*K**4*h**2*hz**2,
         'the true transition-kernel third-coordinate factor gives strictly positive variation')
    return dict(u='A exp(-nu t) sin y e1, p=0; actual NS for every A,nu,H>0',
                mean='zero; no constant drift or winding argument',
                transition='rho^a=K_12^a(t,x,y) h_(nu t)(z-a3), K_12>0',
                positive_integrand='A^2 exp(-2nu t) cos(y)^2 K_12^4 h^2 (h_prime)^2',
                path_entropy='A^2(1-exp(-2nu H))/(16nu^2)',
                scope='NS identities exact; strict heat-kernel and path-law arguments analytic')


def whole_space_seed():
    x, y, z = xyz = s.symbols('x y z', real=True)
    nu, t, d = s.symbols('nu t d', positive=True)
    gauss = s.exp(-x*x-y*y-z*z)
    u0 = s.Matrix([s.diff(gauss, y), -s.diff(gauss, x), 0])
    div = lambda v: sum(s.diff(v[i], xyz[i]) for i in range(3))
    curl = lambda v: s.Matrix([s.diff(v[(i+2) % 3], xyz[(i+1) % 3])
                               -s.diff(v[(i+1) % 3], xyz[(i+2) % 3]) for i in range(3)])
    zero(div(u0), 'the initial Gaussian vortex is real solenoidal Schwartz')
    adv = s.Matrix([sum(u0[j]*s.diff(u0[i], xyz[j]) for j in range(3)) for i in range(3)])
    require(any(s.simplify(q) != 0 for q in curl(adv)),
            'the full nonlinear projected acceleration is nonzero; heat alone is not NS')
    require(s.simplify(div(adv)) != 0, 'the nonlinear canonical pressure source is nonzero')
    L = 1+4*nu*t
    heat_phi = L**s.Rational(-3, 2)*s.exp(-(x*x+y*y+z*z)/L)
    heat = s.Matrix([s.diff(heat_phi, y), -s.diff(heat_phi, x), 0])
    for q in heat:
        zero(s.diff(q, t)-nu*sum(s.diff(q, a, 2) for a in xyz), 'complete linear heat coefficient')
    omega = curl(heat)
    at0 = {a: 0 for a in xyz}
    zero(omega[2].subs(at0)-4*L**s.Rational(-5, 2), 'nonzero heat vorticity coefficient at the origin')
    kernel = (4*s.pi*nu*t)**s.Rational(-3, 2)*s.exp(-(x*x+y*y+(z-d)**2)/(4*nu*t))
    grad_kernel = s.Matrix([s.diff(kernel, a) for a in xyz])
    psi1 = (kernel*grad_kernel.dot(omega)).subs(at0)
    g = kernel.subs(at0)
    zero(psi1-2*d*g*g/(nu*t*L**s.Rational(5, 2)), 'strict whole-space leading coefficient')
    return dict(datum='A curl(0,0,exp(-|x|^2)), finite-energy Schwartz',
                sampling='finite compactly supported initial label probability; no uniform infinite-volume probability is claimed',
                nonlinearity='curl((u0 dot grad)u0) and pressure source are NONZERO',
                actual='u_A=A heat(u0_base)+O(A^2) on fixed horizon for small original A; full NS remainder retained',
                kernel='rho_A=g_(nu t)(x-a)+O(A) on compact positive-time sets, including one x derivative',
                positive_coefficient='psi_A(t,(0,0,d),0)/A -> 2d g_(nu t)(d)^2/[nu t(1+4nu t)^(5/2)]>0',
                scope='exact seed/leading coefficients; local NS and parabolic kernel perturbation analytic')


def entropy_and_current():
    J, Q, eps, nu = s.symbols('J Q epsilon nu', positive=True)
    change = (-2*eps*J+eps**2*Q)/(4*nu)
    zero(change.subs(eps, J/Q)+J**2/(4*nu*Q), 'strict exact finite entropy improvement')
    w1, w2 = s.symbols('w1 w2', real=True)
    weights = [w1, w2, 1-w1-w2]
    v = [s.Matrix(s.symbols('v'+str(i)+'_0:3', real=True)) for i in range(3)]
    mean_v = sum((w*a for w, a in zip(weights, v)), s.zeros(3, 1))
    total = sum(w*a.dot(a) for w, a in zip(weights, v))
    defect = sum(w*(a-mean_v).dot(a-mean_v) for w, a in zip(weights, v))
    zero(total-mean_v.dot(mean_v)-defect, 'fixing full Eulerian current gives the exact Jensen remainder')
    return dict(change='(-2epsilon J+epsilon^2 Q)/(4nu)', optimum='epsilon=J/Q; change=-J^2/(4nu Q)<0',
                reference='Brownian or any specified smooth original reference drift; action is int rho|b-b_ref|^2/(4nu)',
                all_times='same joint laws (X0,Xt) for EVERY t, hence same endpoints and uniform marginals on T3',
                competing_drifts='each b^a is divergence free; label-dependent and not claimed NS',
                current='fixing j=m u restores action=action(u)+int rho|b^a-u|^2/(4nu)',
                momentum_defect='on T3 if q=E[rho z], barycentric drift=u+epsilon q; residual=epsilon[q_t-nuDeltaq+B(u,q)+B(q,u)]+epsilon^2 B(q,q)',
                scope='optimizer identification fails in the stated path-law class; full-current Jensen identity is not an original-data regularity bound')


def original_reference():
    a = scale(-1, [harmonic((0, 0, 1)),
                  f.add(harmonic((3, 0, 0)), harmonic((0, 0, 1))),
                  f.add(harmonic((0, 4, 0), 'cos'), f.scale(-1, harmonic((3, 4, 0), 'cos')))])
    W = scale(s.Rational(1, 2), conv(conv(a, a), a))
    omega_W = f.curl(W)
    curl_energy = mean(f.dot(omega_W, omega_W))
    require(curl_energy > 0, 'the accepted actual original-relative germ has nonzero vorticity')
    nu = s.Rational(2, 7)
    U, pressure = velocity_time_jets(a, nu, 2)
    _, V = reference_jets(a, nu, 2)
    eqv(add(U[0], scale(-1, V[0])), [{}, {}, {}], 'original relative field starts at zero')
    eqv(add(U[1], scale(-1, V[1])), [{}, {}, {}], 'original relative first derivative is zero')
    eqv(add(U[2], scale(-1, V[2])), scale(2, W), 'canonical full NS/Oseen relative second derivative')
    return dict(datum='a=(-sin z,-sin3x-sin z,-cos4y+cos(3x+4y))',
                original='h=heat(u0), V_t-nuDeltaV+B(h,V)=0,V0=u0; never restarted',
                generated='e=u-V=t^2W+O(t^3), W=B(B(a,a),a)/2', curl_W_energy=str(curl_energy),
                pressure_modes=[len(p) for p in pressure], modes_W=[len(row) for row in W],
                detection='choose x with curlW!=0 and a=x+sqrt(nu t) curlW/|curlW|; grad rho/rho=curlW/[2sqrt(nu t)|curlW|]+O(1)',
                conclusion='actual NS diffusion is not the marginal/endpoints optimizer even relative to its ORIGINAL Oseen reference',
                scope='existing germ reused; near-diagonal kernel detection and strict path-law comparison analytic')


def main():
    print(json.dumps(dict(differential_geometry=differential_geometry(), finite_density=finite_density(),
        physical_shear=physical_shear(), whole_space_seed=whole_space_seed(), entropy_and_current=entropy_and_current(),
        original_reference=original_reference(),
        status='OPEN: arbitrary-data unforced R3/T3 regularity and intrinsic fine-history price; actual bridge competitors analytic, not new Lean'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
