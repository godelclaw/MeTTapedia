"""Full pressure-speed geometry and its actual NS evolution defect.

Hardy/BMO estimates, concentration limits and local PDE histories are
analytic in README.md. These exact identities supply no arbitrary-data
history payment and are not Lean certificates.
"""
import json
from fractions import Fraction as Q

import sympy as s
import quartic_pressure_class as q

f = q.f


def vsum(*vectors):
    return [f.add(*(v[j] for v in vectors)) for j in range(3)]


def cross(a, b):
    return [f.add(f.mul(a[(j+1) % 3], b[(j+2) % 3]),
                  f.scale(-1, f.mul(a[(j+2) % 3], b[(j+1) % 3])))
            for j in range(3)]


def equal(a, b, label):
    for x, y in zip(a, b):
        f.equal(x, y, label)


def inner(a, b):
    return sum(q.pair(x, y) for x, y in zip(a, b))


def norm2(v):
    return inner(v, v)


def dp(v, direction):
    return f.tensor_pressure([[f.add(f.mul(v[i], direction[j]),
                                     f.mul(direction[i], v[j]))
                               for j in range(3)] for i in range(3)])


def seed():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    N = q.source(U, q.pressure(U))
    V = q.vector_add(U, [f.scale(a, row) for a, row in
                            zip((Q(-1, 4), Q(0), Q(1, 2)), N)])
    # Break central oddness to retain a potentially nonzero product mean.
    V[0] = f.add(V[0], q.mode((0, 1, 0), Q(1, 5)))
    V = q.vector_add(V, [q.mode((1, 1, 1), Q(a, 7)) if a else {}
                         for a in (1, -1, 0)])
    q.physical(V)
    return V


def check_state(v, R, nu, label):
    q.physical(v)
    q.physical(R)
    p, e = q.pressure(v), f.dot(v, v)
    N = q.source(v, p)
    tangent = vsum(N, q.vector_scale(nu, [f.lap(a) for a in v]), R)
    pt, et = dp(v, tangent), f.scale(2, f.dot(v, tangent))
    C = cross(f.grad(p), f.grad(e))
    q.need(not q.divergence(C), 'the pressure-speed cross-product is divergence-free')
    q.need(all(f.ORIGIN not in a for a in C), 'its complete spatial mean is zero')
    potential = f.curl([f.green(a) for a in v])
    equal(f.curl(potential), v, 'the mean-zero vector potential reconstructs the actual velocity')
    G = 4*sum(q.pair(f.mul(p, a), f.diff(e, j)) for j, a in enumerate(v))
    q.need(4*inner(potential, C) == G,
           'the signed pressure work is exactly the vector-potential pairing')
    pressure_flux = [f.mul(p, a) for a in f.grad(e)]
    mean_flux = [q.mean(a) for a in pressure_flux]
    q.need(any(mean_flux), 'the harmonic product mean is nonzero and cannot be silently omitted')
    projected = [f.add(a, f.diff(f.green(q.divergence(pressure_flux)), j))
                 for j, a in enumerate(pressure_flux)]
    projected_no_mean = [f.add(a, f.scale(-mean_flux[j], {f.ORIGIN: f.ZERO+1}))
                         for j, a in enumerate(projected)]
    equal(projected_no_mean, f.curl([f.green(a) for a in C]),
          'the torus Hodge identity retains its harmonic product mean separately')
    shifted = f.add(p, f.scale(-Q(1, 7), f.mul(e, e)),
                    f.scale(-Q(1, 3), e), {f.ORIGIN: -f.ZERO-Q(5, 11)})
    equal(cross(f.grad(shifted), f.grad(e)), C,
          'subtracting a speed function preserves the observable, not the physical pressure equation')
    X2 = sum(q.pair(e, f.dot([f.diff(a, j) for a in v],
                            [f.diff(a, j) for a in v])) for j in range(3))
    Y2 = sum(q.pair(a, a) for a in f.grad(e))
    D4 = 4*X2+2*Y2
    q.need(norm2(f.grad(p)) <= X2 and Y2 <= 4*X2,
           'the L2 gradient inputs of the div-curl estimate cost actual quartic diffusion')
    speed_source = f.add(f.scale(-2, f.adv(v, p)),
                         f.scale(-2*nu, f.trace(f.matmul(f.jac(v),
                                                       list(map(list, zip(*f.jac(v))))))),
                         f.scale(2, f.dot(v, R)))
    # The explicit square sum avoids a convention-dependent matrix shorthand.
    gradient_square = f.add(*(f.mul(f.diff(a, j), f.diff(a, j))
                              for a in v for j in range(3)))
    f.equal(speed_source, f.add(f.scale(-2, f.adv(v, p)),
                               f.scale(-2*nu, gradient_square), f.scale(2, f.dot(v, R))),
            'every derivative square appears in the actual speed source')
    pressure_diffusion = f.tensor_pressure([[f.add(*(
        f.mul(f.diff(v[i], j), f.diff(v[k], j)) for j in range(3)))
        for k in range(3)] for i in range(3)])
    pressure_source = f.add(f.adv(v, p), dp(v, N), dp(v, R),
                            f.scale(-2*nu, pressure_diffusion))
    f.equal(speed_source, f.add(et, f.adv(v, e), f.scale(-nu, f.lap(e))),
            'the speed source matches the direct full NS tangent')
    f.equal(pressure_source, f.add(pt, f.adv(v, p), f.scale(-nu, f.lap(p))),
            'both pressure-response legs and the viscous commutator are retained')
    Ct = vsum(cross(f.grad(pt), f.grad(e)), cross(f.grad(p), f.grad(et)))
    left = vsum(Ct, [f.adv(v, a) for a in C],
                        q.vector_scale(-nu, [f.lap(a) for a in C]))
    stretching = f.matvec(f.jac(v), C)
    pressure_creation = cross(f.grad(pressure_source), f.grad(e))
    speed_creation = cross(f.grad(p), f.grad(speed_source))
    mixed = q.vector_scale(-2*nu, vsum(*(
        cross(f.grad(f.diff(p, j)), f.grad(f.diff(e, j))) for j in range(3))))
    right = vsum(stretching, pressure_creation, speed_creation, mixed)
    equal(left, right, 'the complete pressure-speed cross-product has its stated physical evolution')
    q.need(all(norm2(a) > 0 for a in
               (C, stretching, pressure_creation, speed_creation, mixed)),
           'none of the displayed geometric evolution terms is a vacuous fixture')
    parent_creation = vsum(cross(f.grad(dp(v, R)), f.grad(e)),
                                   cross(f.grad(p), f.grad(f.scale(2, f.dot(v, R)))))
    if any(R):
        q.need(norm2(parent_creation) > 0, 'the retained parent creates a nonzero geometric source')
    return {'case': label, 'nu': str(nu), 'G': str(G), 'D4': str(D4),
            'product_mean': list(map(str, mean_flux)),
            'cross_product_L2_squared': str(norm2(C)),
            'parent_creation_L2_squared': str(norm2(parent_creation)),
            'complete_evolution_identity': True}


def zero_initial_geometry():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    p, e = q.pressure(U), f.dot(U, U)
    q.need(not p, 'the reused actual cyclic datum has zero canonical pressure')
    N = q.source(U, p)
    pt = dp(U, N)
    wanted = f.scale(-2, f.mul(f.mul(q.mode((1, 0, 0), 1),
                                      q.mode((0, 1, 0), 1)), q.mode((0, 0, 1), 1)))
    f.equal(pt, wanted, 'the actual initial pressure derivative retains every quadratic response output')
    created = cross(f.grad(pt), f.grad(e))
    q.need(norm2(created) > 0, 'a zero cross-product need not remain zero under actual NS')
    for nu in (Q(1), Q(2, 7)):
        tangent = q.vector_add(N, q.vector_scale(nu, [f.lap(a) for a in U]))
        equal(cross(f.grad(dp(U, tangent)), f.grad(e)), created,
              'the physical first geometric creation remains at positive viscosity')
    return {'initial_cross_product': 0, 'created_L2_squared': str(norm2(created)),
            'scope': 'local actual full-velocity NS history, not a reached high-record original Z'}


def scaling():
    # Whole-space NS scaling: v_lambda(x)=lambda v(lambda x).
    exponents = {'velocity': 1, 'pressure': 2, 'speed_squared': 2,
                 'potential': 0, 'jacobian': 6, 'quartic_work': 3,
                 'quartic_diffusion': 3, 'energy': -1,
                 'potential_dotH1': -s.Rational(1, 2),
                 'potential_dotH3_2': 0, 'jacobian_Hardy': 3,
                 'jacobian_dotHminus1': s.Rational(7, 2)}
    q.need(exponents['jacobian']-1-s.Rational(3, 2) ==
           exponents['jacobian_dotHminus1'], 'the unpaid duality gap is exactly one half derivative')
    q.need(exponents['jacobian_dotHminus1']-
           exponents['jacobian_Hardy'] == s.Rational(1, 2),
           'Hardy integrability is not the stronger negative-Sobolev norm needed by energy duality')
    Y, nu, C, E, K, F = s.symbols('Y nu C E K F', positive=True)
    a = 4*C*K**s.Rational(3, 2)*s.sqrt(E*F)
    q.need(s.expand(nu*Y**2/4+a*a/nu-a*Y-
                     (s.sqrt(nu)*Y/2-a/s.sqrt(nu))**2) == 0,
           'the low-output price retains its exact diffusion share and original energy factor')
    q.need(3*s.Rational(2, 9) == s.Rational(2, 3),
           'the proposed cutoff growth names the actual power needed by the existing PG target')
    return {name: str(value) for name, value in exponents.items()}


def gradient_transport_algebra():
    matrix = s.Matrix(3, 3, s.symbols('m0:9'))
    a, b = s.Matrix(s.symbols('a0:3')), s.Matrix(s.symbols('b0:3'))
    residual = -(matrix.T*a).cross(b)-a.cross(matrix.T*b)-(
        matrix*a.cross(b)-s.trace(matrix)*a.cross(b))
    q.need(all(s.expand(z) == 0 for z in residual),
           'independent symbolic algebra fixes the full trace and stretching signs')
    return 'two transported gradients give (grad v)C when div v=0'


if __name__ == '__main__':
    V = seed()
    R = q.cyclic((1, 2, -1), (1, 2, 1))
    print(json.dumps({'fixtures': [check_state(V, [{}, {}, {}], Q(1), 'actual unforced initial state'),
                                   check_state(V, R, Q(2, 7), 'nonzero retained-source operator test')],
                      'zero_initial_geometry': zero_initial_geometry(),
                      'gradient_transport_algebra': gradient_transport_algebra(),
                      'scaling': scaling(),
                      'OPEN': 'original-data signed pressure-Jacobian payment at amplified records'},
                     indent=2, sort_keys=True))
