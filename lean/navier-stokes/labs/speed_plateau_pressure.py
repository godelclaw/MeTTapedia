"""Exact checks for a geometric diffusion price near speed plateaus.

The BV/coarea inequality and its pressure application are analytic proofs
in README.md. These finite checks retain full NS sources but do not certify
that every history reaches the paid sector or establish a new Lean theorem.
"""
import json
from fractions import Fraction as Q

import sympy as s
import quartic_pressure_class as q

f = q.f


def need(condition, label):
    if not bool(condition):
        raise ArithmeticError(label)


def zero(value, label):
    need(s.simplify(value) == 0, label)


def scalar_identities():
    E, F, M6 = s.symbols('E F M6', positive=True)
    delta = E*M6/F**2-1
    A, m = F/E, E**2/F
    zero(E/A-m, 'normalized first moment')
    zero(F/A**2-m, 'normalized second moment')
    zero(M6/A**3-2*F/A**2+E/A-delta*m,
         'the entire double-well defect is delta times the normalized mass')
    zero(A**2*m**s.Rational(1, 3)-F**s.Rational(5, 3)/E**s.Rational(4, 3),
         'the physical gradient normalization retains both original moments')
    z = s.symbols('z', positive=True)
    transition = s.integrate(s.sqrt(z)*(1-z),
                              (z, s.Rational(1, 4), s.Rational(1, 2)))
    zero(transition-(28*s.sqrt(2)-17)/240, 'the clipped phase transform is exact')
    need(transition > s.Rational(1, 16), 'the uniform transition lower bound is safe')
    need(4**s.Rational(4, 3) < 8, 'the simplified BV constant loses no factor')
    CB, Cp, nu = s.symbols('CB Cp nu', positive=True)
    c = 1/(2048*CB**2)
    zero(4*Cp**2/c-8192*CB**2*Cp**2,
         'pressure over diffusion retains the full factor four')
    threshold = nu**2/(131072*CB**2*Cp**2)
    zero(8192*CB**2*Cp**2*threshold-nu**2/16,
         'the stated criterion pays one quarter of the viscous bill')
    zero(131072*s.Rational(9, 8)-147456,
         'the positive-excess Gram lower bound retains one plus delta')
    lam = s.symbols('lam', positive=True)
    zero((E/lam)*(lam**3*M6)/(lam*F)**2-1-delta,
         'the Gram defect is invariant under whole-space NS spatial scaling')
    zero(((E/lam)*(lam*F))**s.Rational(1, 3)-(E*F)**s.Rational(1, 3),
         'the geometric pressure criterion is invariant under NS spatial scaling')
    zero((lam*F)**s.Rational(5, 3)/(E/lam)**s.Rational(4, 3)
         -lam**3*F**s.Rational(5, 3)/E**s.Rational(4, 3),
         'the refined gradient lower bound has the correct physical dimension')
    return dict(phase_transition=str(transition), gradient_constant='1/(2048 CB^2)',
                paid_condition='delta(1+delta)(EF)^(1/3) <= nu^2/(131072 CB^2 Cp^2)',
                periodic_support_condition='m=E^2/F <= 1/8; automatic at the intended r>64',
                whole_space_support_condition='none', scaling='NS-invariant')


def sharp_scalar_profile():
    h, z = s.symbols('h z', positive=True)

    def moment(j):
        closed = 4*s.pi*(s.Rational(1, 3)+h/(j+1)
                         +2*h**2/((j+1)*(j+2))
                         +2*h**3/((j+1)*(j+2)*(j+3)))
        direct = 4*s.pi*(s.Rational(1, 3)
                        +h*s.integrate((1+h*z)**2*(1-z)**j, (z, 0, 1)))
        zero(closed-direct, 'each radial moment has an independent integral check')
        return closed

    E, F, M6 = [moment(j) for j in (1, 2, 3)]
    delta = s.factor(E*M6/F**2-1)
    grad = 4*s.pi*(1/h+1+h/3)
    zero(grad-4*s.pi*h*s.integrate((1+h*z)**2/h**2, (z, 0, 1)),
         'the entire transition-layer Dirichlet cost is retained')
    zero(s.limit(delta/h, h, 0)-s.Rational(1, 4),
         'the Gram defect is linear in the small transition width')
    zero(s.limit(delta**3*grad**3*E**4/F**5, h, 0)-3*s.pi**2/4,
         'inverse-delta gradient growth has a nonzero finite normalized limit')
    numerator, denominator = s.fraction(delta)
    need(all(c > 0 for c in s.Poly(numerator, h).all_coeffs()[:-1]),
         'the full scalar defect is positive at every positive layer width')
    return dict(delta=str(delta), delta_over_h_limit='1/4',
                normalized_cost_cubed_limit='3*pi^2/4',
                classification='scalar compact H1 profiles; not solenoidal NS velocities')


def complete_NS_checks():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    w = q.vector_scale(-1, q.vector_add(U, q.vector_scale(
        Q(1, 4), q.source(U, q.pressure(U)))))
    base = [q.mode((0, 3, 0), 1, True), {}, {}]
    values = []
    nu = Q(2, 7)
    for eps in [0, 1, -1, 2, -2, 3]:
        v = q.vector_add(base, q.vector_scale(eps, w))
        q.physical(v)
        e, p = f.dot(v, v), q.pressure(v)
        N, H = q.source(v, p), [f.lap(a) for a in v]
        Y2 = sum(q.pair(f.diff(e, j), f.diff(e, j)) for j in range(3))
        X2 = sum(q.pair(e, f.dot([f.diff(a, j) for a in v],
                                [f.diff(a, j) for a in v])) for j in range(3))
        D4 = 4*X2+2*Y2
        G = 4*sum(q.pair(f.mul(p, a), f.diff(e, j)) for j, a in enumerate(v))
        need(G == 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, N)),
             'canonical pressure and full projected Euler source give the same work')
        need(-D4 == 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, H)),
             'both radial and directional physical diffusion are retained')
        dt = q.vector_add(N, q.vector_scale(nu, H))
        need(4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, dt)) == G-nu*D4,
             'the actual unforced initial tangent satisfies the complete quartic law')
        values.append((eps, s.Rational(G)))
    eps = s.symbols('epsilon')
    polynomial = s.factor(s.interpolate(values, eps))
    zero(s.expand(polynomial).coeff(eps, 5)-s.Rational(1, 64),
         'the perturbation has nonzero leading work with full pressure, not a closed triad')
    # A genuine periodic unforced heat flow catches the missing mass restriction.
    helix = [q.mode((0, 0, 1), 1), q.mode((0, 0, 1), 1, True), {}]
    q.physical(helix)
    e = f.dot(helix, helix)
    need(e == {f.ORIGIN: f.QQ_I(1)}, 'the actual helical speed is constant')
    need(not q.pressure(helix) and not any(q.source(helix, {})),
         'the full actual helix has no nonlinear or pressure source')
    for row in helix:
        f.equal(f.lap(row), f.scale(-1, row),
                'the full helical field has exactly the claimed unforced heat evolution')
    E, F, M6 = q.mean(e), q.pair(e, e), q.pair(e, f.mul(e, e))
    need(E == F == M6 == 1 and E*M6/F**2-1 == 0 and E**2/F > Q(1, 8),
         'zero Gram defect on the torus must not bypass the support condition')
    return dict(complete_work_polynomial=str(polynomial), leading_coefficient='1/64',
                constant_speed_torus='delta=0,Y=0,m=1: excluded by the necessary support hypothesis',
                fixture_scope='full initial PDE identities; these finite examples are not asserted to occupy the plateau sector')


if __name__ == '__main__':
    print(json.dumps(dict(constants=scalar_identities(), scalar_profile=sharp_scalar_profile(),
                          full_NS=complete_NS_checks(),
                          result='analytic pointwise pressure payment in the stated geometric sector',
                          new_Lean_certificate=False,
                          arbitrary_data_history_payment=False), indent=2, sort_keys=True))
