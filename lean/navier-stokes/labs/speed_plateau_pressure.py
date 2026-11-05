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


def shape_rates(v, R, nu):
    """Full moment and log-shape rates; R is retained, never silently paid."""
    q.physical(v)
    q.physical(R)
    e = f.dot(v, v)
    e2, p = f.mul(e, e), q.pressure(v)
    N, H = q.source(v, p), [f.lap(a) for a in v]
    E, F, M6 = q.mean(e), q.pair(e, e), q.pair(e, e2)
    D2 = -sum(q.pair(a, b) for a, b in zip(v, H))
    derivatives = [[f.diff(a, j) for a in v] for j in range(3)]
    D4 = 4*sum(q.pair(e, f.dot(d, d)) for d in derivatives)
    D4 += 2*sum(q.pair(f.diff(e, j), f.diff(e, j)) for j in range(3))
    D6 = 6*sum(q.pair(e2, f.dot(d, d)) for d in derivatives)
    D6 += 6*sum(q.pair(e, f.mul(f.diff(e, j), f.diff(e, j))) for j in range(3))
    G4 = 4*sum(q.pair(f.mul(p, a), f.diff(e, j)) for j, a in enumerate(v))
    G6 = 12*sum(q.pair(f.mul(p, e), f.mul(a, f.diff(e, j)))
                 for j, a in enumerate(v))
    need(G4 == 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, N)),
         'the complete fourth-moment pressure source agrees with Euler production')
    need(G6 == 6*sum(q.pair(f.mul(e2, a), b) for a, b in zip(v, N)),
         'the complete sixth-moment pressure source agrees with Euler production')
    need(D6 == -6*sum(q.pair(f.mul(e2, a), b) for a, b in zip(v, H)),
         'the full sixth-moment diffusion includes its radial cross term')
    W2 = 2*sum(q.pair(a, b) for a, b in zip(v, R))
    W4 = 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, R))
    W6 = 6*sum(q.pair(f.mul(e2, a), b) for a, b in zip(v, R))
    dt = q.vector_add(q.vector_add(N, q.vector_scale(nu, H)), R)
    dE = 2*sum(q.pair(a, b) for a, b in zip(v, dt))
    dF = 4*sum(q.pair(f.mul(e, a), b) for a, b in zip(v, dt))
    dM6 = 6*sum(q.pair(f.mul(e2, a), b) for a, b in zip(v, dt))
    need((dE, dF, dM6) == (-2*nu*D2+W2, G4-nu*D4+W4, G6-nu*D6+W6),
         'every pressure, parent and viscous term survives the actual moment laws')
    alpha = G6/M6-2*G4/F
    beta = -2*D2/E-D6/M6+2*D4/F
    parent = W2/E+W6/M6-2*W4/F
    shape = dE/E+dM6/M6-2*dF/F
    need(shape == alpha+nu*beta+parent,
         'the logarithmic shape law retains the entire coupled parent source')
    return dict(E=E, F=F, M6=M6, delta=E*M6/F**2-1, G4=G4, G6=G6,
                D2=D2, D4=D4, D6=D6, alpha=alpha, beta=beta,
                W2=W2, W4=W4, W6=W6,
                parent=parent, Eprime=dE, Fprime=dF, shape_prime=shape,
                positive_excess=G4-nu*D4/4)


def shape_bank_test():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    N0 = q.source(U, q.pressure(U))
    V = q.vector_add(U, q.vector_scale(Q(1, 4), N0))
    nu = Q(1, 10_000_000)
    records, common = [], None
    for frequency, sign in [(24, -1), (64, 1)]:
        fast = [{tuple(frequency*j for j in k): a for k, a in row.items()}
                for row in V]
        v = q.vector_scale(sign, q.vector_add(q.vector_scale(2, V),
                                             q.vector_scale(-1, fast)))
        row = shape_rates(v, [{}, {}, {}], nu)
        moments = (row['E'], row['F'], row['M6'], row['delta'])
        if common is None:
            common = moments
        need(moments == common, 'both actual data have exactly the same three speed moments')
        need(row['Fprime'] > Q(1, 10) and row['positive_excess'] > Q(1, 10),
             'both full unforced histories initially amplify despite complete positive viscosity')
        need(row['Eprime'] < 0, 'kinetic energy still strictly decreases')
        need(row['beta'] < 0, 'these actual data have a negative viscous log-shape rate')
        if frequency == 24:
            need(row['shape_prime'] < -Q(1, 1000), 'the first actual shape rate is negative')
        else:
            need(row['shape_prime'] > Q(1, 64), 'the second actual shape rate is positive')
        # This additional source is an operator fixture, not a reached passive history.
        coupled = shape_rates(v, q.vector_scale(Q(1, 7), N0), Q(2, 7))
        need(coupled['parent'] != 0 and all(coupled[key] != 0 for key in ['W2', 'W4', 'W6']),
             'all three new parent-moment terms are nonvacuous')
        if frequency == 24:
            scaled = shape_rates(q.vector_scale(3, v), [{}, {}, {}], 3*nu)
            need(scaled['shape_prime'] == 3*row['shape_prime']
                 and scaled['Fprime'] == 3**5*row['Fprime'],
                 'amplitude-time-viscosity scaling preserves the actual strict signs')
        records.append(dict(frequency=frequency, sign=sign,
                            rates={key: str(value) for key, value in row.items()},
                            operator_parent_rate=str(coupled['parent'])))
    need(common[:3] == (Q(495, 64), Q(1306743, 16384), Q(32068095, 32768)),
         'the shared moment values include all cross-parent terms')
    need(common[3] == Q(36028581239, 189730807561) and common[3] > Q(1, 8),
         'these prepared histories test the complement of the small-delta price')
    other = shape_rates(q.vector_add(U, q.vector_scale(-2, N0)), [{}, {}, {}], nu)
    need(other['beta'] == Q(1372, 30615),
         'the viscous log-shape contribution can also have the opposite sign')
    return dict(nu=str(nu), histories=records, opposite_viscous_shape_rate=str(other['beta']),
                rejected='universal local payment by a fixed C1 function of log(1+delta), even with a positive original-data prefactor',
                not_rejected='full-data or phase/scale/history-dependent reserves; the original generated-remainder history estimate',
                scope='actual local full-velocity histories, not reached high-r generated-remainder histories')


if __name__ == '__main__':
    print(json.dumps(dict(constants=scalar_identities(), scalar_profile=sharp_scalar_profile(),
                          full_NS=complete_NS_checks(), shape_bank=shape_bank_test(),
                          result='analytic pointwise pressure price and obstruction to a scalar shape reserve',
                          new_Lean_certificate=False,
                          arbitrary_data_history_payment=False), indent=2, sort_keys=True))
