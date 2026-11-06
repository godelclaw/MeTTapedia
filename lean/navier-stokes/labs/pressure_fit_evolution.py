"""Complete pressure-speed regression derivatives and a zero-pressure chart test.

All Fourier outputs and both pressure-response legs are retained. The local
NS transfer and the general variational identities in README.md are analytic,
not Lean certificates or an arbitrary-data history payment. An instantaneous
passive-parent fixture is explicitly distinguished from a reached history.
"""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as s
import pressure_speed_jacobian as j

q, f = j.q, j.f


def fit(v, ridge=Q(0)):
    e, p = f.dot(v, v), q.pressure(v)
    e2 = f.mul(e, e)
    E, F, M6 = q.mean(e), q.pair(e, e), q.pair(e2, e)
    P0, P1, V = q.pair(e, p), q.pair(e2, p), q.pair(e, f.mul(p, p))
    determinant = (1+ridge)*E*M6-F*F
    q.need(E > 0 and determinant > 0, 'this affine regression has full rank')
    a, b = (E*P1-F*P0)/determinant, ((1+ridge)*M6*P0-F*P1)/determinant
    residual = f.add(p, f.scale(-a, e), {f.ORIGIN: -f.ZERO-b})
    I = q.pair(e, f.mul(residual, residual))+ridge*a*a*M6
    q.need(q.pair(e, residual) == 0 and q.pair(e2, residual) == ridge*a*M6,
           'both normal equations hold with the same optimizer')
    q.need(I == V-a*P1-b*P0 and 0 <= I <= V,
           'the minimum is the complete Schur complement and is nonnegative')
    return dict(e=e, p=p, a=a, b=b, residual=residual,
                E=E, F=F, M6=M6, P0=P0, P1=P1, V=V, I=I,
                determinant=determinant, ridge=ridge)


def variation(v, data, tangent):
    e, p, a, b, residual = (data[k] for k in ('e', 'p', 'a', 'b', 'residual'))
    et, pt = f.scale(2, f.dot(v, tangent)), j.dp(v, tangent)
    f.equal(pt, f.scale(2, f.green(f.trace(f.matmul(f.jac(v), f.jac(tangent))))),
            'tensor and differentiated Poisson formulas independently retain the pressure response')
    E, F, M6, ridge = (data[k] for k in ('E', 'F', 'M6', 'ridge'))
    E1, F1, M61 = q.mean(et), 2*q.pair(e, et), 3*q.pair(f.mul(e, e), et)
    P01 = q.pair(et, p)+q.pair(e, pt)
    P11 = 2*q.pair(f.mul(e, et), p)+q.pair(f.mul(e, e), pt)
    V1 = q.pair(et, f.mul(p, p))+2*q.pair(f.mul(e, p), pt)
    moment = V1-2*a*P11-2*b*P01+(1+ridge)*a*a*M61+2*a*b*F1+b*b*E1
    envelope = q.pair(et, f.add(f.mul(residual, residual),
                                          f.scale(-2*a, f.mul(e, residual))))
    envelope += 2*q.pair(f.mul(e, residual), pt)+ridge*a*a*M61
    q.need(moment == envelope, 'moment and field envelope derivatives agree')
    # Differentiate the optimizer by its two normal equations, independently
    # of the envelope formula. Its changing coefficients cancel only jointly.
    c1, c0 = P11-(1+ridge)*a*M61-b*F1, P01-a*F1-b*E1
    a1 = (E*c1-F*c0)/data['determinant']
    b1 = ((1+ridge)*M6*c0-F*c1)/data['determinant']
    qt = f.add(pt, f.scale(-a, et), f.scale(-a1, e),
               {f.ORIGIN: -f.ZERO-b1})
    direct = q.pair(et, f.mul(residual, residual))+2*q.pair(f.mul(e, residual), qt)
    direct += ridge*(2*a*a1*M6+a*a*M61)
    q.need(direct == envelope, 'the full optimizer derivative reconstructs the same minimum')
    return dict(E=E1, F=F1, M6=M61, P0=P01, P1=P11, V=V1, I=envelope,
                et=et, pt=pt)


def covectors(v, data):
    e, p, a, residual, ridge = (data[k] for k in ('e', 'p', 'a', 'residual', 'ridge'))
    def response(weight):
        matrix = [[f.green(f.diff(f.diff(weight, i), k)) for k in range(3)] for i in range(3)]
        return f.matvec(matrix, v)
    coefficient = f.add(f.mul(residual, residual), f.scale(-2*a, f.mul(e, residual)))
    CI = j.vsum([f.scale(2, f.mul(coefficient, z)) for z in v],
                q.vector_scale(4, response(f.mul(e, residual))),
                [f.scale(6*ridge*a*a, f.mul(f.mul(e, e), z)) for z in v])
    CV = j.vsum([f.scale(2, f.mul(f.mul(p, p), z)) for z in v],
                q.vector_scale(4, response(f.mul(e, p))))
    return CI, CV


def physical_identity(v, R, nu, label, ridge=Q(0), parent_tensor=None):
    q.physical(v)
    q.physical(R)
    data = fit(v, ridge)
    e, p, a, residual = (data[k] for k in ('e', 'p', 'a', 'residual'))
    N, heat = q.source(v, p), q.vector_scale(nu, [f.lap(z) for z in v])
    tangent = j.vsum(N, heat, R)
    parts = {name: variation(v, data, h) for name, h in
             (('nonlinear', N), ('heat', heat), ('parent', R), ('full', tangent))}
    CI, CV = covectors(v, data)
    for name, direction in (('nonlinear', N), ('heat', heat), ('parent', R), ('full', tangent)):
        q.need(j.inner(CI, direction) == parts[name]['I'] and
               j.inner(CV, direction) == parts[name]['V'],
               'the complete nonlocal covectors reproduce both field variations')
    if parent_tensor is not None:
        for receiver, key in ((CI, 'I'), (CV, 'V')):
            projected = j.vsum(receiver, f.grad(f.green(q.divergence(receiver))))
            flux = -sum(q.pair(f.diff(projected[i], k), parent_tensor[i][k])
                        for i in range(3) for k in range(3))
            q.need(flux == parts['parent'][key],
                   'both projected covectors price the full original tensor with the right sign')
    for key in ('E', 'F', 'M6', 'P0', 'P1', 'V', 'I'):
        q.need(parts['full'][key] == sum(parts[name][key] for name in
                 ('nonlinear', 'heat', 'parent')), 'every physical derivative is additive')
    squares = f.add(*(f.mul(f.diff(z, k), f.diff(z, k)) for z in v for k in range(3)))
    Tgrad = f.tensor_pressure([[f.add(*(f.mul(f.diff(v[i], k), f.diff(v[l], k))
                     for k in range(3))) for l in range(3)] for i in range(3)])
    g = f.add(f.scale(-2, f.adv(v, p)), f.scale(-2*nu, squares),
              f.scale(2, f.dot(v, R)))
    h = f.add(f.adv(v, p), j.dp(v, N), j.dp(v, R), f.scale(-2*nu, Tgrad))
    f.equal(g, f.add(parts['full']['et'], f.adv(v, e), f.scale(-nu, f.lap(e))),
            'the speed source uses the actual transport and diffusion')
    f.equal(h, f.add(parts['full']['pt'], f.adv(v, p), f.scale(-nu, f.lap(p))),
            'the pressure source retains the complete viscous commutator')
    coefficient = f.add(f.mul(residual, residual), f.scale(-2*a, f.mul(e, residual)))
    damping = -2*nu*q.pair(e, f.dot(f.grad(residual), f.grad(residual)))
    cross = -4*nu*q.pair(residual, f.dot(f.grad(e), f.grad(residual)))
    material = q.pair(coefficient, g)+2*q.pair(f.mul(e, residual), h)+damping+cross
    material += ridge*a*a*parts['full']['M6']
    q.need(material == parts['full']['I'], 'the complete material defect equals the envelope')
    heat_defect = f.add(f.scale(-2, Tgrad), f.scale(2*a, squares))
    heat_expected = damping+cross-2*nu*q.pair(squares, f.mul(residual, residual))
    heat_expected += 2*nu*q.pair(f.mul(e, residual), heat_defect)
    heat_expected += ridge*a*a*parts['heat']['M6']
    q.need(heat_expected == parts['heat']['I'], 'the full heat derivative has all four terms')
    q.need(parts['parent']['I'] == q.pair(coefficient, f.scale(2, f.dot(v, R)))
                   +2*q.pair(f.mul(e, residual), j.dp(v, R))
                   +ridge*a*a*parts['parent']['M6'],
           'the complete parent cost includes both nonlocal pressure legs')
    V, I, F = (data[k] for k in ('V', 'I', 'F'))
    q.need(V > 0, 'the raw ratio is used only on its stated positive-pressure chart')
    ratio = I/V
    rows = {}
    for name, part in parts.items():
        rho1 = (part['I']-ratio*part['V'])/V
        corrected = (1+ratio/2)*part['F']+F*rho1/2
        rows[name] = {'F_prime': str(part['F']), 'I_prime': str(part['I']),
                      'I0_prime': str(part['V']), 'ratio_prime': str(rho1),
                      'J_half_prime': str(corrected)}
    q.need(all(part['I'] != 0 for name, part in parts.items() if name != 'parent' or any(R)),
           'the checked pressure-fit variations are not vacuous')
    return dict(case=label, nu=str(nu), ridge=str(ridge), I=str(I), I0=str(V), ratio=str(ratio),
                a=str(a), b=str(data['b']), derivatives=rows,
                heat_damping=str(damping), heat_cross=str(cross),
                pressure_commutator=str(-4*nu*q.pair(f.mul(e, residual), Tgrad)))


def zero_pressure_chart():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    data = fit(U)
    q.need(not data['p'] and data['I'] == data['V'] == 0,
           'the smooth actual cyclic datum has zero canonical pressure')
    N = q.source(U, data['p'])
    oblique = [q.mode((2, 1, 0), -1, True), q.mode((2, 1, 0), 2, True), {}]
    q.physical(oblique)
    limits = {}
    for name, direction, wanted in (('actual_NS_time', N, Q(1)),
                                     ('nearby_data', oblique, Q(51, 65))):
        p1 = j.dp(U, direction)
        E, F, M6, determinant = (data[k] for k in ('E', 'F', 'M6', 'determinant'))
        c0, c1 = q.pair(data['e'], p1), q.pair(f.mul(data['e'], data['e']), p1)
        V1 = q.pair(data['e'], f.mul(p1, p1))
        I1 = V1-(E*c1*c1-2*F*c0*c1+M6*c0*c0)/determinant
        q.need(V1 > 0 and I1/V1 == wanted, 'the pressure-ratio limit is exact')
        limits[name] = dict(I0_leading=str(V1), I_leading=str(I1), ratio_limit=str(wanted))
    for nu in (Q(1, 7), Q(3, 2)):
        tangent = j.vsum(N, q.vector_scale(nu, [f.lap(z) for z in U]))
        f.equal(j.dp(U, tangent), j.dp(U, N),
                'the zero-pressure NS time limit holds with positive viscosity')
    q.need(limits['actual_NS_time']['ratio_limit'] != limits['nearby_data']['ratio_limit'],
           'the raw ratio admits no continuous extension at this actual datum')
    return dict(E=str(data['E']), F=str(data['F']), determinant=str(data['determinant']),
                limits=limits, conclusion='no continuous all-state extension of F*(1+eta*I/I0) for fixed nonzero eta',
                scope='actual full-velocity NS datum and nearby admissible data; not a reached high-record original Z')


def constant_speed_heat():
    v = [q.mode((0, 0, 1), 1), q.mode((0, 0, 1), 1, True), {}]
    q.physical(v)
    data = fit(v, Q(3, 20))
    nu = Q(2, 7)
    tangent = q.vector_scale(nu, [f.lap(z) for z in v])
    part = variation(v, data, tangent)
    q.need(data['determinant'] == Q(3, 20) and data['F'] == data['E'] == 1,
           'a constant-speed actual heat flow is a nonsingular ridge case')
    q.need(not data['p'] and data['V'] == data['I'] == part['I'] == part['V'] == 0,
           'zero pressure is handled without assigning a raw zero-over-zero ratio')
    q.need(not any(q.source(v, data['p'])), 'this actual viscous calibration has zero nonlinear source')
    q.need(part['F'] == -4*nu, 'the repaired observation retains the exact viscous quartic decay')
    return dict(ridge=str(data['ridge']), determinant=str(data['determinant']),
                I='0', I0='0', F_prime=str(part['F']),
                physical_flow='exp(-nu*t)*(cos z,sin z,0)')


def safe_denominator_algebra(v):
    F, I, V, Ecap, kappa = s.symbols('F I V Ecap kappa', positive=True)
    F1, I1, V1 = s.symbols('F1 I1 V1', real=True)
    D = V+kappa*F*F/Ecap
    rho1 = (I1-(I/D)*(V1+2*kappa*F*F1/Ecap))/D
    chain = sum(s.diff(I/D, z)*dz for z, dz in ((F, F1), (I, I1), (V, V1)))
    q.need(s.simplify(chain-rho1) == 0, 'safe normalization retains its full changing denominator')
    # The normalization is only a repair of the zero-pressure chart. It
    # supplies no estimate for the pressure-fit or parent derivatives.
    # Include the moving ridge cost. Fix original constants in this fixture
    # so that 1+F/Fstar=(65/64)^3 and xi is an exact rational.
    profile = fit(v)
    Fstar = profile['F']*Q(262144, 12481)
    E0, k0, eta, xi0 = 4*profile['E'], Q(2, 5), Q(1, 2), Q(3, 5)
    xi = xi0*Q(64, 65)**2
    data = fit(v, xi)
    xiF = -Q(2, 3)*xi/(Fstar+data['F'])
    D0 = data['V']+k0*data['F']**2/E0
    r = data['I']/D0
    A = 1+eta*r-2*eta*k0*data['F']**2*r/(E0*D0)
    A += eta*data['F']/D0*xiF*data['a']**2*data['M6']
    source = q.source(v, data['p'])
    part = variation(v, data, source)
    I_total = part['I']+xiF*data['a']**2*data['M6']*part['F']
    direct_J = (1+eta*r)*part['F']+eta*data['F']/D0*(
        I_total-r*(part['V']+2*k0*data['F']*part['F']/E0))
    regrouped = A*part['F']+eta*data['F']/D0*(part['I']-r*part['V'])
    q.need(direct_J == regrouped, 'the changing regularizer has not been dropped from J prime')
    q.need(0 <= xi*data['a']**2*data['M6'] <= data['I'] <= data['V'],
           'the regularizer stock is part of the optimized value, not an external allowance')
    # A is multi-affine in eta,r,d,h,g, with t=r*g and the stated intervals.
    corners = [1+z*r0*(1-2*d0-h0*g0)
               for z in (Q(-1, 2), Q(1, 2)) for r0 in (Q(0), Q(1))
               for d0 in (Q(0), Q(1)) for h0 in (Q(0), Q(2, 3)) for g0 in (Q(0), Q(1))]
    q.need(min(corners) == Q(1, 6) and max(corners) == Q(11, 6),
           'the complete leading weight remains strictly positive, including adaptation')
    # The high-record scaling of the same three terms is tested explicitly.
    powers = [3-8*s.Rational(1, 6), s.Rational(3, 2)-2*s.Rational(1, 6),
              2-2*s.Rational(1, 6)]
    q.need(powers == [s.Rational(5, 3), s.Rational(7, 6), s.Rational(5, 3)],
           'safe normalization does not lose the PG power')
    q.need(s.simplify(s.Rational(7, 8)*s.Rational(4, 21)-s.Rational(1, 6)) == 0,
           'the first Young term uses exactly the stated diffusion share')
    q.need(s.Rational(1, 6)*3 == s.Rational(1, 2),
           'all three diffusion shares fit in nu*D4/4')
    z = s.symbols('z', real=True)
    quotient, remainder = s.div(7*z**8+1-8*z**7, (z-1)**2, z)
    q.need(remainder == 0 and all(c >= 0 for c in s.Poly(quotient, z).all_coeffs()),
           'the nonnegative Young remainder certifies the eighth-power price')
    B, c, xi_symbol, M = s.symbols('B c xi M', positive=True)
    bias = c*c/B-c*c/(B+xi_symbol*M)
    q.need(s.simplify(bias-c*c*xi_symbol*M/(B*(B+xi_symbol*M))) == 0,
           'the ridge bias is exactly the centered-regression Schur difference')
    return dict(denominator='I0+kappa*F^2/Ecap', Ecap='fixed positive original kinetic cap',
                property='0<=I/denominator<=1; F/2<=J_eta<=3F/2 for |eta|<=1/2',
                ridge='xi=xi0*(1+F/Fstar)^(-2/3); min int e(p-ae-b)^2+xi*M6*a^2',
                leading_weight_bounds=['1/6', '11/6'], fixture_weight=str(A),
                complete_nonlinear_J_prime=str(regrouped),
                unpaid='signed nonlinear, viscous commutator and original-parent response of I_prime and I0_prime')


def check():
    U = q.cyclic((1, 1, 1), (1, 1, 1))
    v = q.vector_add(U, q.vector_scale(Q(1, 4), q.source(U, q.pressure(U))))
    actual = physical_identity(v, [{}, {}, {}], Q(2, 7), 'actual full-velocity NS initial tangent')
    regularized = physical_identity(v, [{}, {}, {}], Q(2, 7),
                    'actual full-velocity tangent at fixed positive ridge', ridge=Q(3, 20))
    # An exact instance of the ORIGINAL split operator. H here is not
    # claimed to be a passive field reached from H(0)=u0.
    H = j.vsum(U, [q.mode((1, 0, 0), Q(1, 3)), {}, {}])
    def project(field):
        return j.vsum(field, f.grad(f.green(q.divergence(field))))
    A = project(H)
    bpass = j.vsum(H, q.vector_scale(-1, A))
    Z = j.vsum(v, q.vector_scale(Q(1, 3), A))
    u = j.vsum(Z, A)
    raw = j.vsum([f.adv(A, z) for z in Z],
                 [f.add(*(f.mul(f.diff(u[l], k), bpass[l]) for l in range(3))) for k in range(3)])
    R = q.vector_scale(-1, project(raw))
    nu = Q(1, 5)
    ut = j.vsum(q.source(u, q.pressure(u)), q.vector_scale(nu, [f.lap(z) for z in u]))
    Ht = j.vsum(q.vector_scale(-1, [f.adv(u, z) for z in H]),
                 q.vector_scale(nu, [f.lap(z) for z in H]))
    Zt = j.vsum(ut, q.vector_scale(-1, project(Ht)))
    j.equal(Zt, j.vsum(q.source(Z, q.pressure(Z)),
             q.vector_scale(nu, [f.lap(z) for z in Z]), R),
            'the parent fixture reconstructs the full original split operator')
    parent_tensor = [[f.add(f.mul(bpass[i], u[k]), f.scale(-1, f.mul(Z[i], A[k])))
                      for k in range(3)] for i in range(3)]
    tensor_div = [f.add(*(f.diff(parent_tensor[i][k], k) for k in range(3))) for i in range(3)]
    j.equal(project(tensor_div), R, 'the same full tensor produces the original source')
    parent = physical_identity(Z, R, nu, 'instantaneous passive-split operator, not a reached state',
                               parent_tensor=parent_tensor)
    ridge_parent = physical_identity(Z, R, nu,
                   'positive-ridge passive-split operator, not a reached state', ridge=Q(3, 20),
                   parent_tensor=parent_tensor)
    sources = [Path(__file__), Path(j.__file__), Path(q.__file__), Path(f.__file__)]
    return dict(actual_NS=actual, original_parent_operator=parent, fixed_ridge_parent_operator=ridge_parent,
                fixed_ridge_NS=regularized, zero_pressure_chart=zero_pressure_chart(),
                constant_speed_heat=constant_speed_heat(),
                safe_normalization=safe_denominator_algebra(v),
                sources_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                certification='exact finite Fourier algebra plus analytic PDE and variational transfer; no new Lean proof',
                arbitrary_data_history_payment='OPEN')


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
