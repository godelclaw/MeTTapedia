"""Actual record peaks can stretch with zero local direction loss.

The full periodic NS symmetry and common-interval arguments are analytic
in README.md. Exact checks include a global maximum certificate, complete
initial pressure/RHS, parameter identities and the retained original credit.
This is one finite prepared burst, not an infinite-renewal construction.
"""

import itertools
import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, grad_square, mean, scaled
from current_spectrum_renewal import nonlinear, require
from cyclic_pressure_history import seed
from pressure_forecast_payment import zero


def trigonometric(poly, xyz):
    return s.expand_trig(sum(s.Rational(a.x)*s.cos(sum(kj*x for kj, x in zip(k, xyz)))
                            - s.Rational(a.y)*s.sin(sum(kj*x for kj, x in zip(k, xyz)))
                            for k, a in poly.items()))


def maximum_certificate(U, N):
    xyz = s.symbols('x y z', real=True)
    ep = s.symbols('epsilon', positive=True)
    c = s.Matrix([s.cos(t) for t in xyz])
    sn = s.Matrix([s.sin(t) for t in xyz])
    base = s.Matrix([c[2], c[0], c[1]])
    q = s.Matrix([c[0]*c[1]+sn[0]*sn[2],
                  c[1]*c[2]+sn[1]*sn[0],
                  c[2]*c[0]+sn[2]*sn[1]])
    d = s.Matrix([c[0]*sn[2]-sn[0]*c[1],
                  c[1]*sn[0]-sn[1]*c[2],
                  c[2]*sn[1]-sn[2]*c[0]])
    for actual, target in zip(f.curl(U), -base):
        zero(s.trigsimp(trigonometric(actual, xyz)-target), 'the base curl is literal')
    for actual, target in zip(f.curl(N), -q):
        zero(s.trigsimp(trigonometric(actual, xyz)-target), 'the prepared parent curl is literal')
    w = -base-ep*q
    gap = 3*(1+ep)**2-w.dot(w)
    certificate = (1+ep)*sn.dot(sn)+ep*(1+ep)*d.dot(d)+ep*(base-q).dot(base-q)
    zero(s.trigsimp(s.expand(gap-certificate)), 'one nonnegative sum certifies the GLOBAL maximum')
    values = []
    for signs in itertools.product((-1, 1), repeat=3):
        sigma = signs[0]*signs[1]*signs[2]
        p = dict(zip(xyz, [0 if a == 1 else s.pi for a in signs]))
        zero(s.simplify(w.dot(w).subs(p)-3*(1+ep*sigma)**2), 'all candidate peaks are classified')
        values.append({'cosines': signs, 'maximizer_for_0_lt_epsilon_lt_1': sigma == 1})
    H = s.hessian(w.dot(w), xyz).subs(dict.fromkeys(xyz, 0))
    expected = -2*(1+ep)*((1+3*ep)*s.eye(3)-ep*s.ones(3))
    zero(H-expected, 'the four maxima are nondegenerate')
    return {'global_maximum_squared_over_A2': '3(1+epsilon)^2',
            'gap_certificate': '(1+epsilon) sum sin^2 + epsilon(1+epsilon)|d|^2 + epsilon|c_permuted-q|^2',
            'maximizers': values,
            'Hessian_eigenvalues_over_A2': ['-2(1+epsilon)', '-2(1+epsilon)(1+3epsilon), multiplicity2']}


def field_symmetries(v):
    for row in v:
        for k, a in row.items():
            require(row.get(tuple(-j for j in k), f.ZERO) == -a, 'the complete vector field is odd')
    for k in set().union(*v):
        rotated = (k[1], k[2], k[0])
        for i in range(3):
            require(v[i].get(rotated, f.ZERO) == v[(i+1) % 3].get(k, f.ZERO),
                    'the full field has the proper cyclic rotation')
    for signs in itertools.product((-1, 1), repeat=3):
        if signs[0]*signs[1]*signs[2] != 1:
            continue
        D = (signs[2], signs[0], signs[1])
        for i, row in enumerate(v):
            transformed = {}
            for k, a in row.items():
                phase = 1
                for sign, kj in zip(signs, k):
                    if kj % 2:
                        phase *= sign
                transformed[tuple(d*kj for d, kj in zip(D, k))] = phase*a
            f.equal(transformed, f.scale(D[i], row), 'the four global peaks remain symmetry-related')


def central_matrix_geometry():
    C = s.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    variables = s.symbols('b0:9')
    B = s.Matrix(3, 3, variables)
    solution = next(iter(s.linsolve(list(C*B-B*C)+[s.trace(B)], variables)))
    B = s.Matrix(3, 3, solution)
    S = (B+B.T)/2
    axis = s.ones(3, 1)/s.sqrt(3)
    alpha = axis.dot(S*axis)
    zero(S*axis-alpha*axis, 'every compatible central strain keeps the physical direction aligned')
    require((C-s.eye(3)).rank() == 2, 'the axial fixed subspace is exactly one-dimensional')
    zero(C.det()-1, 'the cyclic symmetry preserves the curl orientation')
    return {'central_strain': 'alpha on the axis, -alpha/2 on the transverse plane',
            'odd_velocity': 'even physical curl, hence grad omega(0)=0',
            'unit_direction_Laplacian': 'cyclic invariance makes it axial; xi.Dot Delta xi=-|grad xi|^2 makes it zero',
            'pressure_torque': 'canonical Hessian commutes with the same rotation'}


def full_physical_data(U, N):
    ep = s.symbols('epsilon', real=True)
    rows = []
    for e in (Q(-1), Q(0), Q(1, 4), Q(1), Q(2)):
        v = add(U, scaled(e, N))
        field_symmetries(v)
        w, B = f.curl(v), f.jac(v)
        rows.append((s.Rational(e), mean(f.dot(w, w)), grad_square(w), mean(f.dot(w, f.matvec(B, w)))))
    # Z/Pal have degree at most2 and g at most3 in epsilon.
    Z = s.interpolate([(e, z) for e, z, p, g in rows[:3]], ep)
    Pal = s.interpolate([(e, p) for e, z, p, g in rows[:3]], ep)
    g = s.interpolate([(e, g) for e, z, p, g in rows[:4]], ep)
    zero(Z-s.Rational(3, 2)*(1+ep**2), 'the entire initial enstrophy is retained')
    zero(Pal-s.Rational(3, 2)-3*ep**2, 'the entire initial dissipation is retained')
    zero(g-3*ep/4, 'the whole spatial stretching is positive for every positive epsilon')
    A, nu, excess = s.symbols('A nu excess', positive=True)
    rate = (2*A**3*g-2*nu*A**2*Pal).subs(ep, s.Rational(1, 4))
    zero(rate-3*A**2*(A-9*nu)/8, 'the common growth condition holds for an unbounded amplitude family')
    require(s.factor(rate.subs(A, nu*(9+excess))).is_positive,
            'every A>9nu gives strictly positive full enstrophy production')
    require((3*A/4-6*nu/5).subs(A, 9*nu).is_positive,
            'the same amplitude threshold also makes the global peak grow')
    e, z, p, gg = rows[-1]
    zero(Z.subs(ep, e)-z, 'extra parameter check')
    zero(Pal.subs(ep, e)-p, 'extra dissipation check')
    zero(g.subs(ep, e)-gg, 'extra cubic check')
    v = scaled(Q(16), add(U, scaled(Q(1, 4), N)))
    B, w = f.jac(v), f.curl(v)
    pressure = f.green(f.trace(f.matmul(B, B)))
    f.equal(pressure, f.tensor_pressure(f.tensor(v, v)), 'canonical pressure is not prescribed freely')
    rhs = [f.add(f.lap(v[i]), f.scale(-1, f.adv(v, v[i])),
                 f.scale(-1, f.diff(pressure, i))) for i in range(3)]
    field_symmetries(rhs)
    f.equal(f.trace(f.jac(rhs)), {}, 'the complete actual NS RHS is solenoidal')
    Z16, P16, g16 = mean(f.dot(w, w)), grad_square(w), mean(f.dot(w, f.matvec(B, w)))
    zero(Z16-408, 'explicit total enstrophy')
    zero(P16-432, 'explicit full diffusion')
    zero(g16-768, 'explicit full stretching')
    zp = 2*mean(f.dot(w, f.curl(rhs)))
    zero(zp-672, 'the total enstrophy actually increases, including viscosity')
    axis = s.ones(3, 1)/s.sqrt(3)
    B0 = s.Matrix([[s.Rational(f.evaluate(a)) for a in row] for row in B])
    S0 = (B0+B0.T)/2
    H0 = s.Matrix([[s.Rational(f.evaluate(a)) for a in row] for row in f.hess(pressure)])
    w0 = s.Matrix([s.Rational(f.evaluate(a)) for a in w])
    wt0 = s.Matrix([s.Rational(f.evaluate(a)) for a in f.curl(rhs)])
    zero(w0+20*s.sqrt(3)*axis, 'the initial global maximum has the stated physical direction')
    zero(wt0-s.Rational(54, 5)*w0, 'the global peak increases at the full viscous rate')
    zero(S0*axis-12*axis, 'stretching need not turn the direction')
    zero((s.eye(3)-axis*axis.T)*H0*axis, 'even the complete pressure turning is zero at the peak')
    zero(axis.dot(H0*axis)-s.Rational(352, 3), 'the scalar pressure is nonzero and initially depleting')
    Bt0 = s.Matrix([[s.Rational(f.evaluate(a)) for a in row] for row in f.jac(rhs)])
    alpha_prime = axis.dot((Bt0+Bt0.T)*axis/2)
    lapB0 = s.Matrix([[s.Rational(f.evaluate(f.lap(a))) for a in row] for row in B])
    lap_alpha = axis.dot((lapB0+lapB0.T)*axis/2)
    zero(lap_alpha+8, 'the full strain diffusion is retained')
    zero(alpha_prime+s.Rational(808, 3), 'vorticity grows while its actual stretching rate falls')
    zero(alpha_prime+12**2+axis.dot(H0*axis)-lap_alpha, 'the exact scalar Riccati law uses full pressure and viscosity')
    for row in w:
        for j in range(3):
            zero(s.Rational(f.evaluate(f.diff(row, j))), 'the physical curl gradient vanishes at each parity center')
    original_credit = s.Integer(1104)-2**36*s.Integer(408)**3
    require(original_credit < 0, 'the retained original kappa credit pays this prepared burst')
    return {'initial_Z_over_nu2': str(Z16), 'initial_Pal_over_nu2': str(P16),
            'complete_amplitude_family': 'epsilon=1/4, every A>9nu; the positive interval depends on the datum',
            'initial_g_over_nu3': str(g16), 'initial_Zprime_over_nu3': str(zp),
            'initial_peak': '20sqrt(3) nu', 'initial_log_peak_rate': '54nu/5',
            'canonical_pressure_modes': len(pressure),
            'initial_axial_pressure_over_nu2': '352/3',
            'initial_strain_rate_over_nu2': str(alpha_prime),
            'all_A_at_epsilon_quarter': 'alpha_prime(0)=-49A^2/48-nu A/2<0',
            'complete_NS_RHS_modes': len(set().union(*rhs)),
            'initial_Sphys_rate_over_weight_nu3': str(original_credit)}


def main():
    U = normalize(seed(Q(1)))
    N = normalize(nonlinear(U))
    for i in range(3):
        f.equal(N[i], f.scale(-1, f.adv(U, U[i])), 'the initial cyclic pressure is zero exactly')
    print(json.dumps({'global_maximum_certificate': maximum_certificate(U, N),
                      'central_matrix_geometry': central_matrix_geometry(),
                      'full_physical_fixture': full_physical_data(U, N),
                      'all_prefix_symmetry_consequence': 'at the origin q=0, grad xi=0, Delta xi=0 and tangential pressure=0 while omega is nonzero',
                      'common_short_interval': 'growing global running maximum AND growing total enstrophy; analytic local NS and uniqueness',
                      'initial_data': 'A[U+epsilon N(U)], not a reached state from U',
                      'scope': 'one prepared actual periodic burst; full pressure and all later modes retained',
                      'larger_full_datum_threshold_refuted': False,
                      'finite_original_Bphys_refuted': False,
                      'new_Lean_certification': False,
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
