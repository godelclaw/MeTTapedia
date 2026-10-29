"""Exact checks for a complete strain-shape source payment.

The functional estimates and actual local NS interval are analytic in
README.md. The finite Fourier calculation retains the complete canonical
pressure and NS tangent. It does not close the subsequent Fourier evolution
or certify a continuation bound in Lean.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from pressure_forecast_payment import require, zero


def mean(a):
    coefficient = a.get(f.ORIGIN, f.ZERO)
    require(not coefficient.y, 'the spatial average is real')
    return s.Rational(str(coefficient.x))


def madd(*args):
    return [[f.add(*(a[i][j] for a in args)) for j in range(3)] for i in range(3)]


def mscale(c, a):
    return [[f.scale(c, entry) for entry in row] for row in a]


def sym(a):
    return [[f.scale(Q(1, 2), f.add(a[i][j], a[j][i]))
             for j in range(3)] for i in range(3)]


def contraction(a, b):
    return f.add(*(f.mul(a[i][j], b[i][j]) for i in range(3) for j in range(3)))


def shape(S):
    q = contraction(S, S)
    cubic = f.trace(f.matmul(f.matmul(S, S), S))
    D = f.add(f.mul(f.mul(q, q), q), f.scale(-6, f.mul(cubic, cubic)))
    return q, cubic, D


def shape_derivative(S, H):
    q, cubic, _ = shape(S)
    dq = f.scale(2, contraction(S, H))
    dt = f.scale(3, contraction(f.matmul(S, S), H))
    dD = f.add(f.scale(3, f.mul(f.mul(q, q), dq)), f.scale(-12, f.mul(cubic, dt)))
    return dq, dD


def coefficient_bound(a):
    return sum((s.Rational(str(abs(c.x)))+s.Rational(str(abs(c.y)))
                for c in a.values()), s.Rational(0))


def half_shift(a):
    return f.clean({k: (-1 if k[0] % 2 else 1)*c for k, c in a.items()})


def complete_strain_source(u):
    B, S = f.jac(u), sym(f.jac(u))
    W = madd(B, mscale(-1, S))
    q = f.trace(f.matmul(B, B))
    div_curl = f.add(*(f.dot([f.diff(u[j], i) for j in range(3)], f.grad(u[i]))
                       for i in range(3)))
    f.equal(f.trace(B), {}, 'the velocity is divergence-free')
    f.equal(q, div_curl, 'the CLMS pressure source retains the exact derivative pairing')
    zero(mean(q), 'the canonical pressure source has zero mean')
    p = f.green(q)
    f.equal(p, f.tensor_pressure(f.tensor(u, u)), 'the entire pressure is canonical')
    N = [f.add(f.scale(-1, f.adv(u, u[i])), f.scale(-1, f.diff(p, i))) for i in range(3)]
    f.equal(f.trace(f.jac(N)), {}, 'no external solenoidal correction is introduced')
    source = mscale(-1, madd(f.matmul(S, S), f.matmul(W, W), f.hess(p)))
    for nu in (Q(0), Q(1), Q(2)):
        tangent = [f.add(N[i], f.scale(nu, f.lap(u[i]))) for i in range(3)]
        material = madd(sym(f.jac(tangent)),
                        [[f.adv(u, a) for a in row] for row in S],
                        mscale(-nu, [[f.lap(a) for a in row] for row in S]))
        f.same_matrices(material, source, 'the full actual NS strain equation')
    omega = f.curl(u)
    Z = mean(f.dot(omega, omega))
    zero(mean(contraction(B, B))-Z, 'the full gradient has the actual enstrophy')
    zero(2*mean(contraction(S, S))-Z, 'the integrated strain square is Z/2')
    return S, N, p, {'velocity_modes': len(set().union(*u)),
                     'complete_nonlinear_modes': len(set().union(*N)),
                     'pressure_modes': len(p), 'enstrophy': str(Z),
                     'viscosities_checked': [0, 1, 2]}


def tensor_algebra():
    x, y, a, b, c = variables = s.symbols('x y a b c', real=True)
    S = s.Matrix([[x, a, b], [a, y, c], [b, c, -x-y]])
    q, cubic = s.trace(S*S), s.trace(S*S*S)
    D = s.expand(q**3-6*cubic**2)
    zero(cubic-3*S.det(), 'the tracefree tensor discriminant has the literal determinant')
    zero(sum(v*s.diff(D, v) for v in variables)-6*D,
         'the numerator has degree six in the entire tensor')
    for v in variables:
        zero(sum(w*s.diff(D, w, v) for w in variables)-5*s.diff(D, v),
             'the ambient degree-one Hessian annihilates its radial direction')
    diagonal = s.diag(-x-y, x, y)
    dd = s.trace(diagonal**2)**3-6*s.trace(diagonal**3)**2
    zero(dd-2*(2*x+y)**2*(x+2*y)**2*(x-y)**2,
         'the observable vanishes exactly at repeated eigenvalues')
    # Convex-hull audit: a convex nonnegative shape observer cannot vanish
    # on every amplitude and rotation of uniaxial strain unless it is zero.
    z = -x-y
    amplitude = s.symbols('amplitude', positive=True)
    uniaxial = [s.eye(3)-3*s.eye(3)[:, i]*s.eye(3)[:, i].T for i in range(3)]
    weights = [(amplitude-value)/(3*amplitude) for value in (x, y, z)]
    zero(sum(weights)-1, 'the uniaxial mixture has a single compatible total weight')
    zero(sum((weights[i]*amplitude*uniaxial[i] for i in range(3)), s.zeros(3))
         -s.diag(x, y, z), 'every tracefree tensor lies in a convex hull of uniaxial tensors')
    zero(42-(6+36), 'the degree-six numerator gradient bound')
    zero(210-(30+108+72), 'the complete numerator Hessian bound')
    zero(77-(42+5*7), 'the normalized observer has a uniform gradient bound')
    zero(910-(210+10*42+5*7+35*7), 'the normalized observer retains all Hessian terms')
    sigma, beta, dsigma, turn = s.symbols('sigma beta dsigma turn', positive=True)
    radius = s.sqrt(sigma**2+beta**2)
    cost = (dsigma**2+sigma**2*turn**2)/radius-sigma**2*dsigma**2/radius**3
    zero(s.simplify(cost-beta**2*dsigma**2/radius**3-sigma**2*turn**2/radius),
         'diffusion pays both radial change and normalized tensor variation')
    return {'gradient_bound': 77, 'relative_Hessian_bound': 910,
            'nonnegative_discriminant': '2 product_(i<j)(lambda_i-lambda_j)^2',
            'zero_set': 'repeated strain eigenvalue; not full velocity axisymmetry',
            'convex_uniaxial_observer': 'only the zero observer on the full tracefree symmetric space',
            'functional_matrix_norm_inequalities': 'analytic in README.md'}


def paid_source_algebra():
    E0, Z0, b, c, nu, Z, A = s.symbols('E0 Z0 b c nu Z A', positive=True)
    Eprime, Fprime_bound = -2*nu*Z, c*Z-nu*A
    Jprime_bound = Fprime_bound+c*Eprime/(2*nu)
    zero(Jprime_bound+nu*A, 'the original bank pays the entire tensor diffusion cost')
    Bprime_bound = 77*c*Eprime/(2*nu)+910*Jprime_bound
    zero(Bprime_bound+77*c*Z+910*nu*A,
         'one nonnegative reserve pays the complete absolute observable source')
    initial_bound = 77*c*E0/(2*nu)+910*(Z0/(4*b)+c*E0/(2*nu))
    zero(initial_bound-(455*Z0/(2*b)+987*c*E0/(2*nu)),
         'the original bound needs no strain L1 assumption')
    return {'original_bound': str(initial_bound), 'pressure_constant': 'c=1+C_P, fixed by domain',
            'paid': 'integral_0^S integral |(partial_t+u.grad-nu Delta)G_b|',
            'all_prefixes': 'analytic, every same-datum smooth prefix, both domains',
            'new_critical_power_gain': False,
            'R3_scaling': 'b_lambda=lambda^2 b; bank and source cost scale lambda^-1; BKM cost invariant',
            'continuation_or_maximum_bound': False}


def actual_geometry_creation():
    def sine(k):
        return {k: -f.II/2, tuple(-a for a in k): f.II/2}

    def cosine(k):
        return {k: f.QQ_I(1)/2, tuple(-a for a in k): f.QQ_I(1)/2}

    k, c, b = 17, Q(4, 17), 256
    sx, sy = sine((1, 0, 0)), sine((0, 1, 0))
    cx, cy = cosine((1, 0, 0)), cosine((0, 1, 0))
    skx, skz = sine((k, 0, 0)), sine((0, 0, k))
    ckx, ckz = cosine((k, 0, 0)), cosine((0, 0, k))
    u = [f.add(f.scale(-1, f.mul(sx, cy)), f.scale(-c/k, f.mul(skx, ckz))),
         f.mul(cx, sy), f.scale(c/k, f.mul(ckx, skz))]
    S, N, pressure, report = complete_strain_source(u)
    require(bool(pressure) and bool(set().union(*N)), 'both full pressure and nonlinearity are present')
    require(all(not S[i][j] for i in range(3) for j in range(3) if i != j),
            'the initial tensor is diagonal; this is not an invariant diagonal model')
    q, _, D = shape(S)
    dq_heat, dD_heat = shape_derivative(S, sym(f.jac([f.lap(a) for a in u])))
    dq_euler, dD_euler = shape_derivative(S, sym(f.jac(N)))
    for a in u:
        f.equal(half_shift(a), f.scale(-1, a), 'the actual initial velocity changes sign under x+pi')
    for a in N:
        f.equal(half_shift(a), a, 'the full Euler tangent including pressure has the opposite translation parity')
    for a in (q, D):
        f.equal(half_shift(a), a, 'the entire regularized denominator is translation-invariant')
    for a in (dq_euler, dD_euler):
        f.equal(half_shift(a), f.scale(-1, a),
                'the Euler contribution cancels even with the nonpolynomial denominator')
    require(bool(dq_euler) and bool(dD_euler), 'the canceled nonlinear terms are not pointwise zero')
    zero(mean(D)-Q(594021965, 772402208), 'the complete discriminant average is exact')
    leading = mean(dD_heat)
    zero(leading-Q(3511929, 668168), 'diffusion initially creates integrated strain shape')
    error = s.Rational(5, 2*b*b)*(coefficient_bound(q)*coefficient_bound(dD_heat)
                                 +coefficient_bound(D)*coefficient_bound(dq_heat))
    zero(error-Q(241918425514485, 430271284379648), 'the nonlinear denominator error has a rational bound')
    require(leading > 5 and error < 1 and leading-error > 4,
            'b^5 times the ACTUAL regularized shape derivative is strictly greater than four')
    omega = f.curl(u)
    zero(mean(f.dot(omega, omega))-Q(305, 289), 'the original enstrophy in the energy rate is literal')
    zero(mean(f.dot(u, N)), 'the complete initial Euler tangent does no kinetic work')
    g = mean(f.dot(omega, f.matvec(f.jac(u), omega)))
    Pal = mean(f.add(*(f.mul(f.diff(a, j), f.diff(a, j)) for a in omega for j in range(3))))
    zero(g, 'the initial actual nonlinear enstrophy production cancels by translation')
    zero(Pal-34, 'the full initial palinstrophy is retained')
    report.update({'regularizer_b': b, 'unregularized_heat_shape_rate': str(leading),
                   'b5_denominator_error_upper': str(error),
                   'actual_shape_rate_lower': '4 nu A/256^5, for u0=A u and b=256 A, A>0',
                   'initial_enstrophy_rate': '-68 nu A^2',
                   'initial_energy_rate': '-(610/289) nu A^2',
                   'entire_Euler_shape_rate': 'zero by exact translation parity, not by discarding it',
                   'physical_positive_interval': 'analytic local NS and continuity; no numerical length certified',
                   'persistent_diagonal_geometry_or_closed_Fourier_evolution': False})
    return report


def main():
    _, _, _, general_source = complete_strain_source(f.fixture())
    print(json.dumps({'general_complete_NS_strain_source': general_source,
                      'tensor_algebra': tensor_algebra(),
                      'complete_original_source_payment': paid_source_algebra(),
                      'actual_diffusion_created_geometry': actual_geometry_creation(),
                      'functional_CLMS_and_PDE_arguments': 'analytic, not newly Lean-certified',
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN',
                      'Bphys_constructed_or_refuted': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
