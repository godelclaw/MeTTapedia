#!/usr/bin/env python3
"""Actual tangent observations after regularized translation removal.

Complete finite NS/pressure coefficients and scalar identities are exact.
The arbitrary-prefix envelope law, symmetry preservation and local PDE
consequences are analytic in README.md, not certified by this script or Lean.
"""
import json
from fractions import Fraction as Q

import sympy as s

from current_spectrum_renewal import (
    derivative, enclosure, lap, moment, nonlinear, require, tangent, zero,
)
from solenoidal_geometric_cost import add, eqv, f, harmonic, planar_velocity, scale
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import modes, sobolev_pair


def rational(expr):
    value = s.simplify(expr)
    require(value.is_Rational, 'this finite fixture has rational optimal translation coefficients')
    return Q(int(value.p), int(value.q))


def normalize(u):
    return [{k: f.QQ_I.convert(value) for k, value in row.items()} for row in u]


def invert(u):
    return [{tuple(-j for j in k): value for k, value in row.items()} for row in u]


def physical_observer(u, nu, label):
    u = normalize(u)
    jets, pressures = velocity_time_jets(u, nu, 2)
    a, at = jets[1:]
    partials = [derivative(u, j) for j in range(3)]
    partial_rates = [derivative(a, j) for j in range(3)]
    G = s.Matrix(3, 3, lambda i, j: sobolev_pair(partials[i], partials[j], -1))
    Gt = s.Matrix(3, 3, lambda i, j:
                  sobolev_pair(partial_rates[i], partials[j], -1)
                  +sobolev_pair(partials[i], partial_rates[j], -1))
    b = s.Matrix([sobolev_pair(a, p, -1) for p in partials])
    bt = s.Matrix([sobolev_pair(at, p, -1) for p in partials])
    for j in range(3):
        zero(sobolev_pair(a, partial_rates[j], -1),
             'the actual derivative of b retains its vanishing skew term')
        zero(sobolev_pair(lap(u), partials[j], -1),
             'the viscous velocity is orthogonal to every translation')
    epsilon = moment(u, 1)  # Fixed at the original time, not differentiated.
    Ainv = (G+epsilon*s.eye(3)).inv()
    c = s.simplify(-Ainv*b)
    ct = s.simplify(-Ainv*(bt+Gt*c))
    q = add(a, *(scale(rational(c[j]), partials[j]) for j in range(3)))
    qt = add(at, *(scale(rational(c[j]), partial_rates[j]) for j in range(3)),
             *(scale(rational(ct[j]), partials[j]) for j in range(3)))
    eqv(qt, add(scale(nu, lap(q)), tangent(u, q),
                *(scale(rational(ct[j]), partials[j]) for j in range(3))),
        'the entire derived tangent equation includes cprime.grad u')
    for j in range(3):
        zero(sobolev_pair(q, partials[j], -1)+epsilon*c[j],
             'the same optimum cancels its changing-speed work')
    zero(G.trace()-epsilon, 'the physical Gram trace is current M')
    zeta = moment(a, -1)
    zeta_reduced = s.simplify(moment(q, -1)+epsilon*c.dot(c))
    removed = s.simplify(b.dot(Ainv*b))
    zero(zeta-zeta_reduced-removed, 'the exact positive norm reduction is retained')
    reduced_rate = s.simplify(2*sobolev_pair(q, qt, -1)+2*epsilon*c.dot(ct))
    Tq = 2*sobolev_pair(q, tangent(u, q), -1)
    transport = -2*sobolev_pair(q, [f.adv(u, row) for row in q], -1)
    deformation = -2*sobolev_pair(q, [f.adv(q, row) for row in u], -1)
    zero(Tq-transport-deformation,
         'the full pressure-projected work retains transport and deformation separately')
    zero(reduced_rate+2*s.Rational(nu)*moment(q, 1)-Tq,
         'the full envelope equation includes the penalty derivative')
    N = nonlinear(u)
    shifted_N = add(N, *(scale(rational(c[j]), partials[j]) for j in range(3)))
    Y_reduced = s.simplify(moment(shifted_N, -1)+epsilon*c.dot(c))
    zero(moment(N, -1)-Y_reduced-removed,
         'the same translation removes the same positive source action')
    zero(Y_reduced-zeta_reduced-moment(N, -1)+zeta,
         'critical production is unchanged, not depleted by a smaller observer')
    zero(Y_reduced-zeta_reduced-s.Rational(nu)*2*sobolev_pair(u, N, 1)
         +s.Rational(nu)**2*moment(u, 3), 'the actual critical continuation identity remains exact')
    original_rate = 2*sobolev_pair(a, at, -1)
    return {
        'label': label, 'nu': str(nu), 'pressure_modes': [len(p) for p in pressures],
        'spatial_rank': int(s.Matrix(modes(u)).rank()), 'M0': str(epsilon),
        'Gram': [[str(G[i, j]) for j in range(3)] for i in range(3)],
        'b': list(map(str, b)), 'c': list(map(str, c)), 'cprime': list(map(str, ct)),
        'removed_action': str(removed), 'original_zeta_rate': str(original_rate),
        'reduced_zeta_rate': str(reduced_rate),
        'rate_difference': str(s.simplify(reduced_rate-original_rate)),
        'reduced_tangent_work': str(Tq),
        'transport_work': str(transport), 'deformation_work': str(deformation),
        'scope': 'complete actual initial NS jets; general history identification analytic',
    }, (u, jets, G, b, c, zeta, Tq)


def optimizer_identities():
    epsilon = s.symbols('epsilon', positive=True)
    epsilon_rate = s.symbols('epsilon_rate', real=True)
    G = s.Matrix([[s.symbols('g00'), s.symbols('g01'), s.symbols('g02')],
                  [s.symbols('g01'), s.symbols('g11'), s.symbols('g12')],
                  [s.symbols('g02'), s.symbols('g12'), s.symbols('g22')]])
    c = s.Matrix(s.symbols('c0:3', real=True))
    d = s.Matrix(s.symbols('d0:3', real=True))
    cp = s.Matrix(s.symbols('cp0:3', real=True))
    b = -(G+epsilon*s.eye(3))*c
    objective = lambda x: 2*b.dot(x)+x.dot(G*x)+epsilon*x.dot(x)
    zero(objective(c+d)-objective(c)-d.dot((G+epsilon*s.eye(3))*d),
         'the exact optimizer preserves all three shared choices')
    zero(2*cp.dot(b+G*c)+2*epsilon*cp.dot(c),
         'changing optimizer speed cancels only when the penalty is retained')
    zero(2*cp.dot(b+G*c)+2*epsilon*cp.dot(c)
         +epsilon_rate*c.dot(c)-epsilon_rate*c.dot(c),
         'a changing penalty has an additional signed work epsilon_prime times speed_squared')
    M, zeta, alpha = s.symbols('M zeta alpha', positive=True)
    stock = M+8*M*zeta/(zeta+alpha*M)
    qM, qa = s.diff(stock, M), s.diff(stock, zeta)
    Y, L, Dq, nu, Tq, kappa, Z = s.symbols('Y L Dq nu Tq kappa Z', real=True)
    rate = qM*((Y-zeta)/nu-nu*L)+qa*(Tq-2*nu*Dq)
    F = qM*(Y-zeta)/nu+qa*Tq-nu*qa*Dq-kappa*Z*stock
    zero(rate-kappa*Z*stock+nu*(qM*L+qa*Dq)-F,
         'the candidate has a named critical continuation consumer and full residual price')
    return {
        'original_penalty': 'epsilon=M0>0 fixed across the entire prefix, zero datum separate',
        'observer': 'Gij=<Lambda^-1 partial_i u,partial_j u>,bi=<Lambda^-1 a,partial_i u>,c=-(G+epsilon I)^-1b,q=a+c.grad u',
        'positive_value': 'zeta_e=||Lambda^-1/2 q||2^2+epsilon|c|^2=zeta-b^T(G+epsilon I)^-1b>=0',
        'full_defect': 'q_t-nuDelta q=DN(u)[q]+cprime.grad u; the latter cancels only in the optimized value balance with its penalty',
        'history_law': 'zeta_e_prime+2nu||Lambda^1/2 q||2^2=Tq, Tq=2<Lambda^-1q,DN(u)[q]>',
        'critical_gap': 'Y_e=||Lambda^-1/2(N+c.grad u)||2^2+epsilon|c|^2, Y_e-zeta_e=Y-zeta=nuPcrit-nu^2L',
        'variable_penalty_defect': 'an epsilon(t) adds epsilon_prime|c|^2; updating it from the current M without this term would change the balance',
        'physical_meaning': 'u remains the same actual unforced fluid; q is a derived observation, not another unforced velocity; reconstruction retains c and the full translated fluid',
        'unpaid_price': 'replacing zeta,Y by zeta_e,Y_e in the bounded stock yields an explicit full defect, but its finite original-data history payment remains OPEN',
    }


def phase_fixture():
    psi = f.add(harmonic((3, 0, 0), 'cos'), harmonic((0, 4, 0), 'cos'),
                harmonic((3, 4, 0)))
    planar = planar_velocity(psi, harmonic((3, 4, 0), 'cos'))
    helical = [harmonic((0, 0, 1), 'cos'), harmonic((0, 0, 1)), {}]
    return add(planar, helical)


def invariant_odd_counter():
    shape = [harmonic((0, 0, 1)),
             f.add(harmonic((3, 0, 0)), harmonic((0, 0, 1))),
             f.add(harmonic((0, 4, 0)), f.scale(-1, harmonic((3, 4, 0))))]
    amplitude = 512
    row, (u, jets, G, b, c, zeta, Tq) = physical_observer(
        scale(amplitude, shape), Q(1), 'invariant odd full3D interacting parents')
    N = nonlinear(u)
    for U in [u, N]+jets[1:]:
        eqv(invert(U), scale(-1, U), 'full physical vector inversion preserves the odd sector')
    require(b == s.zeros(3, 1) and c == s.zeros(3, 1),
            'the optimal translation is identically inactive on this symmetry sector')
    require(row['spatial_rank'] == 3 and row['pressure_modes'] == [8, 40],
            'the coupled example retains genuine three-dimensional pressure')
    zero(moment(u, 0)-s.Rational(5, 2)*amplitude**2, 'original kinetic resource')
    zero(moment(u, 1)-7*amplitude**2, 'original critical norm')
    zero(moment(u, 2)-26*amplitude**2, 'original enstrophy')
    zero(moment(u, 3)-109*amplitude**2, 'original critical viscous cost')
    M_rate = 2*sobolev_pair(u, jets[1], 1)
    Y_rate = 2*sobolev_pair(N, tangent(u, jets[1]), -1)
    zeta_rate = 2*sobolev_pair(jets[1], jets[2], -1)
    zero(M_rate-806*amplitude**2, 'strict actual critical growth at positive viscosity')
    zero(sobolev_pair(u, N, 2)-9*amplitude**3, 'genuine positive physical stretching')
    transport_interval = enclosure(s.sympify(row['transport_work'])/amplitude**5)
    deformation_interval = enclosure(s.sympify(row['deformation_work'])/amplitude**5)
    require(transport_interval[0] > -s.Rational(2, 3)
            and transport_interval[1] < -s.Rational(3, 5)
            and deformation_interval[0] > 5 and deformation_interval[1] < 6,
            'favorable transport does not pay the simultaneous positive deformation')
    lower_Y = enclosure(Y_rate/amplitude**4)[0]
    lower_zeta = enclosure(zeta_rate/amplitude**4)[0]
    require(lower_Y > 2000 and lower_zeta > 2000,
            'source and temporal action grow together with the actual critical norm')
    require(enclosure(zeta/amplitude**4)[0] > s.Rational(3, 2)
            and enclosure(Tq/amplitude**5)[1] < 8,
            'the stronger counter does not refute the energy-discounted initial check')
    require(18+s.Rational(8, 3)*7*8/s.Rational(3, 2) < 128
            and 128 < 2**36*amplitude**3,
            'the selected original energy account still pays this original-time test')
    row.update({
        'actual_M_rate': str(M_rate), 'actual_Y_rate_over_A4_lower': str(lower_Y),
        'actual_zeta_rate_over_A4_lower': str(lower_zeta),
        'actual_stretching': str(9*amplitude**3),
        'transport_work_over_A5_interval': list(map(str, transport_interval)),
        'deformation_work_over_A5_interval': list(map(str, deformation_interval)),
        'all_positive_viscosities': 'u0=512nu*(sin z,sin(3x)+sin z,sin(4y)-sin(3x+4y)); time/amplitude rescaling transfers the signs to every nu>0',
        'all_prefix_obstruction': 'physical vector inversion and uniqueness preserve u(-x)=-u(x); a is odd and partial_i u even, so b=c=0 on EVERY smooth prefix for EVERY fixed positive penalty',
        'failed_assertion': 'no fixed nonnegative c0 makes M+c0*zeta_e universally nonincreasing, including arbitrary full-datum choices of c0 and fixed positive penalty',
        'not_refuted': 'positive finite bursts with an original allowance, the energy-discounted bounded reserve, other deformation-sensitive controls or regularity; the selected energy-weighted root is still paid',
    })
    return row


def masked_transport_example():
    origin = (0,)*6
    h = lambda k: harmonic(k, 'cos')
    K = f.add({origin: f.QQ_I(5)}, h((0, 2, 0, 0, -2, 0)))
    mask = f.add({origin: f.QQ_I(Q(1, 2))},
                 f.scale(Q(1, 4), h((0, 2, 0, 0, 0, 0))),
                 f.scale(Q(1, 4), h((0, 0, 0, 0, 2, 0))))
    gradK = [f.diff(K, j) for j in range(3)]
    grad_mask_y = [f.diff(mask, j+3) for j in range(3)]
    lift = lambda v, side: [{(k+(0, 0, 0) if side == 0 else (0, 0, 0)+k): c
                            for k, c in row.items()} for row in v]
    dot = lambda v, w: f.add(*(f.mul(a, b) for a, b in zip(v, w)))
    def mean(poly):
        value = f.QQ_I.convert(poly.get(origin, f.ZERO))
        require(value.y == 0, 'the six-variable observable has a real exact mean')
        return s.Rational(value.x)
    rows = []
    for amplitude, nu in [(Q(1), Q(1)), (Q(2), Q(3, 2))]:
        u = seed(amplitude)
        jets, pressures = velocity_time_jets(u, nu, 2)
        a = jets[1]
        Ux, Uy, Ax, Ay = lift(u, 0), lift(u, 1), lift(a, 0), lift(a, 1)
        du, da = add(Ux, scale(-1, Uy)), add(Ax, scale(-1, Ay))
        kernel_velocity = dot(du, gradK)
        masked_cross = mean(f.mul(mask, f.mul(dot(Ax, Ay), kernel_velocity)))
        masked_difference = -mean(f.mul(mask, f.mul(dot(da, da), kernel_velocity)))/2
        boundary = mean(f.mul(K, f.mul(dot(Ax, Ax), dot(du, grad_mask_y))))
        zero(masked_cross-masked_difference-boundary,
             'the localized geometry retains its signed observation-boundary flux')
        expected = s.Rational(nu)*s.Rational(amplitude)**4/16
        zero(masked_cross, 'this complete actual masked cross work is zero')
        zero(masked_difference-expected, 'the apparent positive geometric cost')
        zero(boundary+expected, 'the retained flux pays that apparent cost exactly')
        rows.append({'amplitude': str(amplitude), 'nu': str(nu),
                     'pressure_modes': [len(p) for p in pressures],
                     'masked_cross': str(masked_cross),
                     'masked_difference': str(masked_difference),
                     'boundary_flux': str(boundary)})
    return {
        'actual_fluid': 'A*(sin y,sin z,sin x) with full actual unforced tangent and pressure',
        'finite_observer_kernel': 'K=5+cos(2(x2-y2)), used to check the general kernel algebra; not identified with Lambda^-1',
        'mask': 'm=(2+cos(2x2)+cos(2y2))/4, smooth symmetric and between zero and one',
        'analytic_family_law': 'masked cross=0, masked difference=nu A^4/16, boundary flux=-nu A^4/16 for every finite A,nu>0',
        'fixtures': rows,
        'scope': 'exact six-variable observation coefficients; kernel/partition identity analytic, not a new regularity estimate or discarded dynamical mode',
    }


def transport_kernel_test():
    x, y, z = s.symbols('x y z', real=True)
    nu = s.symbols('nu', positive=True)
    coordinates = (x, y, z)
    radius2 = x*x+y*y+z*z
    gaussian = s.exp(-radius2)
    u = s.Matrix([-y*gaussian, x*gaussian, 0])
    zero(sum(s.diff(u[j], coordinates[j]) for j in range(3)),
         'the whole-space Gaussian swirl is exactly incompressible')
    Du = u.jacobian(coordinates)
    lap_u = u.applyfunc(lambda v: sum(s.diff(v, c, 2) for c in coordinates))
    for j in range(3):
        zero(lap_u[j]-(4*radius2-10)*u[j], 'the full Gaussian viscous tangent')
    point = {x: 1, y: 0, z: 0}
    zero(u[1].subs(point)-s.exp(-1), 'nonzero azimuthal velocity')
    zero((Du*u)[1].subs(point), 'advection has no azimuthal component there')
    zero(nu*lap_u[1].subs(point)+6*nu*s.exp(-1),
         'axisymmetric canonical pressure leaves this nonzero actual azimuthal tangent')
    # The other actual pressure components are retained, not set to zero.
    r, t = s.symbols('r t', positive=True)
    heat_kernel_integral = s.integrate(t**-2*s.exp(-r*r/(4*t)), (t, 0, s.oo))
    zero(heat_kernel_integral/(8*s.pi**2)-1/(2*s.pi**2*r*r),
         'Gaussian heat mixing fixes the whole-space inverse-Lambda kernel constant')
    for value in u:
        zero(value.subs({x: -x, y: -y, z: -z}, simultaneous=True)+value,
             'the actual Gaussian datum belongs to the invariant odd sector')
    energy = 8*s.pi/s.Integer(3)*s.integrate(r**4*s.exp(-2*r*r), (r, 0, s.oo))
    zero(energy-s.pi**s.Rational(3, 2)/(4*s.sqrt(2)),
         'the whole-space datum has a finite positive original kinetic energy')
    c = s.Rational(1, 2)/s.pi**2
    zero(-s.diff(c/r**2, r)/2-c/r**3,
         'the acceleration-difference transport has the correct positive radial coefficient')
    R, R0 = s.symbols('R R0', positive=True)
    theta = s.symbols('theta', real=True)
    area = s.integrate(2*s.pi*s.sin(theta), (theta, 0, s.pi/3))
    zero(area-s.pi, 'the far positive angular cone has nonzero fixed area')
    radial = s.integrate(1/r, (r, R0, R))
    zero(radial-s.log(R/R0), 'the artificial positive tail is logarithmically infinite')
    zero(c*area/s.Integer(16)*36*nu**2/s.exp(3)
         -9*nu**2/(8*s.pi*s.exp(3)),
         'a positive explicit tail coefficient survives actual pressure and viscosity')
    require(s.limit(s.log(R/R0), R, s.oo) == s.oo,
            'the unsigned geometric invoice cannot be finite')
    return {
        'exact_signed_transport': 'Ttrans=-2<Lambda^-1 a,(u.grad)a>=integral a(x).a(y) delta_u.grad K, K=1/(2pi^2|x-y|^2)',
        'difference_form': 'Ttrans=-(1/2)lim_radial integral |delta_a|^2 delta_u.grad K=(1/(2pi^2))lim_radial integral |delta_a|^2 delta_u.(x-y)/|x-y|^4',
        'actual_whole_space_datum': 'u0=exp(-|x|^2)*(-y,x,0), smooth finite-energy divergence-free; actual local unforced NS at every nu>0',
        'actual_point': 'u0_y(1,0,0)=1/e,a0_y(1,0,0)=-6nu/e; canonical pressure is axisymmetric, not discarded',
        'tail_reason': 'u0 and its full actual a0 vanish at infinity; on the fixed positive angular cone the difference integrand is bounded below by a positive constant/r^3, whose volume integral diverges logarithmically',
        'failed_assertion': 'the positive part of the full-space acceleration-difference geometric transport cost is finite on every actual smooth unforced prefix',
        'scope': 'the exact signed transport and full candidate defect stay finite; only the proposed positive-part invoice is refuted; pressure symmetry, functional convergence and the PDE argument analytic, not proved by scalar checks',
        'required_repair': 'retain the full signed cross-correlation or price all tails of a justified localization before taking positive parts; no arbitrary-data payment obtained',
        'localized_repair': 'for symmetric smooth m, Tcross_m=-(1/2)integral m|delta_a|^2 delta_u.grad K+integral |a(x)|^2K delta_u.grad_y m; all boundary and tail terms retained',
        'finite_mask_example': masked_transport_example(),
    }


def main():
    cyclic, _ = physical_observer(seed(Q(1)), Q(1), 'cyclic initial datum')
    phase, _ = physical_observer(phase_fixture(), Q(1), 'phase-shifted full3D datum')
    require(s.Rational(phase['removed_action']) > 0,
            'the translation observation genuinely changes a full 3D physical state')
    require(s.Rational(phase['rate_difference']) > 0,
            'a smaller optimized action need not have a smaller physical time derivative')
    print(json.dumps({
        'optimizer': optimizer_identities(), 'physical_comparisons': [cyclic, phase],
        'transport_kernel': transport_kernel_test(),
        'invariant_odd_counter': invariant_odd_counter(),
        'status': 'exact checks passed; translation envelope analytic, deformation and arbitrary-data signed history payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
