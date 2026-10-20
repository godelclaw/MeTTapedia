#!/usr/bin/env python3
"""Current critical spread, full nonlinear acceleration and actual source renewal.

All finite Fourier and pressure coefficients are exact. Function-space
identities, uniform local PDE intervals and continuation are analytic in
README.md; this checker does not certify them in Lean.
"""
import json
import math
from fractions import Fraction as Q

import sympy as s

from solenoidal_geometric_cost import add, cross, eqv, f, harmonic, pm, projection, scale
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import modes, sobolev_pair


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def zero(expr, label):
    require(s.simplify(expr) == 0, label)


def enclosure(expr):
    """Rational square-root enclosures; no floating-point sign decisions."""
    lower = upper = s.Rational(0)
    for term in s.expand(s.radsimp(s.simplify(expr))).as_ordered_terms():
        if term == 0:
            continue
        c, root = term.as_coeff_Mul()
        require(c.is_Rational, 'root coefficient must be rational')
        if root == 1:
            lower += c
            upper += c
            continue
        require(root.is_Pow and root.exp == s.Rational(1, 2)
                and root.base.is_Integer and root.base > 0,
                ('unhandled exact radical', term, c, root, expr))
        n, d = int(root.base), 10**8
        a = math.isqrt(n*d*d)
        lo, hi = s.Rational(a, d), s.Rational(a+1, d)
        require(lo*lo <= n < hi*hi, 'invalid rational square-root bracket')
        lower += c*(lo if c > 0 else hi)
        upper += c*(hi if c > 0 else lo)
    return lower, upper


def nonlinear(u):
    return projection(cross(u, f.curl(u)))


def tangent(u, v):
    return projection(add(cross(v, f.curl(u)), cross(u, f.curl(v))))


def derivative(u, j):
    return [f.diff(row, j) for row in u]


def lap(u):
    return [f.lap(row) for row in u]


def moment(u, power):
    return sobolev_pair(u, u, power)


def spectral_system(u, nu, label):
    b = nonlinear(u)
    jets, pressures = velocity_time_jets(u, nu, 2)
    eqv(jets[1], add(scale(nu, lap(u)), b),
        'the actual momentum tangent retains every pressure and nonlinear output')
    require(pm.divergence(u) == {} and pm.divergence(b) == {},
            'physical velocity and projected nonlinear acceleration must be solenoidal')
    zero(sobolev_pair(u, b, 0), 'the full NS kinetic nonlinear work vanishes')
    values = {j: moment(u, j) for j in range(6)}
    rates = {j: 2*sobolev_pair(u, jets[1], j) for j in range(4)}
    sources = {j: 2*sobolev_pair(u, b, j) for j in range(4)}
    for j in range(4):
        zero(rates[j]-sources[j]+2*s.Rational(nu)*values[j+2],
             'complete physical spectral moment balance')
    M, Z, L = values[1], values[2], values[3]
    beta = Z/M
    spread = s.simplify(L-Z*Z/M)
    Y = moment(b, -1)
    centered_N_pair = 2*(sobolev_pair(u, b, 1)-beta*sobolev_pair(u, b, 0))
    zero(centered_N_pair-sources[1], 'centering removes kinetic work, not physical modes')
    det = s.simplify(spread*Y-sources[1]**2/4)
    require(enclosure(det)[0] >= 0, 'the full current joint Gram matrix must be positive')
    spread_rate = s.simplify(rates[3]-2*beta*rates[2]+beta*beta*rates[1])
    spreading_source = s.simplify(sources[3]-2*beta*sources[2]+beta*beta*sources[1])
    spreading_diffusion = s.simplify(values[5]-2*beta*values[4]+beta*beta*L)
    require(enclosure(spreading_diffusion)[0] >= 0,
            'the complete centered viscous cost is nonnegative')
    zero(spread_rate-spreading_source+2*s.Rational(nu)*spreading_diffusion,
         'the optimal center derivative cancels without freezing its evolution')
    commutator = add(*(nonlinear(derivative(u, j)) for j in range(3)))
    actual_source_tangent = tangent(u, jets[1])
    eqv(actual_source_tangent,
        add(scale(nu, lap(b)), tangent(u, b), scale(-2*nu, commutator)),
        'full nonlinear-acceleration evolution includes the viscous product commutator')
    Yrate = 2*sobolev_pair(b, actual_source_tangent, -1)
    renewal = 2*sobolev_pair(b, tangent(u, b), -1)
    viscous_cross = -4*s.Rational(nu)*sobolev_pair(b, commutator, -1)
    zero(Yrate+2*s.Rational(nu)*moment(b, 1)-renewal-viscous_cross,
         'the complete current source-energy rate retains both signed bills')
    temporal = jets[1]
    eqv(jets[2], add(scale(nu, lap(temporal)), tangent(u, temporal)),
        'actual time differentiation has the full unforced linearized NS equation')
    zeta = moment(temporal, -1)
    zero(zeta-Y-s.Rational(nu)**2*L+s.Rational(nu)*sources[1],
         'the negative actual temporal action is retained in the exact square')
    zero(rates[1]+s.Rational(nu)*L-(Y-zeta)/s.Rational(nu),
         'critical renewal is the signed nonlinear-minus-temporal action gap')
    temporal_rate = 2*sobolev_pair(temporal, jets[2], -1)
    temporal_production = 2*sobolev_pair(temporal, tangent(u, temporal), -1)
    zero(temporal_rate+2*s.Rational(nu)*moment(temporal, 1)-temporal_production,
         'the full actual tangent has no unaccounted source commutator')
    zero(sobolev_pair(u, temporal, 0)+s.Rational(nu)*Z,
         'the temporal action retains exact unforced kinetic dissipation')
    require(enclosure(s.simplify(zeta*M-s.Rational(nu)**2*Z*Z))[0] >= 0,
            'actual temporal action includes the compulsory original energy loss')
    residual0 = [harmonic((0, 0, 1), 'cos'), {}, {}]
    control = [{}, harmonic((2, 0, 0)), {}]
    lifted_a = add(temporal, residual0)
    lifted_a_rate = add(scale(nu, lap(lifted_a)), tangent(u, lifted_a), control)
    eqv(add(lifted_a, scale(-nu, lap(u)), scale(-1, b)), residual0,
        'the lift must preserve the exact initial fluid-residual boundary datum')
    eqv(add(lifted_a_rate, scale(-nu, lap(lifted_a)), scale(-1, tangent(u, lifted_a))),
        control, 'the tangent control is exactly the derivative of the physical force residual')
    return {
        'label': label, 'nu': str(nu), 'spatial_rank': int(s.Matrix(modes(u)).rank()),
        'pressure_modes': len(pressures[0]), 'nonlinear_source_modes': len(modes(b)),
        'resources': {name: str(value) for name, value in
                      [('E', values[0]), ('M', M), ('Z', Z), ('L', L), ('Y', Y)]},
        'centered_spread': str(spread), 'current_Gram_determinant': str(det),
        'critical_source_P': str(sources[1]),
        'source_renewal': str(renewal), 'viscous_commutator_work': str(viscous_cross),
        'actual_M_rate': str(rates[1]), 'actual_Y_rate': str(Yrate),
        'actual_temporal_action_zeta': str(zeta), 'temporal_action_rate': str(temporal_rate),
        'lift_compatibility': 'r=a-nuDelta u-N(u), rprime=g; g=0 alone leaves constant r0 forcing, actual unforced histories require BOTH r0=0 and g=0',
    }


def cyclic_first_return():
    u = seed(Q(1))
    n = nonlinear(u)
    root2, root5 = s.sqrt(2), s.sqrt(5)
    a = 3*(root2-1)/2
    b = 9*root2/4-3
    d = -15*root2/16+3*root5/40+s.Rational(3, 4)
    require(enclosure(a)[0] > 0 and enclosure(b)[0] > 0
            and enclosure(d)[1] < 0,
            'critical growth and depletion of its current source have different signs')
    require(enclosure(a+2*d)[1] < 0,
            'the positive original-amplitude source correction pays this first return')
    records = []
    for nu in (Q(0), Q(1), Q(3, 2)):
        jets, pressures = velocity_time_jets(u, nu, 3)
        n1 = tangent(u, jets[1])
        n2 = add(tangent(u, jets[2]), scale(2, nonlinear(jets[1])))
        zero(moment(u, 0)-s.Rational(3, 2), 'original cyclic kinetic resource')
        require({sum(x*x for x in k) for k in modes(u)} == {1},
                'the entire original velocity lies on one Laplacian shell')
        require({sum(x*x for x in k) for k in modes(n)} == {2},
                'the entire first actual source creates the higher shell')
        M2 = 2*moment(jets[1], 1)+2*sobolev_pair(u, jets[2], 1)
        zero(M2-6*s.Rational(nu)**2-a, 'the full parent return is retained')
        Y2 = 2*moment(n1, -1)+2*sobolev_pair(n, n2, -1)
        zero(Y2-6*root2*s.Rational(nu)**2-d,
             'the source depletion is relative to its original heat forecast')
        moments = [[moment(u, j), 2*sobolev_pair(u, jets[1], j),
                    2*moment(jets[1], j)+2*sobolev_pair(u, jets[2], j)]
                   for j in (1, 2, 3)]
        t = s.symbols('t', real=True)
        poly = lambda row: sum(row[j]*t**j/math.factorial(j) for j in range(3))
        M, Z, L = map(poly, moments)
        zero(s.diff(L-Z*Z/M, t, 2).subs(t, 0)-2*b,
             'new physical spread is quadratic despite zero initial spread and rate')
        records.append({'nu': str(nu), 'pressure_modes': [len(p) for p in pressures],
                        'full_velocity_jet_modes': [len(modes(v)) for v in jets]})
    return {
        'datum': 'A*(sin y,sin z,sin x), every finite A>0 and nu>0',
        'P_t_coefficient': str(a), 'W_t_squared_coefficient': str(b),
        'source_Y_heat_difference_second_derivative': str(d),
        'joint_Q_heat_difference_second_derivative': str(s.simplify(a+2*d)),
        'joint_Q': 'M+(2/A^2)Y, with A fixed at the original time',
        'actual_local_conclusions': 'M exceeds its heat forecast; Y and Q lie below theirs on a short actual interval; no global bound or invariant shell asserted',
        'diffusion_caution': 'P~t,W~t^2 excludes a finite linear spread-only price for P near zero, but does not exclude payment by the full initial viscous cost',
        'full_jets': records,
        'trust': 'coefficients exact; actual intervals and uniform positive-viscosity amplitude comparison analytic',
    }


def simultaneous_physical_growth():
    base = [{}, harmonic((3, 0, 0)),
            f.add(harmonic((0, 4, 0), 'cos'),
                  f.scale(-1, harmonic((3, 4, 0), 'cos')))]
    independent = [harmonic((0, 0, 1), 'cos'), harmonic((0, 0, 1)), {}]
    rows = []
    for eps in (Q(0), Q(1)):
        u = add(base, scale(eps, independent))
        n = nonlinear(u)
        jets, pressures = velocity_time_jets(u, Q(1), 1)
        P = 2*sobolev_pair(u, n, 1)
        T = 2*sobolev_pair(n, tangent(u, n), -1)
        V = s.simplify(2*sobolev_pair(n, tangent(u, jets[1]), -1)-T)
        L = moment(u, 3)
        zero(P-2, 'independent original mode does not erase positive current critical work')
        lower_T = s.Rational(3, 10) if eps == 0 else s.Integer(1)
        lower_V = -93 if eps == 0 else -200
        require(enclosure(T)[0] > lower_T
                and enclosure(T)[1] < s.Rational(3, 2)
                and enclosure(V)[0] > lower_V and enclosure(V)[1] < 0
                and enclosure(L)[1] <= 109,
                'both complete physical prices have strict rational bounds')
        require(1 < enclosure(moment(u, 1))[0]
                and enclosure(moment(u, 1))[1] <= 7
                and enclosure(moment(n, -1))[0] > s.Rational(3, 2)
                and enclosure(moment(u, 2))[0] > 1,
                'the physical fixture retains all exact original resources')
        amplitude = 512
        M_rate = s.simplify(amplitude**3*P-2*amplitude**2*L)
        Y_rate = s.simplify(amplitude**5*T+amplitude**4*V)
        require(enclosure(M_rate)[0] > 805*amplitude**2,
                'the actual critical norm grows at positive viscosity')
        lower_Y_rate = s.Rational(303, 5) if eps == 0 else s.Integer(312)
        require(enclosure(Y_rate)[0] > lower_Y_rate*amplitude**4,
                'the full actual nonlinear source grows at the same time')
        full = scale(amplitude, u)
        full_jets, _ = velocity_time_jets(full, Q(1), 2)
        temporal = full_jets[1]
        eqv(full_jets[2], add(lap(temporal), tangent(full, temporal)),
            'the large actual datum keeps full temporal pressure and all generated parents')
        zeta0 = moment(temporal, -1)
        zeta_rate = 2*sobolev_pair(temporal, full_jets[2], -1)
        temporal_T = 2*sobolev_pair(temporal, tangent(full, temporal), -1)
        require(enclosure(zeta_rate)[0] > 0,
                'the actual temporal action grows together with physical critical storage')
        require(enclosure(zeta0/amplitude**4)[0] > s.Rational(3, 2)
                and enclosure(temporal_T/amplitude**5)[1] < 2,
                'the bounded temporal correction has its own exact original-time price')
        require(18+s.Rational(8, 3)*7*2/s.Rational(3, 2) < 50
                and 50 < 2**36*amplitude**3,
                'the original energy bill pays the revised temporal-action root test')
        zero(sobolev_pair(u, n, 2)-9, 'genuine physical vorticity stretching is retained')
        rank = int(s.Matrix(modes(u)).rank())
        require(rank == (2 if eps == 0 else 3), 'spatial dimension must be explicit')
        rows.append({'epsilon': str(eps), 'spatial_rank': rank,
                     'pressure_modes': len(pressures[0]), 'source_modes': len(modes(n)),
                     'P': str(P), 'source_renewal_T': str(T),
                     'full_viscous_Y_coefficient': str(V),
                     'actual_M_rate_at_nu1': str(M_rate),
                     'actual_Y_rate_lower_at_nu1': str(enclosure(Y_rate)[0]),
                     'actual_zeta_rate_lower_at_nu1': str(enclosure(zeta_rate)[0]),
                     'zeta0_over_A4_lower': str(enclosure(zeta0/amplitude**4)[0]),
                     'temporal_T_over_A5_upper': str(enclosure(temporal_T/amplitude**5)[1])})
    return {
        'genuine_3D_datum': '512nu*(cos z,sin(3x)+sin z,cos(4y)-cos(3x+4y)), nu>0',
        'actual_common_interval': 'M(t)>M0,Y(t)>Y0 and zeta(t)>zeta0, while Eprime=-2nu Z<0 and g(0)=9*(512nu)^3>0',
        'refuted_class': 'neither M+c0 Y nor M+c0 zeta can be universally nonincreasing for ANY fixed c0>=0, including one selected from this full original datum',
        'not_refuted': 'an original-data allowance for positive bursts, an energy-discounted or phase-sensitive joint reserve, Ben mechanism or regularity',
        'PDE_scope': 'base triangular flow is globally regular; the genuine 3D datum uses actual local smooth existence at this full amplitude, with full canonical pressure',
        'cases': rows,
    }


def exact_candidate_defect():
    M, Y, zeta, E, Z, L, Da, nu, alpha, kappa = s.symbols(
        'M Y zeta E Z L Da nu alpha kappa', positive=True)
    Ta = s.symbols('Ta', real=True)
    denominator = zeta+alpha*M
    Qstock = M+8*M*zeta/denominator
    qM, qa = s.diff(Qstock, M), s.diff(Qstock, zeta)
    zero(qM-1-8*zeta**2/denominator**2, 'the physical norm weight is positive')
    zero(qa-8*alpha*M**2/denominator**2, 'the true temporal-action weight saturates')
    zero(M*qM+zeta*qa-Qstock, 'the exact energy discount uses scalar homogeneity')
    zero(9*M-Qstock-8*alpha*M**2/denominator,
         'the corrected stock is at most nine times current physical M')
    M0, a0, H = s.symbols('M0 zeta0 H', positive=True)
    alpha0 = 3*a0/M0+nu/H
    Q0 = Qstock.subs({M: M0, zeta: a0, alpha: alpha0})
    zero(3*M0-Q0-2*M0**2*nu/(4*H*a0+M0*nu), 'the original stock is at most three M0')
    gap = (Y-zeta)/nu
    rate = qM*(gap-nu*L)+qa*(Ta-2*nu*Da)
    weight = s.exp(kappa*E/(2*nu))
    bill = qM*gap+qa*Ta-nu*qa*Da-kappa*Z*Qstock
    zero(weight*(rate-kappa*Z*Qstock)+nu*weight*(qM*L+qa*Da)-weight*bill,
         'the full weighted tangent defect retains the negative temporal action')
    dilation = s.symbols('dilation', positive=True)
    zero(Qstock.subs({zeta: dilation**2*zeta, alpha: dilation**2*alpha})-Qstock,
         'whole-space scaling preserves the bounded current critical stock')
    zero(kappa*dilation*E/dilation-kappa*E, 'the original energy discount has critical scaling')
    d1, d2, t1, t2 = s.symbols('d1 d2 t1 t2', positive=True)
    zero(d1**2/t1+d2**2/t2-(d1+d2)**2/(t1+t2)
         -(d1*t2-d2*t1)**2/(t1*t2*(t1+t2)),
         'the actual two-leg action lower bound retains both durations and displacements')
    return {
        'controlled_lift': 'u_t=a,a_t=nuDelta a+DN(u)[a]+g implies rprime=g for r=a-nuDelta u-N(u); initial r0=0 and g=0 identify actual unforced NS',
        'actual_time_tangent': 'a=u_t=nu Delta u+N(u), a_t-nu Delta a=DN(u)[a], a0 fixed by the actual original unforced equation',
        'actual_episode_cost': 'integral_s^t zeta>=||u(t)-u(s)||H^-1/2^2/(t-s); two legs have additive costs, approximate return within epsilon after excursion d costs at least (2d-epsilon)^2/duration for 0<=epsilon<d; actual difference fields, not a freely selected path',
        'signed_action_identity': 'zeta=||Lambda^-1/2 a||2^2=Y+nu^2L-nu Pcrit; Mprime+nu L=(Y-zeta)/nu',
        'tangent_action_rate': 'zeta_prime+2nu D_a=T_a, D_a=||Lambda^1/2 a||2^2,T_a=2<Lambda^-1a,DN(u)[a]>',
        'original_parameters': 'alpha0=3zeta0/M0+nu/H>0, kappa0=2^36 Z0/nu^3; nonzero original datum,nu>0,H>0; zero datum separate',
        'bounded_current_stock': 'Q=M+8M zeta/(zeta+alpha0 M), M<=Q<=9M,Q0<=3M0',
        'weights': 'qM=1+8zeta^2/(zeta+alpha0M)^2,qa=8alpha0M^2/(zeta+alpha0M)^2; both positive, alpha0 fixed from the original time',
        'full_rate': 'Rprime+nu weight(qM L+qa D_a)=weight F, R=exp[kappa0 E/(2nu)]Q',
        'exact_unpaid_F': 'F=qM(Y-zeta)/nu+qa T_a-nu qa D_a-kappa0 ZQ',
        'OPEN_original_price': 'integral_0^t weight F<=B0(u0,nu,H)<infinity for every time of every same-datum prefix; unproved, not defined by a future supremum',
        'conditional_consumer': 'M(t)+nu integral_0^t L<=3M0 exp[kappa0 E0/(2nu)]+B0; existing analytic492--495, then unchanged formal physical H1 consumers',
        'counterexample_repair': 'the simultaneous-growth fixture has qM(Y-zeta)/nu+qa T_a<50 A^3, whereas kappa0 ZQ>2^36 A^6/nu^3 for A=512nu; its original-time weighted defect is negative, not a complete-history proof',
        'whole_space_scaling': 'H->H/lambda^2,E->E/lambda,M->M,Z->lambda Z,Y,zeta->lambda^2(Y,zeta),alpha0->lambda^2alpha0,kappa0->lambda kappa0; Q,R and integrated price invariant',
        'Tao_filter': 'kinetic centering, Gram and square-action identities also hold in autonomous energy-conserving averaged models; the successful signed price must use actual full-NS source geometry',
        'no_claim': 'no arbitrary-data payment, no new formal theorem, no universal later differential sign or stationary-action minimization',
    }


def main():
    cyclic = seed(Q(1))
    perturbed = add([{}, harmonic((3, 0, 0)),
                     f.add(harmonic((0, 4, 0), 'cos'),
                           f.scale(-1, harmonic((3, 4, 0), 'cos')))],
                    [harmonic((0, 0, 1), 'cos'), harmonic((0, 0, 1)), {}])
    checks = [spectral_system(cyclic, Q(2, 3), 'cyclic original'),
              spectral_system(add(cyclic, scale(Q(1, 2), nonlinear(cyclic))),
                              Q(3, 2), 'changed cyclic parents'),
              spectral_system(perturbed, Q(1), 'genuine 3D simultaneous-growth shape')]
    print(json.dumps({'exact_physical_balances': checks,
                      'cyclic_first_return': cyclic_first_return(),
                      'simultaneous_physical_growth': simultaneous_physical_growth(),
                      'candidate_and_unpaid_price': exact_candidate_defect(),
                      'status': 'exact finite coefficients passed; full physical identities and local intervals analytic; arbitrary-data history payment OPEN'},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
