#!/usr/bin/env python3
"""Caloric tangent projection, exact parent work and original coarse prices.

Exact checks retain complete NS/pressure jets, all filtered inputs and
rational certificates for an active heat scale. The field-space envelope,
PDE, kernel estimates and continuation arguments are analytic in README.md,
not certified by this checker or in Lean.
"""
import json
from fractions import Fraction as Q

import sympy as s

from current_spectrum_renewal import (
    enclosure, lap, moment, nonlinear, require, tangent, zero,
)
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import coefficient, coefficient_inner, modes
from solenoidal_geometric_cost import eqv, f, harmonic, scale


def normalize(u):
    return [{k: f.QQ_I.convert(value) for k, value in row.items()} for row in u]


def band(u, cutoff):
    return [{k: value for k, value in row.items()
             if sum(j*j for j in k) >= cutoff*cutoff} for row in u]


def shell_pair(u, v, power=0):
    result = {}
    for k in modes(u):
        n = sum(j*j for j in k)
        value = s.Integer(n)**s.Rational(power, 2)*s.Rational(
            coefficient_inner(coefficient(u, k), coefficient(v, k)))
        result[n] = s.simplify(result.get(n, 0)+value)
    return {n: value for n, value in result.items() if value != 0}


def combine(*terms):
    result = {}
    for factor, values in terms:
        for n, value in values.items():
            result[n] = s.simplify(result.get(n, 0)+factor*value)
    return {n: value for n, value in result.items() if value != 0}


def equal_shells(left, right, label):
    for n in left.keys() | right.keys():
        zero(left.get(n, 0)-right.get(n, 0), (label, n))


def evaluate(values, x):
    return sum(value*x**n for n, value in values.items())


def physical_profiles(u, nu, cutoff, label):
    u = normalize(u)
    jets, pressures = velocity_time_jets(u, nu, 2)
    N = nonlinear(u)
    actual_a = jets[1]
    actual_ell = tangent(u, actual_a)
    # Project after forming the complete physical nonlinear interactions.
    v, a, at, n, ell = [band(U, cutoff) for U in (u, actual_a, jets[2], N, actual_ell)]
    eqv(a, [f.add(f.scale(nu, row), n[j]) for j, row in enumerate(lap(v))],
        'the actual high-band tangent keeps full low/high parent forcing')
    eqv(at, [f.add(f.scale(nu, row), ell[j]) for j, row in enumerate(lap(a))],
        'the full pressure time jet keeps the actual projected DN, not DN of the reduced fluid')
    R = {
        'M': shell_pair(v, v, 1), 'Z': shell_pair(v, v, 2),
        'L': shell_pair(v, v, 3), 'D': shell_pair(v, v, 4),
        'zeta': shell_pair(a, a, -1), 'Da': shell_pair(a, a, 1),
        'C': shell_pair(v, a), 'C2': shell_pair(v, a, 2),
        'P': combine((2, shell_pair(v, n, 1))),
        'S': combine((2, shell_pair(v, n, 2))),
        'K': combine((1, shell_pair(n, a)), (1, shell_pair(v, ell))),
        'T': combine((2, shell_pair(a, ell, -1))),
        'G': shell_pair(v, n),
    }
    equal_shells(combine((2, shell_pair(v, a, 1))),
                 combine((1, R['P']), (-2*s.Rational(nu), R['L'])), 'every filtered M rate')
    equal_shells(combine((2, shell_pair(v, a, 2))),
                 combine((1, R['S']), (-2*s.Rational(nu), R['D'])), 'every filtered Z rate')
    equal_shells(combine((2, shell_pair(a, at, -1))),
                 combine((1, R['T']), (-2*s.Rational(nu), R['Da'])), 'every filtered tangent rate')
    equal_shells(combine((1, shell_pair(a, a)), (1, shell_pair(v, at))),
                 combine((1, R['K']), (-2*s.Rational(nu), R['C2'])), 'every filtered cross rate')
    equal_shells(R['C'], combine((1, R['G']), (-s.Rational(nu), R['Z'])),
                 'filtered kinetic transfer is retained instead of setting C equal to minus nu Z')
    return R, {
        'label': label, 'nu': str(nu), 'cutoff': str(cutoff),
        'full_pressure_modes': [len(p) for p in pressures],
        'full_frequency_rank': int(s.Matrix(modes(u)).rank()),
        'high_velocity_modes': len(modes(v)), 'high_source_modes': len(modes(n)),
        'scope': 'all heat-lag moment balances follow coefficient by coefficient; actual interval and envelope calculus analytic',
    }


def projection_value(M, Z, zeta, C, nu):
    ridge = nu**2*Z**2/M
    den = zeta+ridge
    gamma = C/den
    value = M/2+8*C*C/den
    return value, gamma, den


def scalar_derivation():
    M, Z, nu = s.symbols('M Z nu', positive=True)
    zeta = s.symbols('zeta', nonnegative=True)
    C, eta = s.symbols('C eta', real=True)
    phi, gamma, den = projection_value(M, Z, zeta, C, nu)
    ridge = nu**2*Z**2/M
    zero(C*C/den-(2*eta*C-eta*eta*den)-den*(eta-gamma)**2,
         'one shared scalar optimizer gives the regularized projection')
    zero(M*den-C*C-(M*zeta-C*C)-nu**2*Z**2,
         'the projection is bounded by current M, retaining the joint Gram determinant')
    zero(s.Rational(1, 4)-nu**2*gamma**2*(Z/M)**2
         -((zeta-ridge)**2+4*ridge*(zeta-C*C/M))/(4*den**2),
         'the original viscosity and spectral band bound optimizer amplitude at null action')
    weights = [s.diff(phi, name) for name in (M, Z, C, zeta)]
    expected = [s.Rational(1, 2)+8*nu**2*gamma**2*(Z/M)**2,
                -16*nu**2*gamma**2*Z/M, 16*gamma, -8*gamma**2]
    for actual, wanted in zip(weights, expected):
        zero(actual-wanted, 'all four physical projection derivatives')
    P, S, K, T, L, D, C2, Da, P0, L0 = s.symbols('P S K T L D C2 Da P0 L0', real=True)
    nonlinear_rate = sum(a*b for a, b in zip(weights, (P, S, K, T)))
    heat_rate = sum(a*b for a, b in zip(weights, (-2*L, -2*D, -2*C2, -2*Da)))
    complete = sum(a*b for a, b in zip(weights,
                       (P-2*nu*L, S-2*nu*D, K-2*nu*C2, T-2*nu*Da)))
    zero(complete-nonlinear_rate-nu*heat_rate, 'the complete coupled-parent defect')
    zero((P0-2*nu*L0)/2+complete+nu*L0
         -(P0/2+nonlinear_rate+nu*heat_rate), 'the envelope retains the strict critical dissipation')
    E, J, kappa, Zall, Llo, k0, W = s.symbols('E J kappa Zall Llo k0 W', real=True)
    weight = s.exp(kappa*E/(2*nu))
    rate_total = W-nu*(2*k0*Zall-Llo)
    zero(s.diff(weight, E)*(-2*nu*Zall)*J+weight*rate_total
         -weight*(W-nu*(2*k0*Zall-Llo)-kappa*Zall*J),
         'the same original energy discount keeps its full signed low-frequency remainder')
    return {
        'positive_ridge': 'r=nu^2 Z_tau^2/M_tau,d=zeta_tau+r; nu>0 fixed, zero high field defined by continuity',
        'projection': 'B_tau=C_tau^2/d=max_eta(2eta C_tau-eta^2d),0<=B_tau<=M_tau',
        'optimizer_bounds': '|gamma_tau|<=1/(2nu k0); projection derivative weights bounded by5/2,4/k0,8/(nu k0),2/(nu^2k0^2)',
        'candidate': 'J_hi=M_hi/2+sup_tau>=0(M_tau/2+8B_tau), M_hi<=J_hi<=9M_hi; J_total=J_hi+k0E>=M_full',
        'original_stock': 'J_total0<=9M_full0+k0E0, before any unknown future; optional R=exp(kappa0E/(2nu))J_total uses the same original kappa0',
        'strict_heat_payment': 'J_hi(H_su,H_sa)+integral_0^s L_hi(H_r u)dr<=J_hi(u,a), at every common-heat join; the auxiliary orbit is not a future NS solution',
        'active_lag_range': '0<=tau_active<=log(17)/(2k0^2), since Phi_tau<=17M_hi exp(-2k0^2tau)/2 and max Phi>=M_hi/2; no positive lower lag or variation bound follows',
        'nonlinear_work': 'Nphi=(1/2+8nu^2gamma^2beta^2)P-16nu^2gamma^2beta S+16gamma K-8gamma^2T, beta=Z_tau/M_tau; P,S,K,T retain H_tau P_hi N(u),H_tau P_hi DN(u)[a]',
        'full_physical_price': 'F=max_active[P_hi/2+Nphi+nu partial_tau Phi]-nu(2k0Z_full-L_low)-kappa0Z_full J_total',
        'consumer': 'a finite original-data bound for integral weight F gives M_full+nu integral L_full bounded, then existing analytic495 and certified H1 continuation',
        'open': 'complete arbitrary-data signed nonlinear payment OPEN; viscosity payment alone is not regularity',
    }


def shear_heat_counter():
    A = s.symbols('A', positive=True)
    M, Z, L, D, m5 = [A*A*s.Rational(1, 2)*(1+s.Rational(1, 64**2)*16**p)
                      for p in (1, 2, 3, 4, 5)]
    nu = s.symbols('nu', positive=True)
    zeta, C = nu**2*L, -nu*Z
    phi, _, _ = projection_value(M, Z, zeta, C, nu)
    variables = s.symbols('m z q c', real=True)
    form, _, _ = projection_value(*variables, nu)
    rates = (-2*nu*L, -2*nu*D, -2*nu**3*m5, 2*nu**2*D)
    subs = dict(zip(variables, (M, Z, zeta, C)))
    raw_rate = -nu*L+sum(s.diff(form, v).subs(subs)*r for v, r in zip(variables, rates))
    require(s.simplify(raw_rate/(nu*A*A)) > 0,
            'a real multiband unforced heat flow recharges the bare projection')
    return {
        'actual_flow': 'u=(A exp(-nu t)sin y+(A/64)exp(-256nu t)sin(16y),0,0),p=0,N=0',
        'bare_stock_rate_over_nuA2': str(s.simplify(raw_rate/(nu*A*A))),
        'repair': 'the common-heat envelope prepays the entire recharge and strict L cost for every finite A,nu>0, not just this derivative',
        'scope': 'known regular exact NS family, used to test the necessary viscosity ingredient; not arbitrary-data nonlinear closure',
    }


def active_parent_counter():
    u = [f.add(harmonic((0, 1, 0)), f.scale(Q(1, 64), harmonic((0, 16, 0)))),
         harmonic((0, 0, 1)), harmonic((1, 0, 0))]
    R, meta = physical_profiles(u, Q(1), Q(1), 'multiband full3D cyclic parents')
    x = s.symbols('x', real=True)
    profile = {name: evaluate(values, x) for name, values in R.items()}
    expected = {
        'M': 3*x/2+x**256/512, 'Z': 3*x/2+x**256/32,
        'zeta': 3*x/2+x**256/2+3*s.sqrt(2)*x*x/8+s.sqrt(257)*x**257/16384,
        'C': -3*x/2-x**256/32, 'P': 0, 'S': 0,
        'K': -s.Rational(12289, 16384)*x+3*x*x/4-x**256/64+s.Rational(257, 16384)*x**257,
        'T': s.Rational(12289, 8192)*x-3*s.sqrt(2)*x*x/2+x**256/2-257*s.sqrt(257)*x**257/8192,
    }
    for name, value in expected.items():
        zero(profile[name]-value, ('the complete analytic heat profile', name))
    m, z, q = s.symbols('m z q', positive=True)
    ratio = m*z*z/(m*q+z*z)
    for variable, derivative in [
        (m, z**4/(m*q+z*z)**2),
        (z, 2*m*m*z*q/(m*q+z*z)**2),
        (q, -m*m*z*z/(m*q+z*z)**2),
    ]:
        zero(s.diff(ratio, variable)-derivative,
             'the global active-set enclosure preserves all monotonicity directions')
    zero(profile['K']+x*(1-x)*(s.Rational(3, 4)
         +sum(x**j for j in range(256))/16384+x**255/64),
         'the actual parent derivative has a strict sign at every positive finite heat lag')
    lo2, hi2, hi257 = s.Rational(1414, 1000), s.Rational(1415, 1000), s.Rational(16032, 1000)
    require(lo2*lo2 < 2 < hi2*hi2 and hi257*hi257 > 257,
            'rational square-root certificates')
    boundary = s.Rational(19, 20)
    require(boundary**255 < s.Rational(1, 100000), 'the entire far heat interval loses the stiff shell')
    mbar = s.Rational(3, 2)+s.Rational(1, 512*100000)
    zbar = s.Rational(3, 2)+s.Rational(1, 32*100000)
    low_zeta_factor = s.Rational(3, 2)+3*lo2*boundary/8
    far_upper = boundary*(mbar/2+8*mbar*zbar*zbar/(mbar*low_zeta_factor+zbar*zbar))
    require(far_upper < s.Rational(57, 10), 'all x<=19/20 lie below the active value')
    upper_zeta = 3*x/2+x**256/2+3*hi2*x*x/8+hi257*x**257/16384
    lower_zeta = 3*x/2+x**256/2+3*lo2*x*x/8
    M, Z = profile['M'], profile['Z']
    point = s.Rational(99, 100)
    point_lower = (M/2+8*M*Z*Z/(M*upper_zeta+Z*Z)).subs(x, point)
    origin_upper = (M/2+8*M*Z*Z/(M*lower_zeta+Z*Z)).subs(x, 1)
    require(point_lower > s.Rational(23, 4) and origin_upper < s.Rational(57, 10),
            'every true maximizing heat lag is interior, not a numerical argmax')
    gap = s.Rational(3, 2)*lo2*boundary-(s.Rational(12289, 8192)+s.Rational(1, 2))
    require(gap > 0 and 2+3*hi2/8+hi257/16384 < 3,
            'the complete tangent work is strictly negative throughout the active interval')
    require((s.Rational(49, 32))**2/(3*boundary/2) < 2,
            'the active denominator is bounded above without a future solution norm')
    work_lower = 8*(s.Rational(57, 200))**2*gap*boundary
    require(work_lower > s.Rational(1, 200), 'the full nonlinear active-scale work is strictly positive')
    meta.update({
        'active_set_certificate': 'every global maximizing x=exp(-2tau) lies in(19/20,1); both endpoints and the entire complement certified by rational inequalities',
        'strict_N_work_lower': '1/200', 'coarse_parent_sign': 'gamma<0,K<0,so16gammaK>0 on EVERY active heat lag',
        'actual_conclusion': 'Dplus J_hi+nuL_hi>1/200 at the actual initial state and a short reached interval, with full pressure; a zero nonlinear allowance for J_hi fails',
        'not_refuted': 'the low-energy-augmented or energy-discounted reserve, a finite full-datum allowance or regularity; J_hi itself need not increase in this fixture',
        'certificate_numbers': {'far_upper': str(far_upper), 'point_lower_exceeds23over4': True,
                                'origin_upper': str(origin_upper), 'work_lower': str(work_lower)},
    })
    return meta


def growing_deformation_branch():
    u = scale(512, [harmonic((0, 0, 1)),
                   f.add(harmonic((3, 0, 0)), harmonic((0, 0, 1))),
                   f.add(harmonic((0, 4, 0)), f.scale(-1, harmonic((3, 4, 0))))])
    R, meta = physical_profiles(u, Q(1), Q(1), 'accepted invariant odd growing parents')
    T0 = evaluate(R['T'], 1)
    C0 = evaluate(R['C'], 1)
    require(enclosure(T0)[0] > 0 and C0 != 0,
            'the new projection gives genuine negative weight to the accepted positive tangent work')
    meta.update({'negative_tangent_credit': '-8gamma^2 T0<0 at heat lag0',
                 'scope': 'new candidate branch test on the existing actual full3D datum; no numerical maximizer or complete history payment asserted'})
    return meta


def actual_high_birth():
    u = seed(Q(1))
    R, meta = physical_profiles(u, Q(1), Q(6, 5), 'actual empty-high-band parent generation')
    require(not R['M'] and meta['high_source_modes'] == 12,
            'a zero high state has a nonzero internally generated physical source')
    full_N = nonlinear(normalize(u))
    MN = moment(full_N, 1)
    zero(MN-3*s.sqrt(2)/4, 'the exact first generated high critical resource')
    require({sum(j*j for j in k) for k in modes(full_N)} == {2},
            'the first generated source lies on one shell, not all later motion')
    zero(evaluate(R['K'], s.Rational(1, 2))-s.Rational(3, 16),
         'the original low parents supply real positive high parent work')
    t, E = s.symbols('t E', positive=True)
    radius = s.sqrt(2)
    phi, _, _ = projection_value(t*t*radius*E, t*t*2*E, E/radius, t*E, 1)
    zero(s.limit((t*t*radius*E/2+phi)/(t*t), t, 0)-9*radius*E,
         'the actual birth law is squeezed by the zero-lag branch and nine-times-M bound')
    meta.update({
        'actual_birth': 'P_hi u(t)=tN(u0)+O(t^2); J_hi(t)=27sqrt2*t^2/4+O(t^3) at A=nu=1',
        'all_amplitudes': 'the leading J_hi coefficient is27sqrt2*A^4/4 at every finite A,nu>0; viscosity affects higher orders',
        'physical_meaning': 'full low parents generate high motion; N(P_hi u0)=0 would erase the actual internal source',
        'original_bank': 'J_total0=k0E0>0 retains the original low fluid; no fresh high-band allowance or external force is inserted',
        'scope': 'coefficients exact, actual local expansion and envelope squeeze analytic; no future shell restriction',
    })
    return meta


def coarse_parent_price():
    delta, r = s.symbols('delta r', positive=True)
    c1sq = 4*s.pi/(2*s.pi)**3*s.integrate(r**4*s.exp(-4*delta*r*r), (r, 0, s.oo))
    c3sq = 16*s.pi/(2*s.pi)**3*s.integrate(r**8*s.exp(-4*delta*r*r), (r, 0, s.oo))
    zero(c1sq-3/(512*s.pi**s.Rational(3, 2)*delta**s.Rational(5, 2)),
         'the exact original coarse heat-gradient price')
    zero(c3sq-105/(8192*s.pi**s.Rational(3, 2)*delta**s.Rational(9, 2)),
         'the exact heat-lag derivative price')
    cutoff = s.symbols('cutoff', positive=True)
    low = 4*s.pi/(2*s.pi)**3*s.integrate(r**4, (r, 0, cutoff))
    zero(low-cutoff**5/(10*s.pi**2), 'zero-lag high work is paid by the fixed low complement')
    t, q = s.symbols('t q', real=True)
    gamma, tau, weight = [s.Function(name)(t) for name in ('gamma', 'tau', 'weight')]
    G = s.Function('G')(t, tau)
    # Differentiate the first argument while holding the heat lag fixed.
    partial_t = s.Subs(s.diff(s.Function('G')(q, tau), q), q, t)
    zero(s.diff(weight*gamma*G, t)-weight*gamma*partial_t
         -(s.diff(weight*gamma, t)*G
           +weight*gamma*s.diff(tau, t)*s.diff(G, tau)),
         'the full moving-control integration by parts retains both debts')
    return {
        'actual_primitive': 'G_tau=<H_tauP_hi u,H_tauP_hi N(u)>,K_tau=D G_tau[u_t]=d_tG_tau at fixed tau',
        'all_prefix_fixed_lag': '|integral_0^S K_delta|<=2C1(delta)E0^(3/2), every actual same-datum prefix, arbitrary amplitudes and parents',
        'R3_constants': 'C1=sqrt6/(32pi^(3/4))*delta^(-5/4),C3=sqrt210/(128pi^(3/4))*delta^(-9/4)',
        'periodic_constants': 'C1^2=sum |k|^2exp(-4delta|k|^2),C3^2=4sum |k|^6exp(-4delta|k|^2), finite original domain constants',
        'controlled_history_price': 'AC gamma,tau>=delta,|gamma|<=Gamma,TVgamma<=Vg,TVtau<=Vt imply |integral gamma K_tau|<=E0^(3/2)[C1(2Gamma+Vg)+C3GammaVt]',
        'discounted_price': '|integral weight gamma K_tau|<=W0E0^(3/2)[C1(3Gamma+Vg)+C3GammaVt], original energy weight W0; multiply16 for the candidate term',
        'zero_lag_refinement': 'G_0,hi=-G_0,low, so |integral K_0,hi|<=2C_low E0^(3/2); R3 C_low=k0^(5/2)/(sqrt10*pi)',
        'uniform_energy_history': '|integral_0^S G_tau|<=E0/2 for every FIXED tau>=0, including the zero-lag high interface; this is signed, not a positive-variation bound',
        'unpaid_control_obligation': 'active maximizing lags and weights have not been shown AC, finite-original-TV or bounded away from zero lag; jumps, fine scales and the remaining P/S/T work stay OPEN',
        'trust': 'kernel constants and chain rule exact; functional bounds, energy and all-prefix implications analytic, not a new Lean theorem',
    }


def scaling_checks():
    M, Z, zeta, nu, lam = s.symbols('M Z zeta nu lam', positive=True)
    C = s.symbols('C', real=True)
    phi, gamma, _ = projection_value(M, Z, zeta, C, nu)
    r3phi, r3gamma, _ = projection_value(M, lam*Z, lam**2*zeta, lam*C, nu)
    torusphi, torusgamma, _ = projection_value(
        lam**3*M, lam**4*Z, lam**5*zeta, lam**4*C, nu)
    zero(r3phi-phi, 'the whole-space projection has the critical NS concentration scaling')
    zero(r3gamma-gamma/lam, 'whole-space parent weights scale with their actual primitive')
    zero(torusphi-lam**3*phi, 'normalized fixed-period dilation is not whole-space concentration')
    zero(torusgamma-gamma/lam, 'periodic parent weight scaling')
    original = normalize(seed(Q(1)))
    def dilate(field, factor):
        return [{tuple(2*j for j in k): factor*value for k, value in row.items()}
                for row in field]
    doubled = dilate(original, 2)
    N = nonlinear(original)
    N2 = nonlinear(doubled)
    eqv(N2, dilate(N, 8), 'fixed-period doubling retains the complete physical NS nonlinearity')
    a = [f.add(row, N[j]) for j, row in enumerate(lap(original))]
    a2 = [f.add(row, N2[j]) for j, row in enumerate(lap(doubled))]
    eqv(a2, dilate(a, 8), 'the doubled datum has the actual NS time tangent')
    eqv(tangent(doubled, a2), dilate(tangent(original, a), 32),
        'internally generated parent acceleration is retained on the doubled NS subspace')
    return {
        'R3': 'u_lambda=lambda u(lambda x,lambda^2t),k0_lambda=lambda k0,tau_lambda=tau/lambda^2 give J_total invariant,gamma_lambda=gamma/lambda; coarse price scales consistently',
        'fixed_period': 'u=2v(2x,4t) retains N and DN exactly and contains full periodic NS; J_total scales by8 rather than producing a strict reduction',
        'averaged_filter': 'the heat and kinetic component bounds alone do not exclude averaged blowup; the complete physical N/DN history price is still required',
    }


def main():
    print(json.dumps({
        'candidate': scalar_derivation(), 'actual_heat_recharge': shear_heat_counter(),
        'active_parent_counter': active_parent_counter(),
        'existing_growing_deformation': growing_deformation_branch(),
        'actual_high_birth': actual_high_birth(), 'coarse_parent_history_price': coarse_parent_price(),
        'concentration_and_dilation': scaling_checks(),
        'status': 'exact checks passed; viscosity and fixed coarse-parent prices analytic; full arbitrary-data nonlinear history payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
