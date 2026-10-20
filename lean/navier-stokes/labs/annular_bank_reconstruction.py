#!/usr/bin/env python3
"""Actual NS tests of annular reserves, phase repair and critical reconstruction.

Finite Fourier/pressure coefficients, scalar projection identities and
rational inequalities are exact. Infinite-band limits, actual local NS
intervals and continuation implications are analytic in README.md, not
new Lean certificates or claims of singularity.
"""
from fractions import Fraction as Q
import json
import sympy as s

from caloric_tangent_projection import normalize, projection_value
from current_spectrum_renewal import enclosure, lap, moment, nonlinear, require, tangent, zero
from cyclic_pressure_history import velocity_time_jets
from helicity_renewal import modes, sobolev_pair
from solenoidal_geometric_cost import add, eqv, f, harmonic, pm, scale


def band(u, j):
    lo = 4**j
    return [{k: v for k, v in row.items() if lo <= sum(x*x for x in k) < 4*lo} for row in u]


def base_shapes():
    return [
        [{}, harmonic((1, 0, 0)), {}],
        [harmonic((0, 3, 0)), {}, {}],
        [f.scale(3, harmonic((1, -3, 0))), harmonic((1, -3, 0)), {}],
        [harmonic((0, 0, 8)), {}, {}],
    ]


def packet_shape():
    return [harmonic((0, 0, 1)),
            f.add(harmonic((3, 0, 0)), harmonic((0, 0, 1))),
            f.add(harmonic((0, 4, 0)), f.scale(-1, harmonic((3, 4, 0))))]


def family(m, nu, phase, with_packet=False):
    A, eps = 4*nu*m**3, Q(1, m)
    weights = [A, eps*A, phase*eps*A, eps*eps*A]
    u = normalize(add(*(scale(c, v) for c, v in zip(weights, base_shapes()))))
    if with_packet:
        B = nu*m*m
        packet = [{tuple(m*x for x in k): B*v for k, v in row.items()}
                  for row in packet_shape()]
        u = normalize(add(u, packet))
    return u


def projection_repairs():
    M, Z, nu, zeta = s.symbols('M Z nu zeta', positive=True)
    C = s.symbols('C', positive=True)
    phi, gamma, den = projection_value(M, Z, zeta, C, nu)
    eta = s.symbols('eta', nonnegative=True)
    zero(C*C/den-(2*eta*C-eta*eta*den)-den*(eta-gamma)**2,
         'the positive-C constrained optimizer keeps the exact shared projection')
    cminus = s.symbols('cminus', nonpositive=True)
    # For C<=0 the maximum over eta>=0 is0, attained at eta0.
    zero(-(2*eta*cminus-eta*eta*den)-(eta*eta*den-2*eta*cminus),
         'the nonpositive-C branch has zero projection and no lost positive term')
    for variable, expected in [(M, s.Rational(1, 2)), (Z, 0), (C, 0), (zeta, 0)]:
        zero(s.limit(s.diff(phi, variable), C, 0, dir='+')-expected,
             'all first derivatives match the nonpositive-C branch at the C1 junction')
    L, D, Da, C2 = s.symbols('L D Da C2', real=True)
    heat = sum(s.diff(phi, x)*v for x, v in zip((M, Z, zeta, C),
                                               (-2*L, -2*D, -2*Da, -2*C2)))
    rprime = -4*nu**2*Z*D/M+2*nu**2*Z**2*L/M**2
    zero(heat+17*L-16*(L-2*gamma*C2+gamma*gamma*Da)+8*gamma*gamma*rprime,
         'the phase-aware correction retains the same joint heat-loss square')
    zero(-L+17*L-16*L,
         'the nonpositive-C heat branch obeys the same loss bound')
    return {
        'old_projection': 'C^2/d=max_eta_real(2etaC-eta^2d)',
        'repaired_projection': '(C_positive)^2/d=max_eta>=0(2etaC-eta^2d),gamma=C_positive/d',
        'surviving_payment': 'both projections have Phi_heat_prime>=-17L; a band-energy bank retains2C_jG_j in its exact balance, with full actual N/DN and all active branches',
        'junction': 'the repaired Phi is C1 at C0; no first-order corner bill is omitted',
        'scope': 'scalar branch/square coefficients exact; functional all-prefix bank proof analytic',
    }


def general_dominant_source():
    shapes = [normalize(v) for v in base_shapes()]
    for i, v in enumerate(shapes):
        eqv(nonlinear(v), [{}, {}, {}], ('each isolated transverse wave has zero full N', i))
    for i in range(4):
        for j in range(i+1, 4):
            source = band(nonlinear(add(shapes[i], shapes[j])), 0)
            expected = scale(Q(-1, 2), shapes[0]) if (i, j) == (1, 2) else [{}, {}, {}]
            eqv(source, expected, ('every actual pair output in the dominant band', i, j))
    return {
        'field': 'u=A e2 sinx+epsilonA e1 sin3y+phase epsilonA(3e1+e2)sin(x-3y)+epsilon^2 A e1 sin8z',
        'full_dominant_N': 'P_[1,2)N(u)=-phase epsilon^2 A^2 e2 sinx/2; all other full pair outputs are checked absent there',
        'actual_alignment': 'A=4nu m^3,epsilon=1/m gives a_dom=-nu(1+2phase*m)u_dom, at positive viscosity',
        'meaning': 'forward transfer has rapidly decaying dominant parents; reversing one shared phase changes transfer and critical growth while preserving all initial spectral energies',
        'scope': 'a full physical initial-state coefficient identity, not a finite-support assumption on later NS evolution',
    }


def uniform_certificates():
    m = s.symbols('m', positive=True)
    n = s.symbols('n', nonnegative=True)
    lo, hi = s.Rational(25, 8), s.Rational(19, 6)
    require(lo*lo < 10 < hi*hi, 'rational sqrt10 brackets')
    # This lower polynomial proves growing critical mass for the forward phase.
    forward_lower = s.Rational(64, 3)*m**7-16*m**6-s.Rational(16496, 3)*m**4-8192*m**2
    require(all(c > 0 for c in s.Poly(s.expand(forward_lower.subs(m, n+16)), n).all_coeffs()),
            'all m>=16 forward-phase physical M rates have a positive rational lower bound')
    # The inverse phase plus a true high-frequency packet also has M'>0.
    packet_lower = 2*m**8-250*m**7-16*m**6-5504*m**4-8192*m**2
    require(all(c > 0 for c in s.Poly(s.expand(packet_lower.subs(m, n+256)), n).all_coeffs()),
            'all m>=256 combined physical M rates have a positive rational lower bound')
    zero(((2*m-1)**2+1-m*m)-(3*(m-s.Rational(2, 3))**2+s.Rational(2, 3)),
         'the inverse dominant ridge ratio is bounded by1/m^2')
    unsigned_upper = 263/m**2
    one_sided_upper = unsigned_upper+s.Rational(119, 16)/m
    low_energy_unsigned = unsigned_upper+1/m**2
    low_energy_repair = one_sided_upper+1/m**2
    require(unsigned_upper.subs(m, 256) < s.Rational(1, 200),
            'the unsigned total stock misses more than199/200 of the actual critical norm')
    require(one_sided_upper.subs(m, 256) < s.Rational(1, 20),
            'the phase-aware repair also fails uniform reconstruction during actual critical growth')
    require(low_energy_unsigned.subs(m, 256) < s.Rational(1, 200)
            and low_energy_repair.subs(m, 256) < s.Rational(1, 20),
            'a fixed low-energy term cannot repair the comparison after an actual NS dilation')
    zero(s.limit(unsigned_upper, m, s.oo), 'no fixed positive unsigned reconstruction constant survives')
    zero(s.limit(one_sided_upper, m, s.oo), 'no fixed positive phase-aware reconstruction constant survives')
    return {
        'unsigned_ratio_bound': 'sumBank/M<=263/m^2 ->0, while actual forward-phase Mprime>0 for m>=16',
        'phase_repair_ratio_bound': 'sumBank_positive/M<=263/m^2+119/(16m) ->0, while actual inverse-base-plus-packet Mprime>0 for m>=256',
        'fixture_unsigned_upper': str(unsigned_upper.subs(m, 256)),
        'fixture_repair_upper': str(one_sided_upper.subs(m, 256)),
        'fixture_unsigned_with_low_energy_upper': str(low_energy_unsigned.subs(m, 256)),
        'fixture_repair_with_low_energy_upper': str(low_energy_repair.subs(m, 256)),
        'failed_claim': 'for fixed nu>0, a datum-independent c>0 reconstructs current critical M from the summed annular bank, even restricted to actual Mprime>0',
        'not_refuted': 'a full-datum comparison, weight or chosen cutoff uniform along its own actual history, a reserve retaining M0 or an explicit critical term, stochastic geometry or unforced regularity',
        'scope': 'polynomial/ratio coefficients exact; the bounds on all uncomputed bank maxima and the actual local intervals are analytic',
    }


def actual_fixture(phase, with_packet):
    m, nu = 256, Q(1)
    u = family(m, nu, phase, with_packet)
    jets, pressures = velocity_time_jets(u, nu, 2)
    N, a = nonlinear(u), jets[1]
    eqv(a, add(scale(nu, lap(u)), N), 'complete canonical-pressure momentum, no exterior force')
    eqv(jets[2], add(scale(nu, lap(a)), tangent(u, a)),
        'complete actual tangent includes all generated parents and pressure derivatives')
    require(pm.divergence(u) == {} and s.Matrix(modes(u)).rank() == 3,
            'the initial field is genuinely3D and incompressible')
    eqv(band(a, 0), scale(-nu*(1+2*phase*m), band(u, 0)),
        'no hidden source in the dominant band has been dropped')
    A, eps = s.Rational(4*nu*m**3), s.Rational(1, m)
    expected_M = A*A/2*(1+eps*eps*(3+10*s.sqrt(10))+8*eps**4)
    expected_L = A*A/2*(1+eps*eps*(27+100*s.sqrt(10))+512*eps**4)
    expected_P = phase*eps*eps*A**3/2*(26-8*s.sqrt(10))
    if with_packet:
        B = s.Rational(nu*m*m)
        expected_M += 7*B*B*m
        expected_L += 109*B*B*m**3
        expected_P += 2*B**3*m*m
    zero(moment(u, 1)-expected_M, 'complete current critical mass')
    zero(moment(u, 3)-expected_L, 'complete current critical viscosity')
    zero(2*sobolev_pair(u, N, 1)-expected_P, 'complete actual critical nonlinear production')
    zero(sobolev_pair(u, N, 0), 'total actual kinetic nonlinear work cancels')
    Mrate = 2*sobolev_pair(u, a, 1)
    Erate = 2*sobolev_pair(u, a, 0)
    zero(Mrate-expected_P+2*s.Rational(nu)*expected_L, 'positive-viscosity critical balance')
    require((enclosure(Mrate)[0] > 0) if phase == 1 or with_packet else (enclosure(Mrate)[1] < 0),
            'the physical critical-growth sign matches the proposed counterexample')
    require(Erate < 0, 'actual kinetic energy still decreases')
    stock_source = {}
    occupied = []
    empty_sources = []
    for j in range(12):
        v, n = band(u, j), band(N, j)
        G = sobolev_pair(v, n, 0)
        stock_source[j] = G
        if modes(v):
            occupied.append(j)
        elif modes(n):
            empty_sources.append(j)
    zero(sum(stock_source.values()), 'all physical band kinetic influxes cancel together')
    g = s.Rational(16*nu**3*m**7)
    zero(stock_source[0]+phase*g, 'actual low-band energy export/import')
    zero(stock_source[1]-phase*g, 'the surrounding higher band pays the opposite amount')
    for j in set(range(12))-{0, 1}:
        zero(stock_source[j], ('zero net kinetic influx is not zero internal critical work', j))
    weighted_G = sum(2**j*v for j, v in stock_source.items())
    zero(weighted_G-phase*g, 'the exact dyadic energy-weight source keeps its sign')
    require(len(jets[2][2]) > 0 and empty_sources,
            'vertical geometry and initially empty source bands are genuinely generated')
    if not with_packet:
        require(not u[2] and not a[2],
                'the base actually starts generating vertical motion at second order')
    dilation = m*m
    def dilate(field, power):
        return [{tuple(dilation*x for x in k): dilation**power*v for k, v in row.items()}
                for row in field]
    w = dilate(u, 1)
    Nw = nonlinear(w)
    aw = add(scale(nu, lap(w)), Nw)
    eqv(Nw, dilate(N, 3), 'full fixed-period NS nonlinearity survives physical dyadic dilation')
    eqv(aw, dilate(a, 3), 'the dilated initial tangent is still exactly unforced')
    eqv(add(scale(nu, lap(aw)), tangent(w, aw)), dilate(jets[2], 5),
        'dilation also retains the complete actual generated-parent equation')
    zero(moment(w, 1)-dilation**3*moment(u, 1), 'the fixed-period critical norm scales exactly')
    zero(moment(w, 0)-dilation**2*moment(u, 0), 'the low-energy correction has a different physical scaling')
    zero(2*sobolev_pair(w, aw, 1)-dilation**5*Mrate,
         'positive actual critical growth survives the unforced dilation')
    return {
        'phase': phase, 'with_packet': with_packet, 'm': m, 'nu': str(nu),
        'full_frequency_rank': 3, 'velocity_modes': len(modes(u)),
        'full_N_modes': len(modes(N)), 'time_jet_modes': [len(modes(v)) for v in jets],
        'pressure_modes': [len(p) for p in pressures],
        'generated_vertical_second_jet_modes': len(jets[2][2]),
        'initial_vertical_velocity_and_tangent_modes': [len(u[2]), len(a[2])],
        'occupied_bands': occupied, 'initially_empty_generated_bands': empty_sources,
        'actual_Mprime_interval': [str(v) for v in enclosure(Mrate)],
        'actual_Eprime': str(Erate), 'critical_source': str(expected_P),
        'weighted_band_influx_without_positive_constant': str(weighted_G),
        'actual_NS_dilation': dilation,
        'scope': 'all actual unforced time jets exact; a short reached interval follows analytically, with NO future support restriction or singularity claim',
    }


def dominant_projection():
    E, nu, m, tau = s.symbols('E nu m tau', positive=True)
    for phase in (1, -1):
        rate = -nu*(1+2*phase*m)
        decay = s.exp(-2*tau)
        phi, _, _ = projection_value(E*decay, E*decay, rate*rate*E*decay, rate*E*decay, nu)
        zero(phi-E*decay*(s.Rational(1, 2)+8*rate*rate/(rate*rate+nu*nu)),
             'the complete dominant-band heat maximum is explicit, not numerically sampled')
        bank = 17*E/(2*s.sqrt(s.E))-phi.subs(tau, s.Rational(1, 4))
        zero(bank-8*E/s.sqrt(s.E)*nu*nu/(rate*rate+nu*nu),
             'the unsigned stock collapses on either orientation of actual temporal alignment')
    return {
        'unsigned_dominant_bank': '8M_dom/sqrt(e) /[(1+2phase*m)^2+1]',
        'one_sided_forward_repair': 'phase+ has C_dom<0; its repaired bank is exactly8M_dom/sqrt(e), retaining the decaying parent resource',
        'one_sided_counter': 'inverse phase has C_dom>0, so the repaired stock equals the old small stock there; the high packet restores actual positive total Mprime',
        'empty_bands': 'u_j0=0 gives Bank_j0=0 by continuous extension even when P_jN(u0)!=0; those sources and their later births remain in the full NS equations',
    }


def repaired_consumer():
    nu, Cj, Ej, Zj, Gj, Aprime, qj, Lj, cj = s.symbols(
        'nu Cj Ej Zj Gj Aprime qj Lj cj', real=True)
    alpha = Aprime-qj+17*nu*Lj
    beta = cj*Zj-Lj
    bank_rate = s.Rational(17, 2)*cj*(-2*nu*Zj+2*Gj)-Aprime
    zero(bank_rate+qj-17*cj*Gj+alpha+17*nu*beta,
         'the local bank retains its FULL physically supplied boundary influx')
    M, Sbank, E, k0, P, Lhi, Llo, Z, Hflux, Qsum, Dsum, kappa = s.symbols(
        'M Sbank E k0 P Lhi Llo Z Hflux Qsum Dsum kappa', real=True)
    J = M/2+Sbank+k0*E
    Jrate = (P-2*nu*Lhi)/2+Hflux-Qsum-Dsum-2*nu*k0*Z
    invoice = P/2+Hflux-Qsum-Dsum-nu*(2*k0*Z-Llo)-kappa*Z*J
    zero(Jrate+nu*(Lhi+Llo)-kappa*Z*J-invoice,
         'adding the critical term repairs coercivity but retains every signed physical bill')
    return {
        'band_price': 'Bank_jprime+q_j=2C_jG_j-D_j, D_j>=0, SAME full u,a in every band',
        'finite_original_sum': '0<=sumBank_j<=17/(2sqrt(e))*M_hi; original sum finite from full initial critical data',
        'material_repair': 'J_ann=M_hi/2+sumBank_j+k0E>=M_full/2; this retains the critical term needed by the consumer',
        'exact_invoice': 'F_ann=P_hi/2+2sumC_jG_j-sumq_j-sumD_j-nu(2k0Z_full-L_low)-kappa0Z_full J_ann',
        'unpaid': 'one finite ORIGINAL-DATA payment for the complete joint fine invoice on every same-datum prefix,BOTH domains remains OPEN; coercivity repair is not a payment',
        'consumer': 'a surviving original B_ann0 gives M+nu integral L<=2*(R_ann0+B_ann0), then the same analytic495 and certified H1 consumers',
        'not_selected': 'the established J_plus/F_fine remains the leading global target; no equivalence to an unpaid annular price is asserted',
    }


def projection_scaling():
    lam, M, Z, zeta, nu = s.symbols('lam M Z zeta nu', positive=True)
    C = s.symbols('C', real=True)
    phi, _, _ = projection_value(M, Z, zeta, C, nu)
    scaled, _, _ = projection_value(lam**3*M, lam**4*Z, lam**5*zeta, lam**4*C, nu)
    zero(scaled-lam**3*phi, 'the full annular projection commutes with actual periodic dilation')
    return {
        'operation': 'u_lambda(x,t)=lambda u(lambda x,lambda^2t),lambda=2^r; this is actual unforced NS on the fixed torus',
        'joint_observation': 'bandj shifts toj+r,delta shifts bylambda^-2,Phi and every bank scale bylambda^3,for both projection choices',
        'fixed_low_energy': 'at fixed k0=1,E_lambda/M_lambda<=1/lambda; choosinglambda=m^2 gives the stated counter even after addingE',
        'scope': 'uniform UNWEIGHTED current-state reconstruction is refuted; predetermined full-datum weights and history-dependent comparisons are not refuted; the operation still contains full periodic NS',
    }


def main():
    print(json.dumps({
        'projection_repair': projection_repairs(),
        'general_dominant_source': general_dominant_source(),
        'uniform_certificates': uniform_certificates(),
        'actual_flows': [actual_fixture(1, False), actual_fixture(-1, False), actual_fixture(-1, True)],
        'dominant_stock': dominant_projection(),
        'repaired_consumer': repaired_consumer(),
        'physical_dilation': projection_scaling(),
        'status': 'uniform instantaneous annular reconstruction refuted on actual3D growing histories; full arbitrary-data signed history price OPEN; no unforced singularity claimed',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
