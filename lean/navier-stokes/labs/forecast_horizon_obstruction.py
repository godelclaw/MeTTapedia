"""Exact coefficients for a long-horizon forecast obstruction.

The reached-state argument and amplitude-uniform initial-layer estimate
are analytic in README.md. These finite identities do not certify that
PDE transfer, a particular carrier size, or an integrated history failure.
The bounded-age replacement includes its continuous renewal fee. Its
pointwise price is refuted by the later concentrated-history construction;
an integrated original-data allowance remains open.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, grad_square, mean, mixed, scaled
from current_spectrum_renewal import nonlinear
from cyclic_pressure_history import velocity_time_jets
from forecast_diffusion_overlap import parents
from joint_direction_pressure_defect import harmonic
from pressure_forecast_payment import require, zero


def equal_fields(a, b, label):
    for x, y in zip(a, b):
        f.equal(x, y, label)


def two_carriers():
    one = {f.ORIGIN: f.QQ_I.one}
    c = harmonic((0, 0, 1), 'cos')
    F, G = f.add(one, c), f.add(one, f.scale(-1, c))
    V1 = [f.mul(F, harmonic((0, 1, 0), 'cos')), F, {}]
    V2 = [G, f.mul(G, harmonic((1, 0, 0), 'cos')), {}]
    w1, w2 = normalize(nonlinear(V1)), normalize(nonlinear(V2))
    for V in (V1, V2):
        f.equal(f.trace(f.jac(V)), {}, 'each horizontal envelope is solenoidal')
        f.equal(f.tensor_pressure(f.tensor(V, V)), {}, 'each self source has zero pressure')
    equal_fields(add(w1, w2), parents(2), 'the complete slow child is the overlap field U2')
    raw_cross = scaled(-1, add([f.adv(V1, a) for a in V2],
                               [f.adv(V2, a) for a in V1]))
    require(not raw_cross[2] and any(raw_cross), 'the limiting cross source is horizontal and nonzero')
    rows = []
    for n in (2, 3, 4):
        N = n**4
        U = scaled(n, add([f.mul(harmonic((0, 0, N), 'cos'), a) for a in V1],
                          scaled(2, [f.mul(harmonic((0, 0, 2*N), 'cos'), a) for a in V2])))
        f.equal(f.trace(f.jac(U)), {}, 'each original physical datum is exactly solenoidal')
        E0, Z0 = mean(f.dot(U, U)), grad_square(U)
        zero(E0-s.Rational(45, 8)*n**2, 'both original carrier energies are retained')
        zero(Z0-s.Rational(153, 8)*n**10-s.Rational(15, 4)*n**2,
             'every original fast and envelope derivative is retained')
        source = normalize(nonlinear(U))
        low = [{k: a for k, a in row.items() if abs(k[2]) <= 2} for row in source]
        equal_fields(low, add(scaled(Q(n*n, 2), w1), scaled(2*n*n, w2)),
                     'all slow physical source outputs agree with both mean channels')
        require(source[2], 'finite-carrier pressure generates vertical motion; it is not discarded')
        rows.append({'n': n, 'N': N, 'E0': str(E0), 'Z0': str(Z0),
                     'vertical_source_modes': len(source[2])})
    return rows


def layer_coefficients():
    q, eps = s.symbols('q eps', positive=True)
    # q=exp(-fast_time), nu=1. Each tuple is (coefficient, phase frequency, source).
    channels = [(eps**2*(1-q**2)/4, 0, eps**2*q**2/2),
                (eps**2*(1-q**8)/4, 0, 2*eps**2*q**8),
                (eps**2*(q**2-q**4)/4, 2, eps**2*q**2/2),
                (eps**2*(q**8-q**16)/4, 4, 2*eps**2*q**8),
                (eps**2*(q-q**5)/4, 1, eps**2*q**5),
                (eps**2*(q**5-q**9)/4, 3, eps**2*q**5)]
    for coefficient, frequency, source in channels:
        zero(-q*s.diff(coefficient, q)+frequency**2*coefficient-source,
             'every mean, sum and difference channel solves its full leading equation')
        zero(coefficient.subs(q, 1), 'every layer channel starts from zero')
    return {'channels': 6, 'released_mean': 'epsilon^2 U2/4',
            'limiting_layer_vertical_component': '0, by the displayed sources',
            'physical_vertical_feedback': 'nonzero and retained in P_N and the analytic residual'}


def heat_profiles():
    q, c = s.symbols('q c', real=True)
    F = 3*q/2+2*q**2*c+q**5*(2*c*c-1)/2
    G = F.subs(c, -c)

    def average(p):
        return s.factor(sum(a*s.binomial(j, j//2)/2**j
                            for (j,), a in s.Poly(s.expand(p), c).terms() if j % 2 == 0))

    h1, h2 = s.diff(F, c)*G, F*s.diff(G, c)
    QQ = average((1-c*c)*(h1*h1+h2*h2))/4
    GG = 2*QQ+average((-c*h1+(1-c*c)*s.diff(h1, c))**2
                       +(-c*h2+(1-c*c)*s.diff(h2, c))**2)/4
    Qheat = -q*s.diff(QQ, q)
    TT = -(Qheat+2*GG)/4
    Pal = 9*q*q/4+8*q**4+25*q**10/8
    raw = s.expand(-2*Pal+2*16**2*Qheat)
    bill = s.expand(-Pal+2*16**2*(Qheat+GG))
    zero(raw.subs(q, 1)-s.Rational(277, 4), 'the complete normalized forecast rate is positive')
    zero(bill.subs(q, 1)-s.Rational(13077, 8), 'the complete normalized pointwise price is positive')

    # Rational heat slices replay the profile integrals through full physical Fourier fields.
    for q0 in (s.Integer(1), s.Rational(999, 1000)):
        U = [{k: a*f.QQ_I(Q(q0)**sum(j*j for j in k)) for k, a in row.items()}
             for row in parents(2)]
        B, omega = f.jac(U), f.curl(U)
        sigma = f.matvec(B, omega)
        P = f.hess(f.tensor_pressure(f.tensor(U, U)))
        zero(mean(f.dot(sigma, sigma))-QQ.subs(q, q0), 'independent full stretching square')
        zero(grad_square(sigma)-GG.subs(q, q0), 'independent full stretching gradients')
        zero(mean(f.dot(sigma, mixed(B, omega)))-TT.subs(q, q0), 'independent complete mixed work')
        zero(grad_square(omega)-Pal.subs(q, q0), 'independent full palinstrophy')
        zero(mean(f.dot(omega, sigma)), 'the common translation kills cubic stretching')
        zero(mean(f.dot(sigma, f.matvec(P, omega))), 'the same translation kills quintic pressure work')

    x = s.symbols('x', real=True)

    def interval_lower(p):
        pp = s.Poly(s.expand(p.subs(q, 1-x)), x)
        return pp.nth(0)-sum(abs(pp.nth(j))*s.Rational(1, 1000)**j
                            for j in range(1, pp.degree()+1))

    raw_lower, bill_lower = interval_lower(raw), interval_lower(bill)
    require(raw_lower > 58 and bill_lower > 1619,
            'strict polynomial margins hold throughout 999/1000<=q<=1')
    return {k: str(s.factor(v)) for k, v in dict(Q=QQ, Gsigma=GG, Qheat=Qheat,
        raw_limit_at_q1=raw.subs(q, 1), price_limit_at_q1=bill.subs(q, 1),
        raw_interval_lower=raw_lower, price_interval_lower=bill_lower).items()}


def original_credit():
    n, z, r = s.symbols('n z r', positive=True)
    alpha = 1/(4*n**6)
    Z0 = s.Rational(153, 8)*n**10+s.Rational(15, 4)*n**2
    kappa = 2**36*Z0
    zero(kappa*alpha**2-2**32*(s.Rational(153, 8)/n**2+s.Rational(15, 4)/n**10),
         'the complete original energy credit is retained before taking the limit')
    zero(s.limit(kappa*alpha**2*z*r, n, s.oo),
         'this original credit vanishes in the normalized weak-descendant bill')
    theta = 1/Z0**2
    zero(s.limit(theta*alpha, n, s.oo), 'bounded original prediction age removes this long-horizon regime')
    return {'N': 'n^4', 'epsilon': 'n^-3', 'alpha': '1/(4n^6)',
            'original_H': '16/alpha=64n^6, fixed before evolution',
            'original_kappa_times_alpha_squared': str(s.expand(kappa*alpha**2)),
            'nu': '1, fixed; H varies', 'both_nu_and_H_fixed_claimed': False,
            'normalized_bounded_age_price_limit': '-Pal(exp(s Delta)U2)<0',
            'scope': 'exact parameter identities; the reached-state convergence is analytic'}


def full_forecast_fixture():
    a, ell = Q(1, 16), Q(16)
    age = ell/a
    U = scaled(a, parents(2))
    jets, p = velocity_time_jets(U, Q(1), 1)
    B, omega = f.jac(U), f.curl(U)
    wt = f.curl(jets[1])
    sigma = f.matvec(B, omega)
    st = add(f.matvec(f.jac(jets[1]), omega), f.matvec(B, wt))
    psi, chi = add(omega, scaled(age, sigma)), scaled(age, sigma)
    psit = add(wt, scaled(-1, sigma), scaled(age, st))
    chit = add(scaled(-1, sigma), scaled(age, st))
    rate = 2*mean(f.add(f.dot(psi, psit), f.dot(chi, chit)))
    D, QQ = grad_square(psi)+grad_square(chi), mean(f.dot(sigma, sigma))
    Y = add(psi, chi)
    pressure = -2*s.Rational(age)*mean(f.dot(Y, f.matvec(f.hess(p[0]), omega)))
    viscous = -4*s.Rational(age)*mean(f.dot(Y, mixed(B, omega)))
    zero(rate+2*D+2*s.Rational(age)*QQ-pressure-viscous, 'complete decreasing-clock NS forecast derivative')
    zero(rate/s.Rational(a)**2-s.Rational(277, 4)+s.Rational(308, 9)*s.Rational(a),
         'both physical pressure and explicit clock terms have their full nonzero amplitude correction')
    bill = pressure+viscous-D-s.Rational(age)*QQ
    zero(bill/s.Rational(a)**2-s.Rational(13077, 8)+s.Rational(827, 36)*s.Rational(a),
         'the intrinsic price retains every finite-amplitude correction')
    return {'amplitude': str(a), 'age': str(age), 'normalized_raw_rate': str(rate/s.Rational(a)**2),
            'normalized_intrinsic_bill': str(bill/s.Rational(a)**2),
            'scope': 'full NS state derivative only; original heat and credit enter the analytic reached-state transfer'}


def bounded_age():
    theta, nu = s.symbols('theta nu', positive=True)
    w, sigma, F = [s.Matrix(s.symbols(prefix+'0:3', real=True)) for prefix in ('w', 's', 'f')]
    psi, chi = w+theta*sigma, theta*sigma
    R, Z = psi.dot(psi)+chi.dot(chi), w.dot(w)
    zero(R-Z/2-2*(theta*sigma+w/2).dot(theta*sigma+w/2), 'coercivity survives the fixed age')
    zero(2*psi.dot(chi)-R+Z, 'the continuous renewal fee is exactly (R-Z)/theta')
    material_rate = 2*psi.dot(sigma+theta*F)+2*chi.dot(theta*F)
    Phi = 2*theta*(psi+chi).dot(F)
    zero(material_rate+Z/theta-R/theta-Phi, 'fixed age retains the fee missing from a restarted forecast')
    U, age, visc = f.fixture(), Q(3, 7), Q(2, 5)
    jets, p = velocity_time_jets(U, visc, 1)
    B, omega = f.jac(U), f.curl(U)
    wt = f.curl(jets[1])
    sig = f.matvec(B, omega)
    st = add(f.matvec(f.jac(jets[1]), omega), f.matvec(B, wt))
    ps, ch = add(omega, scaled(age, sig)), scaled(age, sig)
    rate = 2*mean(f.add(f.dot(ps, add(wt, scaled(age, st))), f.dot(ch, scaled(age, st))))
    RR = mean(f.add(f.dot(ps, ps), f.dot(ch, ch)))
    ZZ, DD = mean(f.dot(omega, omega)), grad_square(ps)+grad_square(ch)
    Y = add(ps, ch)
    source = -2*s.Rational(age)*mean(f.dot(Y, f.matvec(f.hess(p[0]), omega)))
    source -= 4*s.Rational(visc)*s.Rational(age)*mean(f.dot(Y, mixed(B, omega)))
    zero(rate+2*s.Rational(visc)*DD+ZZ/s.Rational(age)-RR/s.Rational(age)-source,
         'the fee and all source terms match an independent full NS time derivative')
    ah, kappa, eZ, eR, eD, ePhi = s.symbols('ah kappa Z R D Phi')
    raw_weighted = ePhi-2*nu*eD-eZ/theta-ah*eR-kappa*eZ*eR
    price = ePhi-nu*eD-(ah+kappa*eZ)*eR
    zero(raw_weighted-price+nu*eD+eZ/theta, 'original energy and fee discounts give the stated conditional derivative')
    return {'full_identity': "Rtheta'+2nu Dtheta+Z/theta=Rtheta/theta+Phi_theta",
            'weight_rate': 'beta_theta_prime=-(a_h,theta+1/theta) beta_theta',
            'candidate_price': 'Phi_theta<=nu Dtheta+(a_h,theta+kappa0 Z)Rtheta on EVERY prefix/time',
            'candidate_status': 'pointwise price refuted by concentrated_forecast_renewal.py analytic argument; integrated allowance OPEN',
            'conditional_cap': 'Z<=2exp(B_H+kappa0 E0/(2nu))Rtheta0',
            'generic_full_NS_fixture': True, 'new_Lean_proof': False}


def main():
    print(json.dumps({'original_carriers': two_carriers(), 'complete_layer': layer_coefficients(),
        'heat_profile_coefficients': heat_profiles(), 'retained_original_credit': original_credit(),
        'full_NS_forecast_fixture': full_forecast_fixture(), 'bounded_age_repair': bounded_age(),
        'analytic_counter_scope': 'actual reached unforced T3 prefixes, nu1, long original H_n; no particular n0 certified',
        'pointwise_CGF6_price_refuted': True, 'CGF6_weight_monotonicity_refuted': True,
        'integrated_original_allowance_refuted': False, 'physical_enstrophy_growth_in_counter': False,
        'arbitrary_data_regularity': 'OPEN on BOTH R3 and T3',
        'new_critical_power_gain': 0, 'new_Lean_proof': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
