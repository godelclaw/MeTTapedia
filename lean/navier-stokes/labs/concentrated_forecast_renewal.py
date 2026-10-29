"""Exact coefficients for a concentrated fixed-age forecast counterexample.

The compact solenoidal localization, whole-space initial layer and actual
reached-history transfer in README.md are analytic, not certified by this
finite Fourier calculation or newly proved in Lean. The failed coarse
parent choice is retained. An integrated original allowance remains open.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, scaled
from current_spectrum_renewal import nonlinear
from joint_direction_pressure_defect import harmonic
from pressure_forecast_payment import require, zero


def inner(a, b, derivative_power=0):
    """Zero Fourier coefficient, without constructing unused product modes."""
    value = f.ZERO
    for x, y in zip(a, b):
        for k, coefficient in x.items():
            opposite = tuple(-j for j in k)
            value += sum(j*j for j in k)**derivative_power*coefficient*y.get(opposite, f.ZERO)
    require(value.y == 0, 'the full spatial pairing is real')
    return s.Rational(str(value.x))


def compactifiable_sources():
    one = {f.ORIGIN: f.QQ_I.one}
    c = harmonic((0, 0, 1), 'cos')
    F, G = f.add(one, c), f.add(one, f.scale(-1, c))
    rows = []
    for L in (16, 32):
        delta = Q(1, L)
        psi1 = f.mul(F, f.add(harmonic((0, 1, 0)), f.scale(-L, harmonic((delta, 0, 0)))))
        psi2 = f.mul(G, f.add(f.scale(L, harmonic((0, delta, 0))), f.scale(-1, harmonic((1, 0, 0)))))
        V1 = [f.mul(F, harmonic((0, 1, 0), 'cos')), f.mul(F, harmonic((delta, 0, 0), 'cos')), {}]
        V2 = [f.mul(G, harmonic((0, delta, 0), 'cos')), f.mul(G, harmonic((1, 0, 0), 'cos')), {}]
        for psi, V in ((psi1, V1), (psi2, V2)):
            for x, y in zip([f.diff(psi, 1), f.scale(-1, f.diff(psi, 0)), {}], V):
                f.equal(x, y, 'bounded stream functions reconstruct the exact solenoidal parents')
            f.equal(f.trace(f.jac(V)), {}, 'the horizontal parents are divergence free')
        w1, w2 = normalize(nonlinear(V1)), normalize(nonlinear(V2))
        W = add(w1, w2)
        require(w1[2] and w2[2] and W[2], 'canonical pressure and all vertical child motion are retained')
        B, omega = f.jac(W), f.curl(W)
        sigma = f.matvec(B, omega)
        lapW = [f.lap(a) for a in W]
        heat_sigma = add(f.matvec(f.jac(lapW), omega), f.matvec(B, f.curl(lapW)))
        qheat, Pal = 2*inner(sigma, heat_sigma), inner(omega, omega, 1)
        zero(inner(omega, sigma), 'the common slow half-translation kills cubic stretching')
        zero(inner(omega, sigma, 1), 'the same translation kills the gradient cross pairing')
        if L == 16:
            require(-s.Rational(37, 1000) < qheat < -s.Rational(36, 1000),
                    'the first coarse parent choice fails the positive-production test')
        else:
            require(s.Rational(1, 40) < qheat < s.Rational(27, 1000) and Pal < 7,
                    'the more separated explicit parents have the required strict margins')
            zero(qheat-s.Rational(282649019139307699389655179, 10893554389210745056683622400),
                 'the fast zero-coefficient replay agrees with the original full convolution')
        rows.append({'L': L, 'Qheat': str(qheat), 'Pal': str(Pal),
                     'child_vertical_modes': len(W[2]), 'positive_heat_production': bool(qheat > 0)})
    return rows


def complete_vertical_returns():
    q, t, eps = s.symbols('q t epsilon', positive=True)
    rows = []
    for ai, mi in ((1, 1), (2, 2)):
        for mj in (1, 2):
            coefficient = eps**3*s.Rational(ai*mi, 4)*q**(mi*mi)*(t-(1-q**(2*mj*mj))/(2*mj*mj))
            source = eps**3*s.Rational(ai*mi, 4)*q**(mi*mi)*(1-q**(2*mj*mj))
            derivative = s.diff(coefficient, t)-q*s.diff(coefficient, q)
            zero(derivative+mi*mi*coefficient-source, 'each generated vertical parent returns into its original carrier')
            zero(coefficient.subs({q: 1, t: 0}), 'every vertical return starts at zero')
            require(source != 0, 'the vertical return is not silently omitted')
            rows.append({'carrier_phase': mi, 'parent_phase': mj, 'coefficient': str(coefficient)})
    return rows


def concentration_parameters():
    N, d, e, a = s.symbols('N d e a', positive=True)
    eps = 1/(16*d*N**4)
    alpha = eps**2/4
    # The omitted exact oscillatory integrals decay faster than every power of N.
    Z0 = eps**2*(d*N**4+e*N**2)
    E0 = eps**2*a*N**2
    age, kappa = 1/Z0**2, 2**36*Z0
    dilation = 1/Z0
    zero(s.limit(age*alpha, N, s.oo)-64, 'the physical age times child amplitude has the chosen limit')
    zero(s.limit(kappa*alpha**2, N, s.oo), 'the full original credit vanishes only after normalization')
    zero(dilation*Z0-1, 'whole-space dilation fixes the original enstrophy exactly')
    zero(age/dilation**2-1, 'the resulting ORIGINAL prediction age is one')
    zero(dilation*kappa-2**36, 'the entire original energy-credit coefficient is retained')
    zero(s.limit(E0/dilation, N, s.oo), 'the rescaled original kinetic energy tends to zero')
    zero(s.limit(N**10*E0/dilation, N, s.oo)-a/(65536*d**3), 'the energy has the claimed concentration rate')
    lower = 2*64**2*s.Rational(1, 40)*8-2*7*64
    require(lower == s.Rational(3712, 5) > 0, 'the compact-cutoff raw-rate limit keeps a strict positive margin')
    return {'epsilon': 'N^-4/(16d)', 'released_amplitude': str(alpha),
            'original_Z0_before_dilation': 'epsilon^2(d N^4+e N^2)+rapid oscillatory remainder',
            'd': '||V1||2^2/2+8||V2||2^2, fixed COMPACT parents',
            'whole_space_dilation': 'lambda_N=1/Z_N0 using the EXACT original norm',
            'after_dilation': 'nu=H=theta=Z_N0=1, kappa0=2^36, E_N0->0',
            'compact_raw_rate_limit_lower_per_R_cubed': str(lower),
            'scope': 'coefficient limits and exact scaling; compact localization and reached history analytic'}


def physical_scaling_and_replacement():
    lam, nu, ah, kap, Z, R, D, Phi = s.symbols('lambda nu ah kappa Z R D Phi', positive=True)
    price = Phi-nu*D-(ah+kap*Z)*R
    scaled_price = lam**3*Phi-nu*lam**3*D-(lam**2*ah+lam*kap*lam*Z)*(lam*R)
    zero(scaled_price-lam**3*price, 'the full original heat and energy price scale with the actual history')
    E, g, Pal = s.symbols('E g Pal', real=True)
    zero((lam*kap)*(E/lam)/(2*nu)-kap*E/(2*nu), 'the original energy exponent is invariant')
    # Use actual enstrophy production rather than nonlinear forecast overlap as the next target.
    physical_weighted_rate = 2*g-2*nu*Pal-kap*Z**2
    physical_expenditure = 2*g-nu*Pal-kap*Z**2
    zero(physical_weighted_rate-physical_expenditure+nu*Pal, 'the physical budget retains paid diffusion')
    amplitude = s.symbols('amplitude', positive=True)
    weak_price = (2*amplitude**3*g-nu*amplitude**2*Pal-kap*amplitude**4*Z**2)/amplitude**2
    zero(s.limit(weak_price, amplitude, 0)+nu*Pal, 'the weak decaying descendant has no positive physical renewal bill')
    return {'rejected_price': 'fixed-age LHF10 on every original prefix/time',
            'whole_space_scaling': 'E->lambda^-1 E; Z,Rtheta->lambda times; Dtheta,Phi->lambda^3 times',
            'next_physical_expenditure': 'int exp(kappa0 E/(2nu)) [2g-nu Pal-kappa0 Z^2] dt',
            'next_missing_bound': 'one finite original B_phys bounds this expenditure at EVERY prefix/time',
            'conditional_cap': 'Z<=exp(kappa0 E0/(2nu))Z0+B_phys, with B_phys>=0',
            'new_critical_gain': 0, 'physical_history_payment': 'OPEN'}


def main():
    print(json.dumps({'periodic_source_fixtures': compactifiable_sources(),
        'all_four_vertical_returns': complete_vertical_returns(),
        'original_parameters': concentration_parameters(),
        'scaling_and_physical_target': physical_scaling_and_replacement(),
        'analytic_counter': 'actual unforced R3 reached prefixes, fixed nu=H=Z0=theta=1',
        'pointwise_fixed_age_price_refuted': True, 'fixed_age_weight_monotonicity_refuted': True,
        'integrated_original_allowance_refuted': False, 'physical_enstrophy_growth': False,
        'PDE_transfer_newly_Lean_certified': False, 'particular_compact_cutoff_or_carrier_certified': False,
        'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
