"""Growing heat-age input bands and their physical energy payment.

Exact Fourier, heat-exponent and scalar-bank checks accompany the analytic
operator theorem in README.md. The cutoff acts only on the source; the
observer remains the full current vorticity. No arbitrary-data payment
for the remaining two-fine-input source or new Lean proof is asserted.
"""
import json

import sympy as s

import mixed_parent_action as f


def project(v, radius):
    return [{k:a for k, a in field.items() if sum(q*q for q in k) <= radius*radius}
            for field in v]


def source_reconstruction():
    q = s.symbols('q', positive=True)
    u = f.vadd(f.harmonic((1, 0, 0), (0, 1, 2), True),
               f.harmonic((0, 2, 0), (3, 0, 1)),
               f.harmonic((0, 0, 3), (1, 4, 0), True),
               f.harmonic((4, 0, 0), (0, 2, -1)),
               f.harmonic((5, 1, 0), (1, -5, 2)),
               f.harmonic((-4, -1, 0), (1, -4, 3), True),
               f.harmonic((0, 0, 9), (2, 1, 0)))
    f.physical(u)
    N, pressure = f.source(u)
    omega = f.curl(u)
    full = f.heat(f.curl(N), q)
    rows, previous = [], None
    for radius in [2, 3, 4, 6, 10]:
        p = project(u, radius)
        r = f.vadd(u, f.vscale(-1, p))
        f.physical(p)
        f.physical(r)
        Nr, pressure_r = f.source(r)
        wp = f.curl(p)
        high = f.heat(f.curl(Nr), q)
        parent = f.vadd(full, f.vscale(-1, high))
        reference = f.Lie(f.heat(p, q), f.heat(omega, q))
        commutator = f.vadd(f.heat(f.Lie(p, omega), q), f.vscale(-1, reference))
        mixed = f.heat(f.Lie(r, wp), q)
        Gamma = f.vadd(commutator, mixed)
        f.exact(parent, f.vadd(reference, Gamma), 'complete parent source at every input boundary')
        f.exact(full, f.vadd(reference, Gamma, high),
                'same full observer and all NS outputs across every boundary')
        f.zero(f.energy(u)-f.energy(p)-f.energy(r), 'orthogonal physical energy split')
        f.zero(f.energy(omega)-f.energy(u, 1), 'curl-gradient L2 identity')
        f.need(f.energy(r, 1)-radius*radius*f.energy(r) >= 0,
               'the actual high input has the spectral gap used by its positive envelope')
        f.need(f.energy(r, 1) <= f.energy(u, 1), 'one physical gradient-energy account')
        if previous is not None:
            old_parent, old_high = previous
            jump_parent = f.vadd(parent, f.vscale(-1, old_parent))
            jump_high = f.vadd(high, f.vscale(-1, old_high))
            f.exact(jump_parent, f.vscale(-1, jump_high),
                    'cutoff jumps change both sources with exactly compensating fields')
            if radius == 4:
                f.need(any(jump_parent), 'the tested crossing is nontrivial, not a zero-source fixture')
        previous = parent, high
        rows.append({'input_radius':radius,
                     'parent_modes':len(set().union(*p)),
                     'remaining_input_modes':len(set().union(*r)),
                     'remaining_pressure_modes':len(pressure_r),
                     'complete_remainder_curl_modes':len(set().union(*high))})
    f.need(not any(r), 'the last finite test includes every input, without taking a uniform infinite limit')
    return {'complete_input_modes':len(set().union(*u)),
            'full_pressure_modes':len(pressure),
            'full_curl_source_modes':len(set().union(*full)), 'boundaries':rows,
            'scope':'exact smooth spatial fields; full all-prefix payment is analytic'}


def heat_and_dyadic_exponents():
    rho, ell, k0, R, E, Z = s.symbols('rho ell k0 R E Z', positive=True)
    a = s.Rational(1, 26)
    cutoff_factor = (ell/rho)**(s.Rational(5, 2)*a)
    first = s.integrate(cutoff_factor*rho**(-s.Rational(2, 3)), (rho, 0, ell))
    f.zero(first-s.Rational(156, 37)*ell**s.Rational(1, 3),
           'the gradient and resolved terms remain heat-integrable at the stronger endpoint')
    naive_exponent = s.Rational(11, 12)+s.Rational(5, 2)*a
    f.zero(naive_exponent-s.Rational(79, 78),
           'the crude total-energy heat majorant diverges here and cannot prove this theorem')
    entry = ell*(k0/R)**26
    band_integral = s.integrate(rho**(-s.Rational(11, 12)), (rho, 0, entry))*R**s.Rational(5, 2)
    target = 12*ell**s.Rational(1, 12)*k0**s.Rational(13, 6)*R**s.Rational(1, 3)
    f.zero(band_integral-target, 'integrating each actual dyadic band leaves exactly one third of a derivative')
    delta = s.Rational(1, 3)
    split = s.sqrt(Z/E)
    f.zero(split**delta*s.sqrt(E)-E**s.Rational(1, 3)*Z**s.Rational(1, 6),
           'low dyadic Cauchy branch at sqrt(Z/E)')
    f.zero(split**(delta-1)*s.sqrt(Z)-E**s.Rational(1, 3)*Z**s.Rational(1, 6),
           'high dyadic Cauchy branch at the same boundary')
    f.need(2**(-2*delta) < s.Rational(3, 4), 'low geometric-series constant is less than two')
    f.need(2**(2*delta-2) < s.Rational(1, 2), 'high geometric-series constant is less than two')
    f.zero(s.Rational(5, 6)+delta/2-1, 'the full value price has a linear physical Z power')
    M = s.symbols('M', positive=True)
    P = Z/rho
    G = M*s.sqrt(Z/rho)
    Ascore = M*M*Z**s.Rational(3, 2)*rho**(-s.Rational(7, 4))
    Kscore = M*Z/rho
    f.zero(s.powsimp(P**s.Rational(1, 6)*G, force=True)
           -M*Z**s.Rational(2, 3)*rho**(-s.Rational(2, 3)), 'full gradient price')
    f.zero(s.powsimp((Ascore*Kscore)**s.Rational(1, 3), force=True)
           -M*Z**s.Rational(5, 6)*rho**(-s.Rational(11, 12)), 'full weighted value price')
    f.zero(rho**(-s.Rational(1, 2))*P**s.Rational(1, 6)*s.sqrt(Z)
           -Z**s.Rational(2, 3)*rho**(-s.Rational(2, 3)),
           'heating the parent derivative avoids a spurious K sqrt(rho) restriction')
    a_symbol = s.symbols('a', positive=True)
    power = s.Rational(5, 6)+(s.Rational(5, 2)-1/(12*a_symbol))/2
    f.zero(power.subs(a_symbol, s.Rational(1, 26))-1, 'energy-payment endpoint')
    f.zero(power.subs(a_symbol, s.Rational(1, 24))-s.Rational(13, 12),
           'a faster cutoff exceeds this energy-only majorant, not a physical impossibility result')
    return {'cutoff':'k0 (ell/rho)^(1/26)',
            'first_heat_factor':'(156/37) ell^(1/3)',
            'crude_value_heat_exponent':'79/78 > 1, so crude integration is invalid',
            'dyadic_value_bound':'48 ell^(1/12)k0^(13/6) E^(1/3)Z^(1/6)',
            'interpolation':'sum Rj^(1/3)||Pj u||2 <= 4 E^(1/3)Z^(1/6)',
            'physical_price':'cg sqrt(E)Z^(2/3)/nu + cv E^(1/3)Z/(nu b^(1/3))'}


def original_energy_banks():
    E, T, nu, Z = s.symbols('E T nu Z', positive=True)
    q = s.Rational(2, 3)
    driver = 2*E**s.Rational(7, 4)/(7*nu)
    f.zero(-2*nu*Z*s.diff(driver, E)+E**s.Rational(3, 4)*Z,
           'the remaining driver uses the actual energy, not a renewed initial allowance')
    bank = T**(1-q)*driver**q
    negative = s.diff(bank, T)+2*nu*Z*s.diff(bank, E)
    target = (1-q)*(driver/T)**q+q*(T/driver)**(1-q)*E**s.Rational(3, 4)*Z
    f.zero(s.powsimp(negative-target, force=True), 'the complete HJB derivative of the first bank')
    y = s.symbols('y', nonnegative=True)
    f.zero(1+2*y**3-3*y*y-(y-1)**2*(2*y+1), 'the weighted AMGM comparison is nonnegative')
    linear_bank = 3*E**s.Rational(4, 3)/(8*nu)
    f.zero(2*nu*Z*s.diff(linear_bank, E)-E**s.Rational(1, 3)*Z,
           'the linear physical bill is exactly paid by energy to power four thirds')
    return {'nonnegative_remaining_bank':
            '(cg/nu)(2/(7nu))^(2/3) E^(7/6)T^(1/3) + 3cv E^(4/3)/(8nu^2 b^(1/3))',
            'initial_resources':'E0,b,nu,H,k0 and fixed domain/kernel constants only',
            'composition':'same remaining E,T; every segment spends the same bank',
            'physical_scope':'every actual smooth unforced prefix on R3 or meanzero T3; analytic proof'}


def covering_test():
    ell, k0, m = s.symbols('ell k0 m', positive=True)
    first_excluded_age = ell*(k0/m)**26
    f.zero(m*m*first_excluded_age-ell*k0**26/m**24,
           'the discarded heat window shrinks to zero in rescaled coordinates')
    f.zero(s.limit(m*m*first_excluded_age, m, s.oo),
           'the growing cutoff still retains full NS on the main covering scales')
    base = f.vadd(f.harmonic((0, 1, 0), (1, 0, 0), True),
                  f.harmonic((0, 0, 1), (0, 1, 0), True),
                  f.harmonic((1, 0, 0), (0, 0, 1), True))
    factor = 3
    def cover(v, amplitude):
        return [{tuple(factor*j for j in k):amplitude*a for k, a in field.items()}
                for field in v]
    u = cover(base, factor)
    N, _ = f.source(base)
    Nc, _ = f.source(u)
    q = s.symbols('q', positive=True)
    f.exact(f.heat(f.curl(Nc), q), cover(f.heat(f.curl(N), q**9), factor**4),
            'full pressure-projected source and heat are preserved on the actual covering class')
    f.need(2**27 < 3**26, 'at rho=ell/2 the proposed K is below every covered input')
    f.need(not any(project(u, 2)), 'no falsely paid low input exists on this covering fixture')
    f.need(all(sum(j*j for j in k)>5 for field in f.curl(Nc) for k in field),
           'the fixed low-output filter also removes none of this complete source')
    return {'covering_excluded_heat_age':'ell(k0/m)^26',
            'rescaled_excluded_age':'ell k0^26/m^24 tends to zero',
            'result':'the remaining source retains full NS over the main rescaled heat window',
            'critical_gain':'no arbitrary-data critical gain or full history price follows'}


def main():
    print(json.dumps({'source_reconstruction':source_reconstruction(),
                      'heat_and_dyadic_exponents':heat_and_dyadic_exponents(),
                      'physical_banks':original_energy_banks(),
                      'covering_test':covering_test(),
                      'new_Lean_certification':False,
                      'remaining_large_record_two_fine_input_history':'OPEN',
                      'unconditional_R3_T3_regularity':'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
