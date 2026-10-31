"""Growing output returns of the high-input NS source.

These exact source, scaling, tail-integral and energy-bank checks accompany
the analytic both-domain proof in README.md. The full observer is retained.
Finite radial multipliers test reconstruction; kernel bounds use the fixed
smooth profile in the analytic proof. No new Lean certificate or payment
for the complete remaining fine-input/fine-output history is asserted.
"""
import json

import sympy as s

import growing_input_action as g

f = g.f


def multiplier(v, scale, weights):
    def weight(k):
        radius = sum(q*q for q in k)
        if radius <= 4*scale*scale:
            return s.Integer(1)
        if radius >= 5*scale*scale:
            return s.Integer(0)
        return weights.setdefault((scale, radius), s.Symbol('c_'+str(scale)+'_'+str(radius), real=True))
    return [f.clean({k:weight(k)*a for k, a in field.items()}) for field in v]


def complete_joint_source():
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
    weights, rows, previous = {}, [], None
    for index, (input_radius, output_scale) in enumerate([(2, 1), (3, 1), (3, 4), (4, 4), (6, 8), (10, 8)]):
        p = g.project(u, input_radius)
        r = f.vadd(u, f.vscale(-1, p))
        Nr, pressure_r = f.source(r)
        residual = f.heat(f.curl(Nr), q)
        reference = f.Lie(f.heat(p, q), f.heat(omega, q))
        Gamma = f.vadd(f.heat(f.Lie(p, omega), q), f.vscale(-1, reference),
                       f.heat(f.Lie(r, f.curl(p)), q))
        parent = f.vadd(reference, Gamma)
        low = multiplier(residual, output_scale, weights)
        high = f.vadd(residual, f.vscale(-1, low))
        f.physical(low)
        f.physical(high)
        f.exact(full, f.vadd(parent, low, high), 'all three source pieces use the same fluid and choices')
        tensor_divergence = [f.add(*(f.dx(f.times(r[j], r[i]), j) for j in range(3)))
                             for i in range(3)]
        tensor_low = f.vscale(-1, f.curl(multiplier(f.heat(tensor_divergence, q), output_scale, weights)))
        f.exact(low, tensor_low,
                'the full pressure-projected source equals the filtered two-derivative tensor kernel')
        if previous is not None:
            jumps = [f.vadd(new, f.vscale(-1, old)) for new, old in zip([parent, low, high], previous)]
            f.exact(f.vadd(*jumps), [{}, {}, {}], 'both boundary changes have compensating complete sources')
            if index == 2:
                f.need(any(jumps[1]), 'the growing-output test crosses nonzero source modes')
        previous = parent, low, high
        rows.append({'input_radius':input_radius, 'output_scale':output_scale,
                     'remaining_input_modes':len(set().union(*r)),
                     'low_output_modes':len(set().union(*low)), 'high_output_modes':len(set().union(*high)),
                     'remaining_pressure_modes':len(pressure_r)})
    return {'input_modes':len(set().union(*u)), 'full_pressure_modes':len(pressure),
            'full_curl_modes':len(set().union(*full)), 'joint_boundaries':rows,
            'real_transition_weights':len(weights),
            'scope':'exact full spatial sources and tensor kernels, not an asserted later solution state'}


def scaled_kernel_and_tail():
    rho, ell, L, er, Z, k0, x = s.symbols('rho ell L er Z k0 x', positive=True)
    c = s.Rational(5, 52)
    Lrho = (ell/rho)**c
    f.zero(s.powsimp(rho*Lrho**2, force=True)-ell*(rho/ell)**s.Rational(21, 26),
           'the scaled heat parameter stays in the original compact interval')
    Abase = er**2*s.sqrt(Z)*L**s.Rational(17, 2)/rho
    Kbase = er*s.sqrt(Z)*L**s.Rational(7, 2)/rho
    gradient = (Z/rho)**s.Rational(1, 6)*er*L**s.Rational(9, 2)
    f.zero(gradient-er*Z**s.Rational(1, 6)*rho**(-s.Rational(1, 6))*L**s.Rational(9, 2),
           'gradient part of the complete functional source')
    f.zero(s.powsimp((Abase*Kbase)**s.Rational(1, 3), force=True)
           -er*Z**s.Rational(1, 3)*L**4*rho**(-s.Rational(2, 3)),
           'value part after the complete positive-envelope score')
    pg = s.Rational(1, 6)+s.Rational(9, 2)*c
    pv = s.Rational(2, 3)+4*c
    f.zero(pg-s.Rational(187, 312), 'gradient heat exponent')
    f.zero(pv-s.Rational(41, 39), 'the value exponent cannot be integrated after discarding the high tail')
    first = s.integrate(Lrho**s.Rational(9, 2)*rho**(-s.Rational(1, 6)), (rho, 0, ell))
    f.zero(first-s.Rational(312, 125)*ell**s.Rational(5, 6), 'complete gradient heat integral')
    entry = ell/x**26
    tail = s.integrate(Lrho**4*rho**(-s.Rational(2, 3)), (rho, entry, ell))
    f.zero(tail-s.Rational(39, 2)*ell**s.Rational(1, 3)*(x**s.Rational(4, 3)-1),
           'exact tail integral for a mode of radius x times k0, x>1')
    E = s.symbols('E', positive=True)
    moment_bound = E**s.Rational(1, 3)*Z**s.Rational(2, 3)
    f.zero(Z**s.Rational(1, 3)*moment_bound-E**s.Rational(1, 3)*Z,
           'Fourier Holder leaves a linear physical enstrophy bill')
    a, c_symbol = s.symbols('a c', positive=True)
    moment_power = (4*c_symbol-s.Rational(1, 3))/a
    physical_power = s.Rational(1, 3)+moment_power/2
    f.zero(physical_power.subs(c_symbol, s.Rational(1, 12)+a/3)-1,
           'the cutoff-rate boundary of this particular energy majorant')
    f.zero((s.Rational(1, 12)+a/3).subs(a, s.Rational(1, 26))-c,
           'the strongest current input rate gives output rate five over fifty two')
    return {'output_scale':'L(rho)=(ell/rho)^(5/52)',
            'gradient_heat_factor':'(312/125)ell^(5/6)',
            'value_heat_exponent':'41/39>1; the actual input tail is essential',
            'exact_tail_moment':'(39/2)ell^(1/3) integral_(|xi|>k0)[(|xi|/k0)^(4/3)-1]|uhat|^2',
            'price':'dg E Z^(1/6)/nu + dv E^(1/3)Z/(nu b^(1/3))',
            'rate_limit_for_these_estimates':'c<=1/12+a/3; with a=1/26 this is c<=5/52'}


def nonnegative_energy_bank():
    E, Z, nu, T = s.symbols('E Z nu T', positive=True)
    q = s.Rational(1, 6)
    driver = E**7/(14*nu)
    f.zero(-2*nu*Z*s.diff(driver, E)+E**6*Z, 'the first bank uses the actual kinetic energy identity')
    bank = T**(1-q)*driver**q
    negative = s.diff(bank, T)+2*nu*Z*s.diff(bank, E)
    target = (1-q)*(driver/T)**q+q*(T/driver)**(1-q)*E**6*Z
    f.zero(s.powsimp(negative-target, force=True), 'all terms in the first remaining-bank derivative')
    y = s.symbols('y', nonnegative=True)
    f.zero(y**6-6*y+5-(y-1)**2*(y**4+2*y**3+3*y*y+4*y+5),
           'the q=1/6 weighted AMGM gap is nonnegative')
    second = 3*E**s.Rational(4, 3)/(8*nu)
    f.zero(2*nu*Z*s.diff(second, E)-E**s.Rational(1, 3)*Z, 'exact second energy price')
    return {'remaining_bank':'(dg/nu)(1/(14nu))^(1/6) E^(7/6)T^(5/6) + 3dv E^(4/3)/(8nu^2 b^(1/3))',
            'resources':'one original E0,b,nu,H and fixed cutoff/profile constants',
            'not_used':'an autonomous energy equation for r or a physical time derivative of its tail'}


def covering_obstruction():
    ell, k0, m = s.symbols('ell k0 m', positive=True)
    input_age = m*m*ell*(k0/m)**26
    output_age = m*m*ell*(s.sqrt(5)/m)**s.Rational(52, 5)
    f.zero(input_age-ell*k0**26/m**24, 'rescaled input exception')
    f.zero(output_age-ell*5**s.Rational(26, 5)/m**s.Rational(42, 5), 'rescaled output exception')
    f.zero(s.limit(input_age, m, s.oo), 'input exception shrinks')
    f.zero(s.limit(output_age, m, s.oo), 'output exception shrinks')
    f.need(2**27 < 3**26 and 5**26*2**5 < 3**52,
           'both new cutoffs miss every covering input/output at rho=ell/2 for the factor-three fixture')
    return {'input_rescaled_exception':'ell k0^26/m^24',
            'output_rescaled_exception':'ell 5^(26/5)/m^(42/5)',
            'result':'full nonlinear NS remains on the main rescaled heat window',
            'remaining_signed_history':'OPEN; no critical-scale closure follows'}


def main():
    print(json.dumps({'complete_joint_source':complete_joint_source(),
                      'scaled_kernel_and_tail':scaled_kernel_and_tail(),
                      'energy_bank':nonnegative_energy_bank(),
                      'covering_obstruction':covering_obstruction(),
                      'new_Lean_certification':False,
                      'unconditional_R3_T3_regularity':'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
