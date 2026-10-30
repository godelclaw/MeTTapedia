"""Exact heat-scale integrals in the complete NS source price.

The operator estimates and physical applications are analytic in README.md.
This checks their scalar integrals, scaling and entropy conversion; it
does not prove a bound from original data on arbitrary future histories.
"""
import json
import sympy as s
from pressure_forecast_payment import require, zero

t, y = s.symbols('t y', positive=True)
p, y0 = t**24, t**(-6)
tail = s.integrate(y**(-s.Rational(15, 2)), (y, 1, s.oo))
require(tail == s.Rational(2, 13), 'all large-heat tails are integrable')

# For p<=1 the transitions of the heat majorants are y=p and y=p^(-1/4).
# For p>=1 they are y=p^(-1/4) and y=1. The torus itself is not rescaled.
res_low = (s.integrate(p**s.Rational(7, 6)*y**s.Rational(1, 2), (y, 0, p))
           + s.integrate(p**s.Rational(11, 6)*y**(-s.Rational(1, 6)), (y, p, y0))
           + s.integrate(y**(-s.Rational(15, 2)), (y, y0, s.oo)))
res_high = (s.integrate(p**s.Rational(7, 6)*y**s.Rational(1, 2), (y, 0, y0))
            + s.integrate(y**(-s.Rational(25, 6)), (y, y0, 1)) + tail)
cg_low = (s.integrate(p**s.Rational(25, 24), (y, 0, p))
          + s.integrate(p**s.Rational(41, 24)*y**(-s.Rational(2, 3)), (y, p, y0))
          + s.integrate(y**(-s.Rational(15, 2)), (y, y0, s.oo)))
cg_high = (s.integrate(p**s.Rational(25, 24), (y, 0, y0))
           + s.integrate(y**(-s.Rational(25, 6)), (y, y0, 1)) + tail)
cv_low = (s.integrate(p**s.Rational(5, 3), (y, 0, p))
          + s.integrate(p**s.Rational(11, 6)*y**(-s.Rational(1, 6)), (y, p, y0))
          + s.integrate(y**(-s.Rational(15, 2)), (y, y0, s.oo)))
expected = {
    'resolved_low': s.Rational(88, 65)*t**39-s.Rational(8, 15)*t**64,
    'resolved_high': s.Rational(56, 57)*t**19-s.Rational(40, 247),
    'covariance_gradient_low': s.Rational(41, 13)*t**39-2*t**49,
    'covariance_gradient_high': s.Rational(25, 19)*t**19-s.Rational(40, 247),
    'covariance_value_low': s.Rational(88, 65)*t**39-s.Rational(1, 5)*t**64,
}
actual = dict(zip(expected, [res_low, res_high, cg_low, cg_high, cv_low]))
for name in expected:
    zero(s.simplify(actual[name]-expected[name]), 'exact scale sum: '+name)
for low, high in [('resolved_low', 'resolved_high'),
                  ('covariance_gradient_low', 'covariance_gradient_high')]:
    zero(expected[low].subs(t, 1)-expected[high].subs(t, 1),
         'the two integral formulas agree at p=1')

# The logarithm must be integrated: it cannot be replaced by its endpoint
# value in the interval starting at zero. For p>=1 put L=1+log(p)/4.
early_log = s.integrate(p**s.Rational(2, 3)*y*(1-s.log(y))**2, (y, 0, y0))
zero(s.expand(early_log-t**4*(18*s.log(t)**2+9*s.log(t)+s.Rational(5, 4))),
     'the full small-heat logarithmic moment is retained')
L = s.symbols('L', positive=True)
early_poly = (L**2+L+s.Rational(1, 2))/2
zero(s.Rational(5, 4)*L**2-early_poly-(L-1)*(3*L+1)/4,
     'the early logarithmic price is at most (5/4)p^(1/6)L^2 for L>=1')
zero(s.diff(t**6-1-6*s.log(t), t)-6*(t**6-1)/t,
     'L<=p^(1/4) follows from a nonnegative derivative and equality at t=1')
require(s.Rational(11, 4)+tail == s.Rational(151, 52) < 4,
        'the complete high-p logarithmic price is at most 4p')
# For t>=1, t4(1+6logt)^2<=t16<=t24. For 0<t<=1, t39<=t24;
# the low-p formulas have only nonnegative subtractions.
for c in [s.Rational(88, 65), s.Rational(41, 13),
          s.Rational(56, 57), s.Rational(25, 19)]:
    require(c < 4, 'the nonlogarithmic coefficients fit the uniform price')

r = s.symbols('r', nonnegative=True)
inflation = r*(1+r*r)**s.Rational(3, 2)
zero(s.simplify(s.diff(inflation, r)-s.sqrt(1+r*r)*(1+4*r*r)),
     'the current/original vorticity inflation is increasing')
zero(inflation.subs(r, 1)-2*s.sqrt(2), 'the pre-threshold coefficient is fixed')
w, d = s.Matrix(s.symbols('w0:3')), s.Matrix(s.symbols('d0:3'))
zero(s.expand(w.dot(w)*d.dot(d)-w.dot(d)**2-w.cross(d).dot(w.cross(d))),
     'exact cross-product identity for the entropy coercivity')

# Under u(x)->a u(lx), E scales as a2 l-3, Omega as a l,
# Pal as a2 l and b as a l. Heat age contributes l-2 on R3.
require(-s.Rational(4, 3)+s.Rational(2, 3)+1+2 == s.Rational(7, 3),
        'the amplitude degree of the complete return is correct')
require(-s.Rational(4, 3)-1+1+1 == -s.Rational(1, 3),
        'the independent whole-space length degree is correct')
# On a fixed normalized torus, u2(x)=2u(2x) repeats the entire field.
# Its energy is 4E, Omega is 4Omega and Pal is 64Pal. The exact return
# scales by 16; the bound by 64. This slack is not a PDE reduction.
require(4**s.Rational(1, 3)*4*64/4**s.Rational(4, 3) == 64,
        'the fixed-torus cover retains its volume multiplicity')

print(json.dumps({
    'scale_integrals_in_p': {
        k: str(s.factor(v).subs(t, s.Symbol('p', positive=True)**s.Rational(1, 24)))
        for k, v in expected.items()},
    'high_p_log_majorant': '(11/4)p^(1/6)(1+log(p)/4)^2+2/13 <= (151/52)p',
    'all_three_integrals_at_most': '4p, every p>0',
    'normalization': 'R0=(E/Omega^2)^(1/5), p=Pal/(Omega^2 R0); heat variable only',
    'operator_products': 'integer Sobolev L6, Holder L4 interpolation, heat derivatives',
    'fixed_torus_cover': 'u2=2u(2x): complete return times16, upper bound times64; no simpler PDE',
    'complete_current_field_estimate': 'return <= C_D E^(1/3)Omega Pal/(nu b^(4/3))',
    'pre_threshold': 'Omega<=original b pays complete return using the paid A_b',
    'post_threshold_upper_bound_loss': 'r(1+r^2)^(3/2), r=current Omega/original b',
    'loss_proved_necessary': False,
    'new_Lean_proof': False,
    'fixed_original_all_history_JF3': 'OPEN',
    'unconditional_R3_and_T3': 'OPEN',
}, indent=2, sort_keys=True))
