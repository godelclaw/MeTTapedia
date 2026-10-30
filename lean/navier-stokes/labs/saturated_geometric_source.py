"""Exact saturation and heat sums for the complete geometric NS source.

The operator estimates are analytic in README.md. These checks do not
supply an original-data arbitrary-history payment or new Lean proof.
"""
import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def metric():
    b = s.symbols('b', positive=True)
    w = s.Matrix(s.symbols('w0:3', real=True))
    v = s.Matrix(s.symbols('v0:3', real=True))
    den = w.dot(w)+b*b
    J = s.eye(3)-w*w.T/den
    zero(v.dot(v)-(J*v).dot(J*v)-w.dot(v)**2*(w.dot(w)+2*b*b)/den**2,
         'the exact normalized-vector Jacobian contracts before the factor 1/sqrt(den)')
    f = s.symbols('f', nonnegative=True)
    zero(1-f*f/(f*f+b*b)-b*b/(f*f+b*b), 'the angular operator saturates below one')
    zero(f*f/(b*b)-f*f/(f*f+b*b)-f**4/(b*b*(f*f+b*b)),
         'the old small-vorticity metric bound is also retained')
    zero(s.diff(f*f/s.sqrt(f*f+b*b), f)
         -f*(f*f+2*b*b)/(f*f+b*b)**s.Rational(3, 2),
         'the strain-gradient metric weight is increasing')
    return {'metric_operator': '<=min{1,M/b}', 'metric_derivative': '<=|eta|/sqrt(|w|^2+b^2)',
            'cost_at_zero': 'C1 derivative zero, as in the retained analytic action calculus'}


def heat_sums():
    t, y = s.symbols('t y', positive=True)
    p, y0 = t**24, t**-6
    res = s.integrate(p**s.Rational(7, 6)*y**s.Rational(1, 2), (y, 0, y0))
    res += s.integrate(y**-s.Rational(25, 6), (y, y0, s.oo))
    cg = s.integrate(p**s.Rational(25, 24), (y, 0, y0))
    cg += s.integrate(y**-s.Rational(25, 6), (y, y0, s.oo))
    cv = s.integrate(p**s.Rational(5, 3), (y, 0, y0))
    cv += s.integrate(y**-s.Rational(20, 3), (y, y0, s.oo))
    zero(res-s.Rational(56, 57)*t**19, 'the unweighted resolved heat integral')
    zero(cg-s.Rational(25, 19)*t**19, 'the unweighted covariance-gradient heat integral')
    zero(cv-s.Rational(20, 17)*t**34, 'the algebraic covariance-value upper integral')
    # For p<=1 retain m and split at p and p^(-1/4).
    old_res = s.integrate(p**s.Rational(7, 6)*y**s.Rational(1, 2), (y, 0, p))
    old_res += s.integrate(p**s.Rational(11, 6)*y**-s.Rational(1, 6), (y, p, y0))
    old_res += s.integrate(y**-s.Rational(15, 2), (y, y0, s.oo))
    old_cg = s.integrate(p**s.Rational(25, 24), (y, 0, p))
    old_cg += s.integrate(p**s.Rational(41, 24)*y**-s.Rational(2, 3), (y, p, y0))
    old_cg += s.integrate(y**-s.Rational(15, 2), (y, y0, s.oo))
    zero(old_res-s.Rational(88, 65)*t**39+s.Rational(8, 15)*t**64,
         'the retained old small-p resolved integral')
    zero(old_cg-s.Rational(41, 13)*t**39+2*t**49,
         'the retained old small-p covariance-gradient integral')
    require(max(s.Rational(88, 65), s.Rational(41, 13),
                s.Rational(56, 57), s.Rational(25, 19)) < 4,
            'all first-term coefficients fit one fixed scalar constant')
    early = s.integrate(p**s.Rational(2, 3)*y*(1-s.log(y))**2, (y, 0, y0))
    zero(early-t**4*(18*s.log(t)**2+9*s.log(t)+s.Rational(5, 4)),
         'the early logarithm is integrated over the ENTIRE interval')
    L = s.symbols('L', positive=True)
    zero(s.Rational(5, 4)*L*L-(L*L+L+s.Rational(1, 2))/2-(L-1)*(3*L+1)/4,
         'the early logarithmic moment has a nonnegative L>=1 remainder')
    zero(s.integrate(y**-s.Rational(5, 3), (y, y0, 1))
         -s.Rational(3, 2)*(t**4-1), 'the middle covariance-value interval')
    tail = s.integrate(y**-s.Rational(20, 3), (y, 1, s.oo))
    zero(tail-s.Rational(3, 17), 'the complete covariance-value tail')
    require(s.Rational(11, 4)+tail == s.Rational(199, 68) < 3,
            'the high-p value majorant is at most 3p')
    zero(s.diff(t**6-1-6*s.log(t), t)-6*(t**6-1)/t,
         'L<=p^(1/4) has a nonnegative derivative for t>=1')
    zero(t**24-t**16-t**16*(t-1)*sum(t**j for j in range(8)),
         'the logarithmic high-p power is at most p')
    zero(t**24-t**34-t**24*(1-t)*sum(t**j for j in range(10)),
         'the low-p value power is at most p when t<=1')
    return {'unweighted_resolved': '(56/57)p^(19/24)',
            'unweighted_covariance_gradient': '(25/19)p^(19/24)',
            'low_p_algebraic_value_upper': '(20/17)p^(17/12)',
            'high_p_logarithmic_value_upper': '(199/68)p<3p'}


def branches_and_barrier():
    r, t, q = s.symbols('r t q', positive=True)
    # R=r^15>=1, p=t^24. The branch switch is rt=1.
    R, p = r**15, t**24
    first = R**s.Rational(4, 3)*p**s.Rational(13, 8)/(R**s.Rational(1, 3)*p)
    second = p**s.Rational(19, 24)/(R**s.Rational(1, 3)*p)
    zero(first-(r*t)**15, 'below p*=R^(-8/5), the first ratio is <=1')
    zero(second-(r*t)**-5, 'above p*=R^(-8/5), the second ratio is <=1')
    zero(1-q**15-(1-q)*sum(q**j for j in range(15)),
         'the low-branch ratio has an exact positive certificate')
    zero(q**5-1-(q-1)*sum(q**j for j in range(5)),
         'the high-branch reciprocal ratio has an exact positive certificate')
    zero(t**24-t**19-t**19*(t-1)*sum(t**j for j in range(5)),
         'p>=1 is covered by its unweighted p^(19/24)<=p bound')
    zero(11*r**15-(8*r**5+3*r**15)
         -8*r**5*(r-1)*sum(r**j for j in range(10)),
         'all three complete heat prices fit 11Rp for R>=1')
    y = s.symbols('y', positive=True)
    zero(s.integrate(y, (y, s.Rational(1, 2), 1))-s.Rational(3, 8),
         'p=1 gives a linear-R lower bound for the SEPARATED SCALAR ENVELOPE')
    return {'all_positive_p': 'I_res,I_grad<=4R^(1/3)p and I_val<=3p, R>=1',
            'scalar_majorant_barrier': 'R I_val>=3R/8 at p=1',
            'barrier_is_actual_source_lower_bound': False}


def dimensional_conversion():
    E, O, P, b, nu = s.symbols('E Omega Pal b nu', positive=True)
    R0 = (E/O**2)**s.Rational(1, 5)
    pref = O**2*R0
    p, R = P/pref, O/b
    F0 = O**s.Rational(7, 3)*R0**s.Rational(8, 3)/nu
    zero(F0*R*p-E**s.Rational(1, 3)*O**s.Rational(2, 3)*P/(nu*b),
         'the saturated complete-source physical price')
    zero(F0*p**s.Rational(19, 24)-E**s.Rational(3, 8)*P**s.Rational(19, 24)/nu,
         'resolved and covariance-gradient terms have a b-independent current bound')
    r = s.symbols('r', positive=True)
    zero((b*r)**s.Rational(2, 3)*b*(1+r*r)**s.Rational(3, 2)/b
         -b**s.Rational(2, 3)*r**s.Rational(2, 3)*(1+r*r)**s.Rational(3, 2),
         'the exact paid-entropy conversion retains the high ratio')
    require(s.Rational(2, 3)+3 == s.Rational(11, 3),
            'the remaining ratio loss is eleven thirds')
    require(4-s.Rational(11, 3) == s.Rational(1, 3),
            'only one third of a ratio power was removed')
    require(s.Rational(2, 3)+s.Rational(2, 3)+2-1 == s.Rational(7, 3),
            'whole-space independent amplitude degree')
    require(-1+s.Rational(2, 3)+1-1 == -s.Rational(1, 3),
            'whole-space independent length degree')
    require(4**s.Rational(1, 3)*4**s.Rational(2, 3)*64/4 == 64,
            'fixed-torus doubling keeps the full multiplicity; exact return multiplies by16')
    return {'complete_supplied_field_bound':
            'C_D E^(1/3)Omega Pal/(nu b^(4/3)) min{1,(b/Omega)^(1/3)}',
            'large_ratio_entropy_factor': 'r^(2/3)(1+r^2)^(3/2), still grows like r^(11/3)',
            'removed_ratio_power': '1/3, by algebraic metric saturation',
            'new_critical_half_derivative_gain': False,
            'actual_arbitrary_data_signed_LJF_JF3': 'OPEN'}


def main():
    print(json.dumps({'metric': metric(), 'heat_sums': heat_sums(),
                      'all_branches_and_barrier': branches_and_barrier(),
                      'physical_conversion': dimensional_conversion(),
                      'scope': 'analytic complete CURRENT-field upper bound; no original future allowance',
                      'new_Lean_certification': False,
                      'unconditional_R3_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
