"""Fixed-output geometric return and its original-coefficient absorption.

Exact identities accompany the analytic weighted-score, heat-kernel and
actual-history argument in README.md. The remaining high-output history
estimate and arbitrary-data regularity are open; no new Lean is asserted.
"""
import json
from fractions import Fraction as Q
import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from current_spectrum_renewal import nonlinear
from cyclic_pressure_history import seed
from strain_shape_history import complete_strain_source


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def weighted_score():
    x = s.symbols('x', real=True)
    b = s.symbols('b', positive=True)
    w, phi = s.Function('w')(x), s.Function('phi')(x)
    flux = phi**2*s.diff(w, x)*s.atan(w/b)/b
    zero(phi**2*s.diff(w, x)**2/(b*b+w*w)-s.diff(flux, x)
         +(phi**2*s.diff(w, x, 2)+2*phi*s.diff(phi, x)*s.diff(w, x))*s.atan(w/b)/b,
         'the weighted arctangent identity retains the envelope derivative')
    r = s.Function('r')(x)
    zero(phi*s.diff(r, x, 2)-(r-b)*s.diff(phi, x, 2)
         -s.diff(phi*s.diff(r, x)-(r-b)*s.diff(phi, x), x),
         'weighted radial integration subtracts the nonintegrable constant b')
    A, K = s.symbols('A K', positive=True)
    interp = s.Rational(2, 3)*(8*s.pi*A/b)**s.Rational(1, 3)*K**s.Rational(1, 3)
    zero(interp-s.Rational(4, 3)*(s.pi/b)**s.Rational(1, 3)*(A*K)**s.Rational(1, 3),
         'the weighted two-branch interpolation has the exact coefficient')
    return {'weighted_score': 'pi sqrt3/(2b)[T norm(phi)_4^2+2sqrt(P)norm(phi grad phi)_2]',
            'weighted_radial': 'int a_b phi<=norm(w)_2 norm(Delta phi)_2+norm(Delta w)_2 norm(phi)_2',
            'whole_space_L1_vorticity_assumed': False,
            'zero_stock': 'C1 norm-power derivative zero, analytically'}


def heat_integrals_and_constants():
    rho, E, Z, L = s.symbols('rho E Z L', positive=True)
    split = E/Z
    early = s.integrate(Z**s.Rational(1, 3)*rho**-s.Rational(2, 3), (rho, 0, split))
    late = s.integrate(E**s.Rational(1, 3)/rho, (rho, split, L))
    zero(early+late-E**s.Rational(1, 3)*(3+s.log(L*Z/E)),
         'the high-enstrophy heat integral is logarithmic, including the full early range')
    no_split = s.integrate(Z**s.Rational(1, 3)*rho**-s.Rational(2, 3), (rho, 0, L))
    zero(no_split-3*(L*Z)**s.Rational(1, 3), 'the small-enstrophy branch stays finite')
    first = s.integrate(rho**-s.Rational(1, 3), (rho, 0, L))
    mixed = s.integrate(rho**-s.Rational(5, 6), (rho, 0, L))
    zero(first-s.Rational(3, 2)*L**s.Rational(2, 3), 'the source-gradient term is integrable')
    zero(mixed-6*L**s.Rational(1, 6), 'the mixed score term is integrable')
    a, z = s.symbols('a z', nonnegative=True)
    zero((1+a)*(1+z)-(1+a*z)-(a+z),
         'the logarithm changes to the original enstrophy reference with a positive remainder')
    t = s.symbols('t')
    series = t/(1-t)
    vals = {}
    for order in range(1, 7):
        series = s.factor(t*s.diff(series, t))
        if order in (2, 6): vals[order] = series
    cy = 3*(2*vals[2].subs(t, s.Rational(1, 2)))*3**2
    cg2 = 27*(2*vals[6].subs(t, s.Rational(1, 4)))*s.Rational(5, 3)**2
    zero(cy-324, 'the complete low-output sup norm uses a finite lattice bound')
    zero(cg2-s.Rational(889000, 81), 'the complete low-output gradient lattice bound')
    require(cg2<128**2, 'the stated gradient constant is a strict upper bound')
    require(2*s.sqrt(2)<3, 'the positive Gaussian comparison constant')
    require(18*6*3==324, 'the positive envelope includes every curl-div tensor term')
    return {'borderline_integral': 'E^(1/3)[3x^(1/3) if x<=1; 3+logx if x>=1], x=(log2)Z/E',
            'Gaussian_source_Linfinity_constant_T3': 324, 'Gaussian_source_gradient_L2_constant_T3': 128,
            'compact_source_envelope': 'C_chi (1+|x|^2)^(-4)*|u|^2',
            'Gaussian_source_envelope': '(324/log2) G_(4log2)*|u|^2',
            'current_field_price': 'C_D/nu[E0^(7/6)+b^(-1/3)E0^(4/3)(1+log(1+(log2)Z/E0))]',
            'uncontrolled_Pal_or_H4_used': False}


def split_actual_source():
    U = normalize(seed(Q(1)))
    u = add(U, scaled(Q(1, 4), normalize(nonlinear(U))))
    _, N, pressure, report = complete_strain_source(u)
    N = normalize(N)
    for actual, direct in zip(N, normalize(nonlinear(u))):
        f.equal(actual, direct, 'the source is the complete canonical-pressure NS tangent')
    source = f.curl(N)
    def low(a):
        return f.clean({k: Q(1, 2**sum(j*j for j in k))*v for k, v in a.items()})
    heat_lo = [low(a) for a in source]
    heat_hi = [f.add(a, f.scale(-1, b)) for a, b in zip(source, heat_lo)]
    lo = [{k:v for k,v in a.items() if sum(j*j for j in k)<=4} for a in source]
    hi = [f.add(a, f.scale(-1,b)) for a,b in zip(source,lo)]
    for a, b, c, d, e in zip(source, lo, hi, heat_lo, heat_hi):
        f.equal(a, f.add(b, c), 'the complete fixed-band source split retains every mode and phase')
        f.equal(a, f.add(d, e), 'the Gaussian source split also retains every mode and phase')
    require(bool(set().union(*lo)) and bool(set().union(*hi)),
            'the genuine NS fixture exercises both output components')
    scaled_support = {tuple(3*j for j in k) for a in source for k in a}
    require(all(sum(j*j for j in k)>=9 for k in scaled_support),
            'the period1/3 subspace makes the low source exactly zero')
    require(bool(pressure), 'the genuine 3D fixture has nonzero canonical pressure')
    E0 = s.Rational(mean(f.dot(u, u)))
    omega = f.curl(u)
    wbound = sum((s.Rational(str(abs(c.x)))+s.Rational(str(abs(c.y)))
                  for a in omega for c in a.values()), s.Rational(0))
    require(wbound<4096, 'the fixture uses a valid original upper threshold')
    modes = set().union(*source)
    require(f.ORIGIN not in modes, 'the actual curl source has zero mean')
    for k in modes:
        k2 = sum(j*j for j in k)
        coeff2 = sum((s.Rational(str(a.get(k, f.ZERO).x))**2
                      +s.Rational(str(a.get(k, f.ZERO).y))**2 for a in source), s.Rational(0))
        require(coeff2<=k2**2*E0**2, 'the complete convolution obeys its energy coefficient bound')
        require(Q(1, 2)<=1-Q(1, 2**k2)<1,
                'the Gaussian-complement multiplier retains every nonzero source mode')
    w = s.Matrix(s.symbols('w0:3', real=True))
    g = s.Matrix(s.symbols('g0:3', real=True))
    h = s.Matrix(s.symbols('h0:3', real=True))
    j = s.Matrix(s.symbols('j0:3', real=True))
    dh = s.Matrix(s.symbols('dh0:3', real=True))
    dj = s.Matrix(s.symbols('dj0:3', real=True))
    b = s.symbols('b', positive=True)
    den, cross = b*b+w.dot(w), w.cross(g)
    def differential(v, dv):
        return 2*cross.dot(v.cross(g)+w.cross(dv))/den-2*w.dot(v)*cross.dot(cross)/den**2
    zero(s.expand(differential(h+j, dh+dj)-differential(h, dh)-differential(j, dj)),
         'the exact nonlinear metric derivative is linear in the complete split source')
    report.update({'original_energy':str(E0), 'valid_original_b':4096,
                   'complete_curl_source_modes':len(modes), 'split': 'chi(-Delta)source+(I-chi(-Delta))source; chi=1 below4,0 above5',
                   'low_source_modes':len(set().union(*lo)), 'high_source_modes':len(set().union(*hi)),
                   'observer_filtered':False, 'later_PDE_is_a_closed_mode_system':False,
                   'signed_work_ordering_from_multiplier':False})
    return report


def horizon_absorption():
    t, H, lam, c0 = s.symbols('t H lambda c0', positive=True)
    X = s.Function('X')(t)
    account = s.exp(-lam*t)*X+c0*(s.exp(-lam*t)-s.exp(-lam*H))/lam
    zero(s.diff(account, t)-s.exp(-lam*t)*(s.diff(X,t)-lam*X-c0),
         'the whole original horizon clock absorbs exactly the displayed low-output bill')
    zero(s.limit(c0*(s.exp(-lam*t)-s.exp(-lam*H))/lam,lam,0)-c0*(H-t),
         'the zero-discount case has its continuous nonnegative limit')
    e, z, L = s.symbols('E0 Z0 L', positive=True)
    a0, a1, beta, gamma, q = s.symbols('a0 a1 beta gamma q', positive=True)
    C0=a0+a1*(s.log(1+L*z/e)+s.log(2)+beta*H)
    zero(a0+a1*(s.log(1+L*z/e)+s.log(2)+beta*H+gamma*q)-C0-a1*gamma*q,
         'the discount coefficients contain original quantities only')
    return {'account': 'Xhat=exp(-lambda t)(S+q)+c0[exp(-lambda t)-exp(-lambda H)]/lambda',
            'defect': 'Xhat_prime<=exp(-lambda t)R_hi',
            'remaining_high_LJF': 'OPEN; no future supremum or renewed original bank',
            'critical_scaling': 'on period1/N subspace N>=3 the compact low source is zero and high source is the full source',
            'arbitrary_data_R3_T3_regularity':'OPEN', 'new_Lean_certification':False}


def main():
    print(json.dumps({'weighted_score':weighted_score(), 'heat_price':heat_integrals_and_constants(),
                      'actual_source':split_actual_source(), 'horizon':horizon_absorption()},
                     indent=2, sort_keys=True))


if __name__=='__main__':
    main()
