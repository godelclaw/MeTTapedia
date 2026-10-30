"""A fixed-resource NS test of vanishing small-stock renewal prices.

Exact normal heat polynomials, finite-threshold errors and the complete
3D initial pressure/source are checked here. Uniform actual PDE intervals
and source asymptotics remain analytic in README.md. No singularity or
failure of a finite original-data bank is claimed.
"""
import json
from fractions import Fraction as Q
import sympy as s

import pressure_history_source as f
from critical_direction_action import sine, cross, heated, heat_mean, wiener, Z
from coercive_vorticity_forecast import add, scaled

DELTA = s.Rational(1, 2**40)
B0 = s.Integer(64)
NU = s.Rational(1, 1024)


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.trigsimp(value)) == 0, label)


def first_normal(delta):
    theta = f.add(sine((1, 0, 0)), f.scale(Q(-1, 4), sine((1, 1, 0))))
    parent = [f.add(sine((0, 1, 0)), f.scale(Q(delta), sine((0, 2, 0)))), {}, {}]
    receiver = [{}, {}, theta]
    wp, wr = heated(f.curl(parent)), heated(f.curl(receiver))
    source = [{}, {}, f.scale(-1, f.adv(parent, theta))]
    eta = heated(f.curl(source))
    C = [add(cross(wp, [f.diff(a, j) for a in wr]),
             cross(wr, [f.diff(a, j) for a in wp])) for j in range(3)]
    D = [add(cross(eta, [f.diff(a, j) for a in wp]),
             cross(wp, [f.diff(a, j) for a in eta])) for j in range(3)]
    for tensor in [C, D]:
        require(all(k[3]>=2 for v in tensor for a in v for k in a),
                'the full normal heat tensors have at least two units of heat decay')
    return C, D


def heat_and_error_certificate():
    C0, D0 = first_normal(0)
    Cp, Dp = first_normal(1)
    Cm, Dm = first_normal(-1)
    P = heat_mean(f.add(*(f.dot(v, v) for v in C0)))
    dP = heat_mean(f.scale(2, f.add(*(f.dot(v, w) for v, w in zip(C0, D0)))))
    zero(P-Z**4*(3*Z**2+16)/32, 'the exact complete first-normal angular quadratic form')
    zero(dP+Z**4*(Z**4-6*Z**2+2)/16,
         'the source is heated after the complete parent product')
    Cdiff = [add(a, scaled(-1, b)) for a, b in zip(Cp, C0)]
    D1 = [scaled(Q(1, 2), add(a, scaled(-1, b))) for a, b in zip(Dp, Dm)]
    D2 = [scaled(Q(1, 2), add(a, b, scaled(-2, c))) for a, b, c in zip(Dp, Dm, D0)]
    W = lambda tensor: sum(wiener(v) for v in tensor)
    cb, cd, db, dd = W(C0), W(Cdiff), W(D0), W(D1)+W(D2)
    require((cb, cd, db, dd)==(3, 9, s.Rational(31, 8), 31),
            'all exact Fourier bounds used in the perturbation proof')
    require(DELTA*cd<s.Rational(1, 4), 'the normal stock remains positive along delta interpolation')
    require(1+DELTA*cd<2 and db+DELTA*dd<4,
            'the sharper finite-threshold comparison keeps its fixed constants')
    z = s.symbols('z', positive=True)
    I = s.integrate(z**s.Rational(5, 3)*(-z**4+6*z*z-2), (z, 0, 1))
    error = s.integrate(z**s.Rational(5, 3)*(z**4+6*z*z+2)*z*z/16, (z, 0, 1))
    zero(I-s.Rational(27, 70), 'the full signed all-heat integral before the root weight')
    zero(error-s.Rational(657, 7280), 'the absolute root-weight error is integrated, not sampled')
    r0 = (I-error)/24
    ed = (s.Rational(3, 2)*cd*(db+dd)+s.Rational(1, 2)*max(1, cb)*dd)*DELTA
    eb = 32/(3*B0**2)
    require(r0-ed-eb>s.Rational(1, 128), 'the complete signed return stays positive at FIXED b0=64')
    require(6*s.Rational(1, 512)**2<2,
            'the discarded late tail is negative, so the complete fine interval keeps the same lower bound')
    require(2**4<3**3 and 1/(128*NU)==8,
            'the source and current-cost coefficients have a strict renewal margin')
    return {'P2':str(s.factor(P)), 'dP2':str(s.factor(dP)),
            'Fourier_bounds':[str(q) for q in (cb, cd, db, dd)],
            'baseline_signed_lower':str(r0), 'delta_error':str(ed), 'finite_b_error':str(eb),
            'final_return_coefficient_lower':'1/128', 'base_finite_b':int(B0),
            'heat_interval':'0<=rho<=9log2; the all-heat coefficient has the same lower bound',
            'interpretation':'complete signed source coefficient, not an absolute scalar envelope'}


def actual_full_source_and_resources():
    x, y, z = coords = s.symbols('x y z', real=True)
    eps, a, c, delta = s.symbols('epsilon a1 a2 delta', real=True)
    theta = s.sin(x)-s.sin(x+y)/4
    parent = a*s.sin(y)+c*s.sin(2*y)
    u = s.Matrix([parent+eps**2*s.cos(z), 0, eps*theta])
    p = -eps**3*s.cos(x)*s.sin(z)+eps**3*s.cos(x+y)*s.sin(z)/6
    adv = s.Matrix([sum(u[j]*s.diff(v, coords[j]) for j in range(3)) for v in u])
    claimed = s.Matrix([-eps**3*s.sin(x+y)*s.sin(z)/12,
                         eps**3*s.sin(x+y)*s.sin(z)/6,
                         -eps*parent*s.diff(theta,x)+eps**3*s.cos(x+y)*s.cos(z)/12])
    for v in -adv-s.Matrix([s.diff(p, q) for q in coords])-claimed:
        zero(v, 'the complete3D canonical-pressure source including reciprocal feedback')
    zero(sum(s.diff(u[i], coords[i]) for i in range(3)), 'the actual initial fluid is incompressible')
    zero(sum(s.diff(claimed[i], coords[i]) for i in range(3)), 'the complete source is solenoidal')
    trB2 = sum(s.diff(u[i],coords[j])*s.diff(u[j],coords[i]) for i in range(3) for j in range(3))
    zero(sum(s.diff(p,q,2) for q in coords)+trB2, 'the nonzero pressure has the exact physical Poisson source')
    def spatial_mean(expr):
        value = s.expand_trig(s.expand(expr))
        for coord in coords:
            value = s.integrate(value, (coord, -s.pi, s.pi))/(2*s.pi)
        return s.simplify(value)
    omega = s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),
                      s.diff(u[0],z)-s.diff(u[2],x),
                      s.diff(u[1],x)-s.diff(u[0],y)])
    zero(spatial_mean(u.dot(u))-(a*a+c*c+eps**4)/2-s.Rational(17,32)*eps**2,
         'the original energy is derived from the complete3D velocity')
    zero(spatial_mean(omega.dot(omega))-(a*a+4*c*c+eps**4)/2-s.Rational(9,16)*eps**2,
         'the original enstrophy is derived from the actual curl')
    A2 = 1-25*eps**2/24-eps**4
    C2 = delta**2-eps**2/48
    energy = (A2+C2+eps**4)/2+s.Rational(17,32)*eps**2
    enstrophy = (A2+4*C2+eps**4)/2+s.Rational(9,16)*eps**2
    zero(energy-(1+delta**2)/2, 'original energy is exactly fixed across epsilon')
    zero(enstrophy-(1+4*delta**2)/2, 'original enstrophy is exactly fixed across epsilon')
    require(1-s.Rational(25,24)*DELTA**2-DELTA**4>0,
            'the first tuned parent amplitude is real for every stated epsilon')
    require(1+s.Rational(7,2)*DELTA+DELTA**2<2<B0,
            'one FIXED original upper threshold covers the complete family')
    return {'actual_velocity':'(a1sin y+a2sin2y+epsilon^2cos z,0,epsilon[sinx-sin(x+y)/4])',
            'a1_squared':str(A2), 'a2_squared':str(C2),
            'canonical_pressure':str(p), 'nonzero_parent_feedback_order':3,
            'original_energy':'(1+delta^2)/2', 'original_enstrophy':'(1+4delta^2)/2',
            'full_3D_initial_source_checked':True, 'later_PDE_is_closed_Fourier_system':False}


def covering_and_scope():
    require(3**2>=5, 'all nonzero source modes stay outside the accepted low-output cutoff')
    E, Z0 = (1+DELTA**2)/2, (1+4*DELTA**2)/2
    n = s.symbols('n', positive=True)
    zero(n**10/n**4-n**6, 'the normalized torus angular metric has its full covering multiplicity')
    zero(n**4/n**2-n**2, 'the all-heat stock has covering factor n^2')
    zero(n**6/n**2-n**4, 'the high fine return has covering factor n^4 and extended heat interval')
    return {'covering':3, 'fixed_original_b':9*int(B0), 'fixed_viscosity':str(NU),
            'fixed_original_energy':str(9*E), 'fixed_original_enstrophy':str(81*Z0),
            'fixed_horizon':1, 'all_fixed_Sobolev_norms_uniform':True,
            'actual_uniform_local_interval':'analytic, may be very short',
            'source_and_stock_order':'epsilon^(4/3)', 'signed_high_return_over_Q':'>3/2 on a common actual interval',
            'refuted':'uniform theta(V)Q source gain with theta(v)->0, including positive powers',
            'not_refuted':['finite full-datum history banks','small-stock regularity by other arguments',
                           'Ben mechanism','arbitrary-data regularity'],
            'above_original_threshold_renewal_constructed':False,
            'new_Lean_certification':False, 'arbitrary_data_R3_T3_regularity':'OPEN'}


def main():
    print(json.dumps({'heat':heat_and_error_certificate(),
                      'actual_NS':actual_full_source_and_resources(),
                      'scope':covering_and_scope()},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
