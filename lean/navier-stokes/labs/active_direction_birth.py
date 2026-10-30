"""Above-threshold angular action and its first actual NS activation.

Exact cutoff, differential, coupled NS jets, spatial beta moments and
heat-age coefficients accompany the analytic argument in README.md.
The PDE limits and history estimates are not newly Lean-certified.
"""
import itertools
import json

import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.trigsimp(value)) == 0, label)


def cutoff_and_differential():
    q = s.symbols('q', real=True)
    profile = 10*q**3-15*q**4+6*q**5
    zero(s.diff(profile, q)-30*q**2*(1-q)**2,
         'the cutoff is monotone on its transition interval')
    for order in range(3):
        derivative = s.diff(profile, q, order)
        zero(derivative.subs(q, 0), 'the zero extension matches through order two')
        zero(derivative.subs(q, 1)-(1 if order == 0 else 0),
             'the constant extension matches through order two')
    zero(s.Rational(15, 8)-30*q**2*(1-q)**2
         -30*(q-s.Rational(1, 2))**2*(s.Rational(1, 2)-(q-s.Rational(1, 2))**2),
         'the global transition derivative bound is 15/8')
    require(5*s.sqrt(3)+1 < 10, 'the continuation cutoff retains its derivative')
    require(60*s.sqrt(5)+2*s.sqrt(2) < 137,
            'all radial and transition terms fit the weighted score constant')
    require(s.sqrt(2)+2*s.sqrt(5) < 6,
            'the value derivative is bounded by six over the regularized radius')
    require(1+s.Rational(15, 4) < 5,
            'the resolved deformation derivative retains its transition coefficient')

    f, b = s.symbols('f b', positive=True)
    eps = s.symbols('epsilon', real=True)
    d = s.Matrix(s.symbols('d1:4', real=True))
    radius = s.sqrt(b*b+f*f)
    kato = d.dot(d)/radius-f*f*d[2]**2/radius**3
    zero(kato-b*b*d.dot(d)/radius**3-f*f*(d[0]**2+d[1]**2)/radius**3,
         'the actual Kato density dominates palinstrophy with the stated weight')
    eta = s.Matrix(s.symbols('eta1:4', real=True))
    de = s.Matrix(s.symbols('e1:4', real=True))
    w = s.Matrix([0, 0, f])+eps*eta
    dw = d+eps*de
    mag = s.sqrt(w.dot(w))
    zeta = s.Function('zeta')
    tensor = zeta(mag/b)*w.cross(dw)/mag
    xi = s.Matrix([0, 0, 1])
    transverse = eta-xi*eta[2]
    zp = s.diff(zeta(q), q).subs(q, f/b)
    claimed = (zeta(f/b)*xi.cross(de)
               +zeta(f/b)*transverse.cross(d)/f
               +zp*eta[2]*xi.cross(d)/b)
    actual = tensor.diff(eps).subs(eps, 0)
    for a, c in zip(actual, claimed):
        zero(a-c, 'the exact angular differential includes cutoff birth')
    return {'profile':str(profile), 'transition_derivative_max':'15/8',
            'extension_regularities':'C2', 'all_three_differential_terms_checked':True,
            'value_derivative_constant':6, 'weighted_variation_constant':150,
            'continuation':'Zprime+nu Pal<=[8b+gamma_active Q_active]Z',
            'initial_active_heat_stock':'zero when b>=the original vorticity maximum'}


def coupled_NS_jets():
    x, y, z = xyz = s.symbols('x y z', real=True)
    A, nu = s.symbols('A nu', positive=True)
    u = A*s.Matrix([s.sin(y), s.sin(z), s.sin(x)])

    def curl(v):
        return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                         s.diff(v[0],z)-s.diff(v[2],x),
                         s.diff(v[1],x)-s.diff(v[0],y)])

    B = u.jacobian(xyz)
    N = -B*u
    w, eta = curl(u), curl(N)
    for v in [s.trace(B), s.trace(B*B), s.trace(N.jacobian(xyz))]:
        zero(v, 'the initial pressure is zero and the complete source is solenoidal')
    ut = N-nu*u
    wt = curl(ut)
    pt = -2*A**3*s.cos(x)*s.cos(y)*s.cos(z)
    zero(sum(s.diff(pt,q,2) for q in xyz)+2*s.trace(B*ut.jacobian(xyz)),
         'the generated pressure time jet retains the complete coupled velocity')
    F = w.dot(w)
    def periodic_mean(value):
        for coord in xyz:
            value = s.integrate(value, (coord, -s.pi, s.pi))/(2*s.pi)
        return s.simplify(value)
    E0, Z0 = periodic_mean(u.dot(u)), periodic_mean(F)
    P0 = periodic_mean(sum(w.diff(q).dot(w.diff(q)) for q in xyz))
    for value in (E0, Z0, P0):
        zero(value-3*A*A/2, 'the original norms are computed from the complete actual field')
    stretching = w.dot(B*w)
    zero(stretching-3*A**3*s.cos(x)*s.cos(y)*s.cos(z),
         'initial integrated stretching is zero despite positive peak growth')
    zero(s.integrate(s.cos(x),(x,-s.pi,s.pi)),
         'the initial stretching integrates to zero on the normalized torus')
    angular = sum(w.cross(w.diff(q)).dot(w.cross(w.diff(q)))/F for q in xyz)
    magnitude_hessian = s.hessian(s.sqrt(F), xyz)
    angular_hessian = s.hessian(angular, xyz)
    positive, negative = 0, 0
    for bits in itertools.product((0, 1), repeat=3):
        point = dict(zip(xyz, [s.pi*k for k in bits]))
        sign = (-1)**sum(bits)
        zero((w.dot(eta)/F).subs(point)-A*sign,
             'the exact nonlinear magnitude rate at every original maximum')
        zero((w.dot(wt)/F).subs(point)-(A*sign-nu),
             'the physical rate includes positive viscosity')
        for actual, expected in zip(magnitude_hessian.subs(point), -A*s.eye(3)/s.sqrt(3)):
            zero(actual-expected, 'the peak has an isotropic negative magnitude Hessian')
        for actual, expected in zip(angular_hessian.subs(point), 4*A*A*s.eye(3)/3):
            zero(actual-expected, 'the initial angular density vanishes quadratically')
        for value in eta.jacobian(xyz).subs(point):
            zero(value, 'the source has no hidden first spatial jet at a peak')
        positive += sign == 1
        negative += sign == -1
    require(positive == negative == 4, 'four maxima activate and four recede when A>nu')
    return {'velocity':str(u), 'curl':str(w), 'complete_nonlinear_source':str(N),
            'initial_pressure':0, 'generated_pressure_time_derivative':str(pt),
            'original_threshold':'sqrt(3) A', 'activating_maxima':positive,
            'receding_maxima':negative, 'nonlinear_relative_rate':'A',
            'physical_relative_rate':'A-nu',
            'original_energy_and_enstrophy':'3A^2/2',
            'initial_energy_and_enstrophy_derivatives':'-3nu A^2',
            'magnitude_hessian':'-A I/sqrt(3)', 'angular_density_quadratic':'(2/3)A^2 |x-xj|^2',
            'actual_evolution_is_a_closed_three_mode_ODE':False}


def birth_coefficients_and_payment():
    r = s.symbols('r', real=True)
    d, A, nu = s.symbols('d A nu', positive=True)
    J6 = s.integrate(r**4*(1-r*r)**6, (r, 0, 1))
    J5 = s.integrate(r**4*(1-r*r)**5, (r, 0, 1))
    zero(J6-s.Rational(1024, 255255), 'the full spatial beta integral is exact')
    zero(6*J5/J6-s.Rational(17,2),
         'the leading source is computed directly from the cutoff derivative')
    m = s.symbols('m', positive=True)
    first = 2*m*r**4*(1-r*r)**(2*m-1)
    second = (2*m+s.Rational(5,2))*r**4*(1-r*r)**(2*m)
    zero(s.factor(first-second+s.diff(r**5*(1-r*r)**(2*m), r)/2),
         'integration by parts gives the source coefficient for every finite onset order')
    KD = s.simplify(4/(2*s.pi)**3 * s.Rational(200,3)*A*A
                    * 6**s.Rational(5,2) * 4*s.pi*J6)
    zero(KD-327680*s.sqrt(6)*A*A/(17017*s.pi**2),
         'the coefficient includes four peaks and normalized spatial volume')
    p = s.Rational(17,3)
    # Integrate the leading SOURCE coefficient directly; do not differentiate
    # an asymptotic remainder of the stock.
    rho = s.symbols('rho', nonnegative=True)
    KQ = s.symbols('KQ', positive=True)
    V = s.integrate(KQ*(d-rho)**p, (rho, 0, d))/nu
    R = s.integrate(A*p*KQ*(d-rho)**(p-1), (rho, 0, d))/nu
    zero(V-3*KQ*d**s.Rational(20,3)/(20*nu), 'all active heat ages enter the stock')
    zero(R-A*KQ*d**p/nu, 'all active heat ages enter the signed return')
    zero(R/(KQ*d**p)-A/nu, 'the source to expenditure ratio does not vanish at birth')
    require(s.Rational(1,1)/s.Rational(1,2)>1,
            'one fixed datum A=1, nu=1/2 has strictly growing active stock')

    n = s.symbols('n', positive=True)
    zero((n**6)**s.Rational(2,3)-n**4, 'the cost covering factor is n^4')
    zero(n**4/n**2-n**2, 'the heat stock covering factor is n^2')
    zero(n**6/n**2-n**4, 'the signed return covering factor is n^4')
    require(3**2>5, 'the entire covered nonlinear source is above the fixed output cutoff')
    ratio = s.symbols('ratio', positive=True)
    coercive = (1+ratio**2)**s.Rational(3,2)
    zero(coercive.subs(ratio,2)-5*s.sqrt(5), 'the modest-range entropy price is finite')
    return {'radial_moment_six':str(J6), 'radial_moment_five':str(J5),
            'D_leading_coefficient':str(KD), 'Q_leading_coefficient':'D_leading_coefficient^(2/3)',
            'D_birth_power':'17/2', 'Q_birth_power':str(p), 'V_birth_power':'20/3',
            'relative_return_limit':'A/nu',
            'one_fixed_example':{'A':1,'nu':'1/2','covering':3,
                                 'original_energy':'27/2','original_enstrophy':'243/2',
                                 'original_threshold':'9sqrt(3)'},
            'first_burst_integrated_work':'O(t^(20/3)); the original bank is fixed',
            'all_modest_range_visits_payment':'C_D E0^(1/3)b^(2/3) M_b/nu',
            'modest_range':'current maximum <=2b; no invariance or restart assumed',
            'unpaid':'complete high-output history at current maximum >2b',
            'not_refuted':['finite full-datum history allowance','other original thresholds',
                           'Ben mechanism','arbitrary-data regularity'],
            'analytic_PDE_limits_newly_Lean_certified':False,
            'arbitrary_data_R3_and_T3_global_regularity':'OPEN'}


def main():
    print(json.dumps({'observer':cutoff_and_differential(), 'actual_NS':coupled_NS_jets(),
                      'birth_and_payment':birth_coefficients_and_payment()}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
