"""Rotating strain-frame comparison with an actual unforced NS test.

The PDE comparison and local interval transfer remain analytic. The
checker verifies its exact matrix identities and the complete canonical
pressure/viscous jets of a smooth three-dimensional periodic datum.
No original-data rotation payment or arbitrary-data regularity is proved.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
from helicity_renewal import f, Q, modes
from solenoidal_geometric_cost import harmonic
from cyclic_pressure_history import velocity_time_jets


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr, label):
    need(s.expand(expr) == 0, label)


def matrix_zero(mat, label):
    for q in mat:
        zero(q, label)


def seed():
    h = lambda k: harmonic(k)
    c = lambda k: harmonic(k, 'cos')
    x, y, z, zz = (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 2)
    return [f.add(f.scale(-1, f.mul(h(x), c(z))), f.scale(-1, h(y)),
                  h(zz), f.scale(-2, h(z))),
            f.add(f.scale(-2, f.mul(h(y), c(z))), h(x)),
            f.add(f.mul(c(x), h(z)), f.scale(2, f.mul(c(y), h(z))))]


def main():
    # An orthonormal eigenframe is used only to check the invariant identity.
    a, b, c, lam, g1, g2 = s.symbols('a b c lam g1 g2', real=True)
    xi, e = s.Matrix([a, b, c]), s.Matrix([0, 0, 1])
    common = s.diag(lam-g1, lam-g2, lam)
    alpha = xi.dot(common*xi)
    reaction = -e.dot(common*xi-alpha*xi)
    zero(reaction+c*(g1*a*a+g2*b*b)-c*lam*(xi.dot(xi)-1),
         'common longitudinal stretching cancels; the two transverse gaps contract')
    T = s.Matrix([[s.Symbol('t00'), s.Symbol('t01'), s.Symbol('t02')],
                  [s.Symbol('t01'), s.Symbol('t11'), s.Symbol('t12')],
                  [s.Symbol('t02'), s.Symbol('t12'), s.Symbol('t22')]])
    zero(-e.dot(T*xi-xi.dot(T*xi)*xi)+(e-c*xi).dot(T*xi),
         'the spatial strain error couples only to the transverse direction')
    zero((e-c*xi).dot(e-c*xi)-(1-c*c)-c*c*(xi.dot(xi)-1),
         'the error has angular size sqrt(1-c^2) for unit directions')
    gap, force, v = s.symbols('gap force v', positive=True)
    zero(-c*gap*v*v+force*v-(-c*gap*v*v/2+force**2/(2*c*gap)
                           -c*gap*(v-force/(c*gap))**2/2),
         'half the favorable gap pays the linear rotation and strain errors')
    theta = s.Symbol('theta')
    zero(1-c*c-(1+c)*(1-c), 'gap damping acts on the angle stock theta=1-c')

    u = seed()
    f.equal(f.trace(f.jac(u)), {}, 'the whole initial field is solenoidal')
    need(s.Matrix(modes(u)).rank() == 3, 'the complete datum spans three spatial directions')
    jets, pressures = velocity_time_jets(u, Q(1), 2)
    evaluate = lambda q: s.Rational(f.evaluate(q))
    mat = lambda rows: s.Matrix([[evaluate(q) for q in row] for row in rows])
    vec = lambda fields: s.Matrix([evaluate(q) for q in fields])
    B = mat(f.jac(u)); S = (B+B.T)/2; O = (B-B.T)/2
    B1 = mat(f.jac(jets[1])); S1 = (B1+B1.T)/2
    lapB = mat(f.jac([f.lap(q) for q in u])); lapS = (lapB+lapB.T)/2
    P = mat(f.hess(pressures[0]))
    w, w1 = vec(f.curl(u)), vec(f.curl(jets[1]))
    need(vec(u) == s.zeros(3, 1), 'the physical receiver is initially stationary')
    need(mat(f.jac(f.curl(u))) == s.zeros(3), 'no hidden initial vorticity-gradient term')
    need(S == s.diag(-1, -2, 3) and w == 2*e,
         'perfect alignment with the simple maximum-strain eigenvector')
    need(P == s.Matrix([[-s.Rational(4, 3), 0, s.Rational(6, 5)],
                        [0, -s.Rational(13, 3), 0],
                        [s.Rational(6, 5), 0, -s.Rational(19, 3)]]),
         'the full nonlocal canonical pressure is fixed by the actual datum')
    matrix_zero(S1+S*S+O*O+P-lapS,
                'the physical strain equation keeps pressure, viscosity and vorticity rotation')
    need(lapS == s.Matrix([[2, 0, -3], [0, 4, 0], [-3, 0, -6]]),
         'the complete viscous frame term')
    need(w1 == s.Matrix([0, -6, 4]), 'actual vorticity grows and turns at positive viscosity')
    e1 = s.Matrix([S1[0, 2]/4, S1[1, 2]/5, 0])
    xi1 = (s.eye(3)-e*e.T)*w1/2
    need(e1 == s.Matrix([-s.Rational(21, 20), 0, 0])
         and xi1 == s.Matrix([0, -3, 0]), 'the actual strain frame and vorticity direction turn differently')
    zero((e1-xi1).dot(e1-xi1)-s.Rational(4041, 400),
         'the actual perfect-alignment stock is born at second order')
    A, nu = s.symbols('A nu', positive=True)
    fullS1 = A**2*(-S*S-O*O-P)+nu*A*lapS
    viscous_w = vec(f.curl([f.lap(q) for q in u]))
    nonlinear_w = w1-viscous_w
    need(viscous_w == s.Matrix([0, -6, -2])
         and nonlinear_w == s.Matrix([0, 0, 6]), 'viscous turning and nonlinear stretching are separated exactly')
    fullw1 = A**2*nonlinear_w+nu*A*viscous_w
    e_rate = s.Matrix([fullS1[0, 2]/(4*A), fullS1[1, 2]/(5*A), 0])
    xi_rate = (s.eye(3)-e*e.T)*fullw1/(2*A)
    zero((e_rate-xi_rate).dot(e_rate-xi_rate)
         -(3*A/s.Integer(10)+3*nu/s.Integer(4))**2-9*nu**2,
         'the full amplitude and positive-viscosity angle-production formula')
    dilation = s.Symbol('dilation', positive=True)
    # Strain gaps scale quadratically and their physical force scales quartically.
    zero(((dilation**4*force)**2/(dilation**2*gap)**3)/dilation**2
         -force**2/gap**3, 'the rotation action is critical, not a positive-power gain')
    print(json.dumps({
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'comparison': '(L+a)theta <= (||S-Sbar||op+|e_prime|)^2/(2 c0 gap), a=c0(1+c0)gap/2, while xi.e>=c0>0',
        'L': 'partial_t+(u-2nu grad log|omega|).grad-nu Delta, on omega nonzero',
        'physical_eigenframe': 'e_prime=(lambda1 Id-Sbar)^(-1)_perp P_perp(nu Delta S-Hess p-O^2)e along the actual material receiver',
        'scope': 'common stretching is retained; boundary data, simple positive gap and the hemisphere condition must be justified',
        'full_mode_counts': [len(modes(q)) for q in jets],
        'canonical_pressure_mode_counts': [len(p) for p in pressures],
        'physical_S0': str(S), 'physical_pressure_Hessian': str(P),
        'e_prime_A1_nu1': str(e1), 'xi_prime_A1_nu1': str(xi1),
        'actual_angle_second_derivative': '(3A/10+3nu/4)^2+9nu^2 >0',
        'actual_magnitude_rate': '2A(3A-nu)>0 when 3A>nu',
        'unpaid': 'rotation/strain-variation action at the required spatial scales, plus incoming boundaries and gap degeneracy; no original-data price',
        'power_gain': 'none proved: favorable common-gap contraction is a conditional geometric gain; the remaining action is scaling-critical',
        'analytic_not_checked': 'direction PDE, maximum-principle comparison, local actual-solution interval, smooth eigenbranch and amplitude homogeneity',
        'new_Lean_or_arbitrary_data_payment': False,
    }, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
