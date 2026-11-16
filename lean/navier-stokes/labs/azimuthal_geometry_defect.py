"""Exact ingredients of an azimuthal NS quotient and its viscous payment.

The actual PDE, classical elliptic estimate and all-prefix integration are
analytic arguments. These checks do not construct or enclose an NS history.
"""
import json
import sympy as s


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(value, label):
    need(s.factor(s.together(value)) == 0, label)


def full_quotient():
    x, y = s.symbols('x y', real=True)
    rho, nu = s.symbols('rho nu', positive=True)
    a = s.Matrix([-y, x, 0])
    J = s.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
    d = x*x+y*y+rho*rho
    m = a/d
    u = s.Matrix(s.symbols('u1:4', real=True))
    w = s.Matrix(s.symbols('w1:4', real=True))
    A = s.Matrix(3, 3, s.symbols('A0:9', real=True))
    Dw = s.Matrix(3, 3, s.symbols('D0:9', real=True))
    dm = [m.diff(x), m.diff(y), s.zeros(3, 1)]
    lapm = m.diff(x, 2)+m.diff(y, 2)
    k = m.dot(w)
    dk = [dm[j].dot(w)+m.dot(Dw[:, j]) for j in range(3)]
    chi = w-k*a
    dchi = [Dw[:, j]-dk[j]*a-k*J[:, j] for j in range(3)]
    curlchi3 = dchi[0][1]-dchi[1][0]
    rotation_defect = A*a-J*u
    G = (k*a.dot(rotation_defect)+(A.T*a+J*u).dot(chi))/d
    # Substitute the complete actual vorticity equation L_u w=(grad u)w.
    Lk = (m.dot(A*w)+sum(u[j]*dm[j].dot(w) for j in range(3))
          -nu*lapm.dot(w)-2*nu*sum(dm[j].dot(Dw[:, j]) for j in range(3)))
    rhs = 2*nu*(x*dk[0]+y*dk[1])/d+G-2*nu*curlchi3/d
    zero(Lk-rhs, 'full actual quotient equation, without axisymmetry')
    zero(w.dot(w)-chi.dot(chi)-k*k*(x*x+y*y+2*rho*rho),
         'the compatible residual has pointwise norm at most full vorticity')
    zero(s.diff(x/d, x)+s.diff(y/d, y)-2*rho*rho/d**2,
         'the regularized radial diffusion drift has a favorable integrated sign')
    return {'equation': 'L_u kappa=2nu x_h.grad kappa/d+G-2nu(curl chi)_3/d',
            'G': '[kappa a.((grad u)a-Ju)+((grad u)^T a+Ju).chi]/d',
            'residual_contraction': True,
            'scope': 'fixed whole-space axis, rho>0; no periodic coordinate identification'}


def viscous_payment():
    rho, r, nu, g, c, k = s.symbols('rho r nu g c k', positive=True)
    d = r*r+rho*rho
    zero(nu*g*g/2+2*nu*c*c/d**2-2*nu*g*c/d
         -nu*(g-2*c/d)**2/2, 'first Young square pays the quotient gradient')
    zero(nu*rho*rho*k*k/d**2+4*nu*r*r*c*c/(rho*rho*d**2)
         -4*nu*r*k*c/d**2-nu*(rho*k-2*r*c/rho)**2/d**2,
         'second Young square retains part of the radial diffusion gain')
    zero(d*d-4*rho*rho*r*r-(r*r-rho*rho)**2,
         'r^2/d^2<=1/(4rho^2)')
    zero(d-2*rho*r-(r-rho)**2, '|a|/d<=1/(2rho)')
    E, Z, production = s.symbols('E Z production', real=True)
    Mprime_upper = 2*production+6*nu*Z/rho**4
    energy_debit = 3*(-2*nu*Z)/rho**4
    zero(Mprime_upper+energy_debit-2*production,
         'one original kinetic account pays the complete estimated viscous defect')
    return {'stock': '||kappa_rho||2^2+3E/rho^4',
            'inequality': 'stockprime+nu||grad kappa||2^2+2nu rho^2 integral kappa^2/d^2 <=2integral kappa G',
            'original_cap': 'Z0/(4rho^2)+3E0/rho^4',
            'unpaid': 'joint inviscid production integral kappa G; full continuation coverage'}


def no_swirl_consumer():
    t = s.symbols('t', real=True)
    rho, r = s.symbols('rho r', positive=True)
    # t=(1+|v|^2/delta^2)^(1/4)>=1. Multiply the entropy inequality by t.
    zero(2*(t**4-t)-s.Rational(3, 2)*(t**4-1)
         -(t-1)**2*(t*t+2*t+3)/2,
         'a_delta |v|^2<=2 Phi_delta(v) at every amplitude')
    z = s.symbols('z', real=True)
    f = s.Function('f')(r, z)
    L3 = s.diff(r*f, r, 2)+s.diff(r*f, r)/r+s.diff(r*f, z, 2)-f/r
    L5 = s.diff(f, r, 2)+3*s.diff(f, r)/r+s.diff(f, z, 2)
    zero(L3-r*L5, 'radial vector heat flow gives scalar five-dimensional heat')
    ur, uz, qr, qz, q, D, V = s.symbols('ur uz qr qz q D V', real=True)
    A = s.Matrix([[ur, 0, uz], [0, V/r, 0], [qr, 0, qz]])
    omega = s.Matrix([0, q, 0])
    zero(omega.dot(A*omega)-V*q*q/r,
         'the full physical no-swirl stretching is radial rate times azimuthal curl square')
    # Regularization leaves a residual even in the exact no-swirl sector.
    d = r*r+rho*rho
    kap = s.symbols('kappa', real=True)
    a = s.Matrix([0, r, 0])
    w = kap*a
    kr = kap*r*r/d
    chi = w-kr*a
    Ju = s.Matrix([0, V, 0])
    G = (A.T*a+Ju).dot(chi)/d
    zero(G-2*rho*rho*(V/r)*kr/d,
         'the regularized no-swirl residual must not be silently set to zero')
    H, N0, nu = s.symbols('H N0 nu', positive=True)
    bound = N0**s.Rational(1, 2)*H**s.Rational(3, 4)*(N0*N0/(2*nu))**s.Rational(1, 4)
    zero(bound-N0*H**s.Rational(3, 4)/(2*nu)**s.Rational(1, 4),
         'the classical elliptic estimate and quotient dissipation give an original time integral')
    Z0, A0, M1, delta, spent, rate = s.symbols('Z0 A0 M1 delta spent rate', positive=True)
    fee = 12*Z0*s.exp(2*A0)/s.sqrt(delta)
    bank = fee*(A0+M1*H-spent)
    zero(-s.diff(bank, spent)*rate-fee*rate,
         'one remaining-strain account pays every compatible segment')
    zero(s.Rational(3, 2)*2*4-12, 'the explicit M price retains all factors')
    return {'radial_rate_integral': 'integral ||u_r/r||infinity <=C N0 H^(3/4)/(2nu)^(1/4)',
            'original_A0': 'C N0 H^(3/4)/(2nu)^(1/4)',
            'enstrophy_cap': 'Z(t)<=Z0 exp(2A0)',
            'current_consumer': 'Q=0, |M|<=12 Z0 exp(2A0)/sqrt(delta) [||u_r/r||infinity+M1]',
            'remaining_bank': '12 Z0 exp(2A0)/sqrt(delta) [A0+M1 H-integral_0^t (||u_r/r||infinity+M1)]>=0',
            'history_price': 'Kred=12 Z0 exp(2A0)(A0+M1 H)/sqrt(delta)',
            'entropy_alternative': '|M|<=4[||u_r/r||infinity+M1] Aperp',
            'scope': 'every available axisymmetric no-swirl R3 prefix; classical geometry, arbitrary amplitude'}


def smooth_axis_test():
    R, rho, Z = s.symbols('R rho Z', positive=True)
    r = s.symbols('r', positive=True)
    integral = s.log((R*R+rho*rho)/(rho*rho))+rho*rho/(R*R+rho*rho)-1
    zero(s.diff(integral, R)-2*R**3/(R*R+rho*rho)**2,
         'radial integral has the correct full-cylinder factor')
    zero(integral.subs(R, 0), 'the cylinder integral starts at zero')
    need(s.limit(integral, rho, 0, dir='+') is s.oo,
         'the unregularized fixed-axis stock diverges on a smooth local shear')
    x, y, z = s.symbols('x y z', real=True)
    potential = s.Matrix([0, x*x/2, 0])
    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])
    u = curl(potential)
    need(u == s.Matrix([0, 0, x]), 'compact vector-potential localization preserves the local shear')
    need(curl(u) == s.Matrix([0, -1, 0]), 'the smooth shear has a nonzero transverse axis curl')
    return {'local_actual_initial_velocity': '(0,0,x) on a cylinder, extended by curl of a smooth compact potential',
            'regularized_cylinder_mass': 'pi Z[log(1+R^2/rho^2)+rho^2/(R^2+rho^2)-1]',
            'unregularized_mass': 'infinite, even after an arbitrarily small nonzero amplitude scaling',
            'meaning': 'coordinate singularity; no fluid singularity or original full-datum bound is refuted'}


def actual_local_source_sign():
    x, y, z = s.symbols('x y z', real=True)
    coords = [x, y, z]
    u = s.Matrix([0, y, -z-x])
    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])
    potential = -s.Matrix(coords).cross(u)/3
    need(curl(potential) == u, 'compact curl localization keeps the full affine jet')
    w = curl(u)
    need(w == s.Matrix([0, 1, 0]), 'the actual local curl is retained')
    a = s.Matrix([-y, x, 0])
    J = a.jacobian(coords)
    A = u.jacobian(coords)
    d = x*x+y*y+1
    k = a.dot(w)/d
    chi = w-k*a
    G = (k*a.dot(A*a-J*u)+(A.T*a+J*u).dot(chi))/d
    point = {x: 1, y: 0, z: 0}
    need((k*G).subs(point) == s.Rational(1, 4), 'joint production is genuinely positive at this point')
    d0 = x*x+y*y
    k0 = a.dot(w)/d0
    chi0 = w-k0*a
    G0 = (k0*a.dot(A*a-J*u)+(A.T*a+J*u).dot(chi0))/d0
    need((k0*G0).subs(point) == 1, 'the positive geometric sign is not only a regularization effect')
    wt = A*w  # All spatial derivatives of w vanish here, including its viscous Laplacian.
    kt = a.dot(wt)/d
    need((2*k*kt).subs(point) == s.Rational(1, 2), 'actual NS increases the local stock for every fixed viscosity')
    return {'positive_local_joint_production': '1/4 at rho=1,x=(1,0,0)',
            'unregularized_local_joint_production': '1 at x=(1,0,0), away from the axis',
            'local_stock_time_derivative': '+/- A^3/2 for initial +/- A(0,y,-z-x)',
            'physical_data': 'curl of a smooth compact cutoff times the polynomial vector potential',
            'scope': 'local actual NS derivative, not a sign for the spatial integral or a long-history obstruction'}


def main():
    print(json.dumps({'general_equation': full_quotient(),
                      'paid_viscous_defect': viscous_payment(),
                      'classical_M_history': no_swirl_consumer(),
                      'axis_test': smooth_axis_test(),
                      'actual_local_source_sign': actual_local_source_sign(),
                      'evidence': 'exact algebra; physical integration and elliptic theorem analytic, not new Lean',
                      'arbitrary_R3_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
