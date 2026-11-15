#!/usr/bin/env python3
"""Fine-history birth from initially harmonic surrounding pressure.

Exact finite NS jets and filter/Newtonian coefficients are checked here.
Compact data, periodic Green remainders, stochastic PDE identification
and passage to positive time remain analytic, not Lean-certified.
"""
import hashlib
import json
from pathlib import Path

import sympy as s
import harmonic_strain_filter as hf

x = s.Matrix(s.symbols('x y z', real=True))
x0 = dict.fromkeys(x, 0)


def zero(value, label):
    entries = list(value) if isinstance(value, s.MatrixBase) else [value]
    if any(s.simplify(v) != 0 for v in entries):
        raise ArithmeticError(label)


def grad(f):
    return s.Matrix([s.diff(f, z) for z in x])


def lap(f):
    return sum(s.diff(f, z, 2) for z in x)


def curl(v):
    return s.Matrix([s.diff(v[2], x[1])-s.diff(v[1], x[2]),
                     s.diff(v[0], x[2])-s.diff(v[2], x[0]),
                     s.diff(v[1], x[0])-s.diff(v[0], x[1])])


def kernel_remainder():
    r, R, z = s.symbols('r R z', positive=True)
    k = 105*(R*R-z*z)**2/(32*s.pi*R**7)
    psi = 1/(4*s.pi*r)-s.integrate(k*z*z, (z, 0, r))/r-s.integrate(k*z, (z, r, R))
    positive = (R-r)**4*(16*R**3+29*R*R*r+20*R*r*r+5*r**3)/(64*s.pi*R**7*r)
    zero(psi-positive, 'compact Newtonian remainder is explicitly positive')
    zero(s.diff(r*r*s.diff(psi, r), r)/r**2-k.subs(z, r),
         'away from its contact mass, Delta psi=kappa')
    zero(s.limit(4*s.pi*r*r*s.diff(psi, r), r, 0)+1,
         'the Newtonian contact mass is retained')
    for j in range(4):
        zero(s.diff(psi, r, j).subs(r, R), 'no omitted boundary distribution')
    zero(4*s.pi*s.integrate(psi*r*r, (r, 0, R))-R*R/18,
         'compact positive potential has mass R squared over eighteen')
    X = hf.x
    h2 = X[2]**2-(X[0]**2+X[1]**2)/2
    h4 = X[2]**4-3*X[2]**2*(X[0]**2+X[1]**2)+s.Rational(3, 8)*(X[0]**2+X[1]**2)**2
    f = X.dot(X)/6+X.dot(X)*h2/14+h4
    lf = hf.lap(f)
    zero(hf.lap(lf), 'the finite witness is biharmonic')
    zero(f.subs(hf.origin)-hf.ball(hf.kappa*f)+hf.R**2*lf.subs(hf.origin)/18,
         'exact biharmonic filter mean, including a nonconstant harmonic Laplacian')
    return {'potential': 'psi=(R-r)^4*(16R^3+29R^2r+20Rr^2+5r^3)/(64pi R^7 r), 0<r<R; zero outside',
            'locality': '(I-kappa*)Hess p=Hess psi*tr(B^2), in distributions including the contact term',
            'mean': '(I-kappa*)f(center)=-(R^2/18)Delta f(center) when Delta f is harmonic on B_R'}


def physical_jets():
    a, b, d, nu = s.symbols('a b d nu', real=True)
    q1, q2, q3 = s.symbols('q1 q2 q3', real=True)
    X, Y, Z = x
    B = s.Matrix([[-a/2, -b, 0], [b, -a/2, 0], [0, 0, a]])
    u = B*x
    omega = curl(u)
    H4 = Z**4-3*Z*Z*(X*X+Y*Y)+s.Rational(3, 8)*(X*X+Y*Y)**2
    p = -s.trace(B*B)*x.dot(x)/6+q1*(X*X-Y*Y)+q2*X*Z+q3*Y*Z+d*H4
    P = s.hessian(p, x)
    zero(lap(p)+s.trace(B*B), 'initial pressure retains the actual local Poisson source')
    ut = -B*u-grad(p)+nu*u.applyfunc(lap)
    Bt = ut.jacobian(x)
    zero(Bt+B*B+P, 'full initial NS gradient law')
    zero(curl(ut)-B*omega, 'first physical vorticity derivative is constant on the core')
    source_pt = 2*s.trace(B**3)+2*s.trace(B*P)
    constant = source_pt.subs(x0)
    quadratic = s.expand(source_pt-constant)
    zero(lap(quadratic), 'the required pressure-time source has harmonic quadratic part')
    # A Poisson representative; every additional harmonic p_t is retained in the analytic argument.
    pt = constant*x.dot(x)/6+quadratic*x.dot(x)/14+s.symbols('h_t')*H4
    zero(lap(pt)-source_pt, 'the pressure-time Poisson equation is not frozen')
    Pt = s.hessian(pt, x)
    hidden_pt = s.Function('hidden_pressure_rate')(*x)
    zero(curl(s.hessian(hidden_pt, x)*omega),
         'an arbitrary additional pressure-time gradient has zero curl, without freezing it')
    utt = -Bt*u-B*ut-grad(pt)+nu*ut.applyfunc(lap)
    Btt = utt.jacobian(x)
    wtt = curl(utt)
    zero(wtt+P*omega, 'second vorticity derivative is a pressure gradient')
    zero(curl(wtt), 'second velocity Laplacian derivative still vanishes')
    zero(Btt.applyfunc(lap), 'the second gradient derivative is harmonic after all pressure terms')
    # Curl of the third velocity derivative is independent of the missing gradient of p_tt.
    u3_curl_representative = -Btt*u-2*Bt*ut-B*utt+nu*utt.applyfunc(lap)
    w3 = 2*P.applyfunc(lambda f: (grad(f).dot(u)))*omega-P*B*omega-Pt*omega
    zero(curl(u3_curl_representative)-w3, 'velocity and vorticity equations give the same complete third curl')
    C3 = 2*curl(B.T*P*omega)
    zero(-curl(w3)-C3, 'all actual pressure-time terms cancel from the third velocity Laplacian')
    D3 = C3.jacobian(x)
    zero(D3.applyfunc(lap), 'the third gradient Laplacian is harmonic')
    zero(D3[2, 2]-96*b*b*d, 'axial coefficient retains the rotation and pressure quartic')
    R = s.symbols('R', positive=True)
    fine3 = -R*R*D3[2, 2]/18
    zero(fine3+s.Rational(16, 3)*R*R*b*b*d, 'exact third fine-gradient derivative')
    zero(fine3/24+s.Rational(2, 9)*R*R*b*b*d, 'fourth fine row-moment coefficient')
    return {'core': 'u0=B0*x, B0=a*diag(-1/2,-1/2,1)+b*rotation_z; smooth compact extension',
            'early_cancellation': 'fine B, its first and second time derivatives vanish on the smaller core',
            'full_NS': '(Delta u)_ttt=2curl(B0^T*Hess(p0)*omega0); full p_t kept until the curl cancellation',
            'fine_third': '(B-kappa*B)_zz,ttt=-(2R^2 b^2/9)*p0_zzzz=-(16/3)R^2 b^2*d',
            'row_moment': 'W_f(t,0,e_z)=1-(2/9)*R^2*b^2*d*t^4+o(t^4)',
            'viscosity': 'valid at every nu>0; relevant initial Laplacians vanish, not a zero-viscosity substitution',
            'scope': 'same actual backward row moment as the continuation consumer; not equality with physical vorticity growth'}


def exterior_pressure():
    E, L = s.symbols('E L', positive=True)
    N = 1/(4*s.pi*s.sqrt(x.dot(x)))
    P2 = s.zeros(3)
    d4 = 0
    for i in range(3):
        quad = s.diff(N, x[i], 2)
        hess = s.hessian(quad, x)
        quartic = s.diff(quad, x[2], 4)
        for sign in (-1, 1):
            point = {x[j]: -sign*L if i == j else 0 for j in range(3)}
            P2 += -E*hess.subs(point)/4
            d4 += -E*quartic.subs(point)/96
    zero(P2, 'all six real parent packets cancel their initial pressure Hessian')
    zero(d4+105*E/(16*s.pi*L**7), 'their harmonic quartic is strictly negative')
    eps, db = s.symbols('dstar dbase', positive=True)
    selected_E = 32*s.pi*L**7*(db+eps)/105
    zero(db-105*selected_E/(32*s.pi*L**7)+eps,
         'the conservative periodic parent choice has a finite original negative quartic margin')
    lam = s.symbols('lambda', positive=True)
    zero((E/lam)/(L/lam)**7-lam**6*E/L**7, 'pressure quartic has exact physical NS scaling')
    return {'actual_parents': 'six disjoint smooth compact radial swirl packets at +/-L e_i, each axis e_i; each antipodal pair has energy E',
            'Euclidean_pressure': 'p_parent=-(E/4)*sum_(i,sign)partial_ii N(x-sign L e_i) outside the packets',
            'initial_observation': 'grad p_parent(0)=Hess p_parent(0)=0, but d_parent=-105E/(16piL^7)',
            'periodic': 'cubic symmetry keeps zero Hessian exactly; d_parent/E=-105/(16piL^7)+O(1) from the smooth periodic Green remainder',
            'finite_data': 'choose L small first, then E=(32piL^7/105)(|d_base|+dstar); d_total<=-dstar',
            'limits': 'all later parents evolve jointly; no prescribed pressure trajectory or infinite renewal is constructed'}


def scaling():
    lam, R, b, d, t = s.symbols('lambda R b d t', positive=True)
    coefficient = R*R*b*b*d
    zero((R/lam)**2*(lam**2*b)**2*(lam**6*d)-lam**8*coefficient,
         'the third gradient-time derivative scales correctly')
    zero(lam**8*coefficient*(t/lam**2)**4-coefficient*t**4,
         'the fine exponential dose gains no critical power')
    return {'gain': 'the explicit R^2 locality factor is consumed by pressure derivatives and time scaling; no critical gain',
            'failed_assertion': 'instantaneous harmonic annihilation does not isolate the fine history from surrounding parents',
            'not_refuted': 'a finite original full-datum allowance; all repeated renewal and arbitrary-data continuation remain open'}


if __name__ == '__main__':
    output = {'kernel': kernel_remainder(), 'actual_NS_jets': physical_jets(),
              'surrounding_parents': exterior_pressure(), 'scaling': scaling()}
    names = ('harmonic_fine_renewal.py', 'harmonic_strain_filter.py', 'cosine_row_transfer.py',
             'localized_strain_parent.py', 'swirl_pressure_history.py')
    inherited = Path(hf.__file__).parent
    output['source_sha256'] = {name: hashlib.sha256((Path(__file__) if i == 0 else inherited/name).read_bytes()).hexdigest()
                               for i, name in enumerate(names)}
    print(json.dumps(output, indent=2))
