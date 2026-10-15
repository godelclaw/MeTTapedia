#!/usr/bin/env python3
"""Exact checks for the CIV anisotropic mechanism and angular defect.

Source: Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Sections 3--5.
These symbolic identities do not certify PDE compactness or regularity.
The heat reference below is explicitly distinct from a nonlinear NS flow.
"""
import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


def run():
    checks = []

    def require_zero(expr, name):
        entries = list(expr) if isinstance(expr, s.MatrixBase) else [expr]
        if any(s.simplify(s.expand_trig(item)) != 0 for item in entries):
            raise AssertionError(name)
        checks.append(name)

    x, y, z, phi = s.symbols('x y z phi', real=True)
    eps, n, nu = s.symbols('epsilon N nu', positive=True)
    t = s.symbols('t', nonnegative=True)
    xyz = s.Matrix([x, y, z])
    w = eps * s.sin(n*z) * s.Matrix([x, -y, 0])

    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])

    def at(v, point):
        return v.subs(dict(zip(xyz, point)), simultaneous=True)

    Q = s.Matrix([[s.cos(phi), -s.sin(phi), 0],
                  [s.sin(phi), s.cos(phi), 0], [0, 0, 1]])
    rotated = s.simplify(Q * at(w, Q.T * xyz))
    mean_w = rotated.applyfunc(lambda a: s.integrate(a, (phi, 0, 2*s.pi))/(2*s.pi))
    require_zero(mean_w, 'angular mean of the solenoidal defect is zero')
    require_zero(sum(s.diff(w[i], xyz[i]) for i in range(3)), 'defect divergence')
    require_zero(curl(s.Matrix([0, 0, eps*x*y*s.sin(n*z)]))-w,
                 'vector potential for smooth solenoidal localization')

    convective = w.jacobian(xyz) * w
    expected = eps**2*s.sin(n*z)**2*s.Matrix([x, y, 0])
    require_zero(convective-expected, 'complete quadratic convection')
    require_zero(Q*at(convective, Q.T*xyz)-convective,
                 'quadratic convection is rotation equivariant')
    force = -convective
    expected_curl = eps**2*n*s.sin(2*n*z)*s.Matrix([y, -x, 0])
    require_zero(curl(force)-expected_curl, 'curl of the internal mean force')
    require_zero(curl(force)[1].subs({x: 1, y: 0}) + eps**2*n*s.sin(2*n*z),
                 'potential vorticity source g = -epsilon^2 N sin(2Nz)')

    lap_w = w.applyfunc(lambda a: sum(s.diff(a, q, 2) for q in xyz))
    require_zero(lap_w+n**2*w, 'unlocalized reference heat eigenfield')
    heat = s.exp(-nu*n**2*t)*w
    heat_force = -(heat.jacobian(xyz)*heat)
    require_zero(heat_force-s.exp(-2*nu*n**2*t)*force,
                 'heat reference quadratic source decay')
    heat_price = s.integrate(eps**2*n*s.exp(-2*nu*n**2*t), (t, 0, s.oo))
    require_zero(heat_price-eps**2/(2*nu*n), 'complete heat reference source price')

    r = s.symbols('r', positive=True)
    ar, az, cr, cz, br, bz, a, c = s.symbols('ar az cr cz br bz a c', real=True)
    grad = s.Matrix([[ar, -c/r, az], [cr, a/r, cz], [br, 0, bz]])
    omega = s.Matrix([-cz, az-br, cr+c/r])
    wr, wt, wz = omega
    stretching = (omega.T*grad*omega)[0]
    decomposition = ar*wr**2 + (a/r)*wt**2 + bz*wz**2 + (az+br)*wr*wz - 2*c/r*wr*wt
    require_zero(stretching-decomposition, 'cylindrical stretching identity (5.7)')
    swirl, shear, axial, cutoff = [s.Function(name)(z) for name in ('swirl','shear','axial','cutoff')]
    dangerous = -cutoff**2*shear*s.diff(swirl,z)*axial
    repaired = -s.diff(cutoff**2*swirl*shear*axial,z) + swirl*s.diff(cutoff**2*shear*axial,z)
    require_zero(dangerous-repaired, 'dangerous shear integration-by-parts density (5.8)')

    R, Z, tau = s.symbols('R Z tau', real=True)
    lam, delta = s.symbols('lambda delta', positive=True)
    z0 = s.symbols('z0', real=True)
    rr, zz, tt = s.symbols('rr zz tt', real=True)
    ur, uz, ut, om, g = [s.Function(name)(rr,zz,tt) for name in ('ur','uz','ut','Omega','g')]
    sub = {rr:lam*R, zz:z0+lam/delta*Z, tt:lam**2*tau}
    V, W, S, O, G = [(factor*field).subs(sub) for factor, field in
                    ((lam,ur),(lam*delta,uz),(lam*delta,ut),(lam**3*delta,om),(lam**5*delta,g))]
    original = s.diff(om,tt)+ur*s.diff(om,rr)+uz*s.diff(om,zz)-s.diff(om,rr,2)-3/rr*s.diff(om,rr)-s.diff(om,zz,2)-s.diff(ut**2/rr**2,zz)-g
    rescaled = s.diff(O,tau)+V*s.diff(O,R)+W*s.diff(O,Z)-s.diff(O,R,2)-3/R*s.diff(O,R)-delta**2*s.diff(O,Z,2)-s.diff(S**2/R**2,Z)-G
    require_zero(rescaled-lam**5*delta*original.subs(sub),
                 'full anisotropic potential-vorticity equation (4.7b)')
    require_zero(s.diff(V,R)+V/R+s.diff(W,Z)-lam**2*(s.diff(ur,rr)+ur/rr+s.diff(uz,zz)).subs(sub),
                 'rescaled incompressibility (4.7a)')

    K, D, L = s.symbols('K D L', positive=True)
    split = D/K
    radial = s.integrate(K**2*r, (r,0,split)) + s.integrate(D**2/r, (r,split,L))
    require_zero(radial-D**2*(s.Rational(1,2)+s.log(L*K/D)),
                 'exact logarithmic split for L >= D/K')
    require_zero(s.integrate(r**3, (r,0,1))-s.Rational(1,4),
                 'nonvanishing source example at h = 0')

    return {
        'source': 'https://arxiv.org/abs/2609.20803v2',
        'checks': checks, 'passed': len(checks),
        'angular_defect': {
            'velocity': 'epsilon sin(N z) (x,-y,0)',
            'mean_force': '-epsilon^2 sin(N z)^2 (x,y,0)',
            'potential_vorticity_source': '-epsilon^2 N sin(2 N z)',
            'localization': 'curl of chi(|x|^2) epsilon x y sin(N z) e_z; chi=1 on the test ball',
            'physical_scope': 'exact initial mean-vorticity generation for the smooth localized unforced datum; no complete history estimate',
        },
        'heat_reference': {
            'integrated_source_envelope': str(heat_price),
            'scope': 'unlocalized polynomial heat field; not a nonlinear NS solution or the heat flow of the localized datum',
        },
        'formal_scope': 'symbolic identities only; PDE analyticity, weak compactness and local regularity are not certified by this script',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(payload)
    else:
        print(payload, end='')
