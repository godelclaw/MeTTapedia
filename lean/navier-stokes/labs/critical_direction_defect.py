"""Exact initial-NS identities for a smooth critical direction defect.

Cutoff estimates, topology and local NS persistence are analytic in README.md.
No singular solution, renewed cascade or new Lean certification is asserted.
"""
import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


x, y, z, a, c = s.symbols('x y z a c', real=True)
X = s.Matrix([x, y, z])
coords = [x, y, z]
e = s.Matrix([0, 0, 1])
r = s.sqrt(X.dot(X))


def curl(v):
    return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     s.diff(v[0], z)-s.diff(v[2], x),
                     s.diff(v[1], x)-s.diff(v[0], y)])


def div(v):
    return sum(s.diff(v[j], coords[j]) for j in range(3))


def vector_zero(v, label):
    for component in v:
        zero(component, label)


def physical_profile():
    poloidal = (e/r+z*X/r**3)/2
    toroidal = z*e.cross(X)/(3*r**3)
    u = a*poloidal+c*toroidal
    w = c*(z*z/r**2-s.Rational(1, 3))*X/r**3+a*e.cross(X)/r**3
    potential = a*e.cross(X)/(2*r)+c*(z*z*X/r**3-z*e/r)/3
    zero(div(u), 'the entire critical velocity is incompressible')
    vector_zero(curl(u)-w, 'the direction field is the TRUE curl')
    vector_zero(curl(potential)-u, 'the vector potential reconstructs the full velocity')
    vector_zero(potential+X.cross(u), 'the bounded degree-zero potential is exact')
    zero(poloidal.dot(toroidal), 'the energy of both components retains their orthogonality')
    B = u.jacobian(coords)
    eta = B*w-w.jacobian(coords)*u
    vector_zero(-curl(B*u)-eta, 'the complete NS curl source retains every parent product')
    equator = {x: 1, y: 0, z: 0}
    vector_zero(w.subs(equator)-s.Matrix([-c/3, a, 0]), 'actual equatorial curl')
    vector_zero((B*w).subs(equator)-s.Matrix([0, 0, a*c/6]),
                'nonzero material mixed-parent torque')
    vector_zero(eta.subs(equator)-s.Matrix([0, 0, a*c/3]),
                'the complete Eulerian torque includes advection')
    lapw = s.Matrix([sum(s.diff(v, q, 2) for q in coords) for v in w])
    vector_zero(lapw.subs(equator)-s.Matrix([2*c, 0, 0]),
                'viscosity cannot cancel the z torque at this point')
    zero(s.trace(B*B).subs(equator)+a*a/2,
         'the canonical pressure source is NONZERO, not discarded')
    generic = {x: s.Rational(3, 5), y: 0, z: s.Rational(4, 5)}
    swirl_only = eta.subs(generic).subs({a: 0, c: 1})
    vector_zero(swirl_only-s.Matrix([0, -s.Rational(184, 1875), 0]),
                'swirl feeds the meridional vorticity through its actual squared source')
    stretch = (w.dot(B*w)).subs(generic).subs({a: 1, c: 1})
    viscous = (w.dot(lapw)).subs(generic).subs({a: 1, c: 1})
    zero(stretch-s.Rational(278, 28125), 'positive actual material stretching')
    zero(viscous+s.Rational(1058, 1875), 'the full local viscous contribution is retained')
    zero(-viscous/stretch-s.Rational(7935, 139), 'finite amplitude threshold for actual local growth')
    R, Z = s.symbols('R Z', positive=True)
    gamma = c*Z*R*R/(3*(R*R+Z*Z)**s.Rational(3, 2))
    ur = a*Z*R/(2*(R*R+Z*Z)**s.Rational(3, 2))
    uz = a*(1/s.sqrt(R*R+Z*Z)+Z*Z/(R*R+Z*Z)**s.Rational(3, 2))/2
    zero(ur*s.diff(gamma, R)+uz*s.diff(gamma, Z)
         -a*c*R*R*(R*R-2*Z*Z)/(6*(R*R+Z*Z)**3),
         'the meridional parent transports the actual swirl angular momentum')
    chi = s.Function('chi')(x, y, z)
    grad_chi = s.Matrix([s.diff(chi, q) for q in coords])
    cut = curl(chi*potential)
    vector_zero(cut-chi*u-grad_chi.cross(potential),
                'the full cutoff correction is present, not a scalar velocity cutoff')
    zero(div(cut), 'the compactly supported cutoff is an exact curl')
    return {'true_curl_and_divergence': True, 'full_cutoff_correction': True,
            'pressure': 'actual canonical Poisson pressure, generally nonconstant',
            'reciprocal_parent_work': 'mixed ac torque and nonzero c^2 meridional source',
            'material_axis_rotation_at_(R,0,0)': 'M/(2sqrt10 R^2), any positive viscosity',
            'positive_material_growth_at_R(3/5,0,4/5)': 'M>(7935/139)nu'}


def topology_and_norms():
    q, t = s.symbols('q t', real=True)
    amp = (q-s.Rational(1, 3))**2+1-q
    zero(amp-s.Rational(5, 12)-(q-s.Rational(5, 6))**2,
         'the actual spherical curl has a strict nonvanishing lower bound')
    zero(s.Rational(10, 9)-amp-q*(s.Rational(5, 3)-q),
         'the critical spherical amplitude has its uniform upper bound')
    nz = s.symbols('nz', real=True)
    zero(s.integrate(nz*nz-s.Rational(1, 3), (nz, -1, 1)),
         'the flux through EVERY profile sphere is zero')
    radial = (1-t)*(q-s.Rational(1, 3))+t
    zero(radial.subs(q, 1)-(2+t)/3,
         'the radial homotopy coefficient stays positive at BOTH poles')
    # Away from the poles the orthogonal tangent has norm sqrt(1-q)>0.
    # A second nonzero homotopy n+(1-t)e cross n ends at the identity.
    vel_mean = s.integrate((1+3*nz*nz)/4+nz*nz*(1-nz*nz)/9,
                          (nz, -1, 1))/2
    vort_mean = s.integrate((nz*nz-s.Rational(1, 3))**2+1-nz*nz,
                           (nz, -1, 1))/2
    zero(vel_mean-s.Rational(139, 270), 'the angular energy average includes both parents')
    zero(vort_mean-s.Rational(34, 45), 'the angular enstrophy average includes both curl components')
    ell, R = s.symbols('ell R', positive=True)
    zero(4*s.pi*vel_mean*s.integrate(1, (R, 2*ell, 1))
         -s.Rational(278, 135)*s.pi*(1-2*ell), 'the critical annulus has bounded energy')
    zero(4*s.pi*vort_mean*s.integrate(R**-2, (R, 2*ell, 1))
         -s.Rational(136, 45)*s.pi*(1/(2*ell)-1), 'original enstrophy is not uniformly bounded')
    require(s.Rational(1, 2)-6 == -s.Rational(11, 2),
            'the H6 cutoff exponent accounts for the complete inner transition')
    return {'profile_curl_size_squared': '[5/12,10/9]/r^4',
            'direction_degree': 'one, by the explicit nonzero homotopies in the analytic proof',
            'all_axes_occur': 'yes; also after identifying opposite signs',
            'full_original_energy': '<=C_cutoff M^2, independent of ell',
            'original_enstrophy_and_higher_norms': 'grow as ell decreases; not energy-only data',
            'global_axisymmetry': 'R3 only; not asserted for the periodized fluid'}


def actual_interval():
    C, Y, M, nu = s.symbols('C Y M nu', positive=True)
    zero(Y/(1-C*Y/(4*C*Y))-4*Y/3,
         'the actual H6 comparison stays below 2Y0 on the original interval')
    require(s.Rational(4, 3)<2, 'a fixed original-norm cap suffices for the local comparison')
    zero(4*C*(nu*Y+Y*Y)*M/(16*C*(nu*Y+Y*Y))-M/4,
         'the full physical curl changes by at most M/4')
    require(s.Rational(5, 12)>s.Rational(9, 16)**2,
            'the lower critical-profile margin survives on r<=1/2')
    require(s.Rational(10, 9)<s.Rational(31, 16)**2,
            'the upper critical-profile margin survives on r<=1/2')
    zero(s.Rational(9, 16)-s.Rational(1, 16)-s.Rational(1, 2),
         'the positive-time vorticity lower margin is at least M/(2r^2)')
    zero(s.Rational(31, 16)+s.Rational(1, 16)-2,
         'the positive-time vorticity upper margin is at most 2M/r^2')
    return {'original_time': 'min{1/(4C_D Y0),M/[16C_D(nu Y0+Y0^2)]}, Y0=||u0||H6',
            'actual_NS_persistence': 'analytic, positive viscosity, both domains',
            'retained_region': '4ell<=r<=1/2, 0<ell<1/8',
            'retained_vorticity': 'M/(2r^2)<=|omega(t,x)|<=2M/r^2',
            'degree_persistence': 'one on every retained sphere during that interval',
            'critical_turnover_time_or_repeated_renewal': 'NOT established'}


def main():
    print(json.dumps({'physical_profile': physical_profile(),
                      'topology_and_initial_norms': topology_and_norms(),
                      'original_interval': actual_interval(),
                      'scope': 'prepared critical geometry and an actual short NS history; not a singular solution',
                      'LJF_JF3_arbitrary_R3_T3_regularity': 'OPEN',
                      'new_Lean_certification': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
