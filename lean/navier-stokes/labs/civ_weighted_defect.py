#!/usr/bin/env python3
"""Exact identities for weighted angular-defect regularity.

Builds on Constantin--Ignatova--Vicol, arXiv:2609.20803v2.
The checks support an analytic conditional criterion; they do not certify
PDE compactness, partial regularity or a Lean theorem. Kinematic fixtures
are distinguished from actual Navier--Stokes histories.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sympy as s


def run():
    checks = {}

    def check(name, expression):
        value = s.simplify(s.expand(expression))
        assert value == 0, (name, value)
        checks[name] = True

    # NS scaling of the weighted C1 defect and CIV component bounds.
    l, h, a, b = s.symbols('l h a b', positive=True)
    check('radial_mean_scaling_exponent', 1+a+b - (1+a+(1-2*h)*b) - 2*h*b)
    check('axial_mean_scaling_exponent', 1+a+b - (1+2*h+a+(1-2*h)*b) - 2*h*(b-1))
    check('velocity_defect_scaling', s.Rational(1,2)*2 - 1)
    check('gradient_defect_scaling', 2 - 2)

    # Force normalization, t=lambda^2*tau and z=(lambda/delta)Z.
    d = s.symbols('d', positive=True)
    check('azimuthal_force_gain', l*d*l**2*l**(-3)-d)
    check('radial_force_normalization', l**3*l**(-3)-1)
    check('axial_force_gain', l**3*d*l**(-3)-d)
    check('normalized_curl_radial', d**2*(l/d)*l**3-l**4*d)
    check('normalized_curl_axial', l*l**3*d-l**4*d)

    R, Z, tau = s.symbols('R Z tau', real=True)
    Psi = s.Function('Psi')(R,Z)
    FR = s.Function('FR')(R,Z)
    FZ = s.Function('FZ')(R,Z)
    force = R**2*Psi*(d**2*s.diff(FR,Z)-s.diff(FZ,R))
    flux = s.diff(d**2*R**2*Psi*FR,Z)-s.diff(R**2*Psi*FZ,R)
    pair = -d**2*R**2*s.diff(Psi,Z)*FR+(2*R*Psi+R**2*s.diff(Psi,R))*FZ
    check('potential_force_weak_identity', force-flux-pair)

    # No singular coefficients remain in the Cartesian force test.
    x, y, z = s.symbols('x y z', real=True)
    f = s.Function('f')
    psi = f(x*x+y*y,z)
    phi = s.Matrix([-d**2*x*s.diff(psi,z),-d**2*y*s.diff(psi,z),2*psi+x*s.diff(psi,x)+y*s.diff(psi,y)])
    for i in range(3):
        for q in (x,y,z):
            # Derivatives of a smooth f(x^2+y^2,z) have polynomial Cartesian coefficients.
            derivative = s.diff(phi[i],q)
            assert s.denom(s.together(derivative)) == 1
    checks['potential_force_test_smooth_at_axis'] = True

    # A nonradial lifted test has an explicit locally integrable force price.
    x4=s.symbols('X0:4',real=True)
    rad2=sum(q*q for q in x4)
    Phi=s.Function('Phi')(*x4,z)
    Fz4=s.Function('Fz4')(rad2,z)
    flux4=sum(s.diff(Phi*Fz4*x4[i]/rad2,x4[i]) for i in range(4))
    terms4=Fz4*sum(x4[i]*s.diff(Phi,x4[i]) for i in range(4))/rad2+2*Fz4*Phi/rad2
    source4=-Phi*sum(x4[i]*s.diff(Fz4,x4[i]) for i in range(4))/rad2
    check('lifted_force_divergence_identity_4d',source4+flux4-terms4)
    assert s.Rational(-1)>-4 and s.Rational(-2)>-4
    checks['lifted_force_weights_below_dimension']=True

    # An exact steady unforced flow distinguishes physical and lifted divergence.
    # Nontrivial members have infinite whole-space energy: this is a local
    # smooth-flow fixture, not admissible data for the global regularity problem.
    beta0, q0 = s.symbols('beta0 q0', real=True)
    nu = s.symbols('nu', positive=True)
    coords = (x, y, z)
    steady = s.Matrix([-beta0*x, -beta0*y, 2*beta0*z-q0*(x*x+y*y)/2])
    pressure = -beta0**2*(x*x+y*y)/2-2*beta0**2*z*z-2*nu*q0*z
    jacobian = steady.jacobian(coords)
    laplacian = s.Matrix([sum(s.diff(component, coordinate, 2) for coordinate in coords)
                          for component in steady])
    momentum = jacobian*steady+s.Matrix([s.diff(pressure, coordinate) for coordinate in coords])-nu*laplacian
    check('steady_fixture_physical_divergence', s.trace(jacobian))
    for i in range(3):
        check(f'steady_fixture_unforced_momentum_{i}', momentum[i])
    curl = s.Matrix([jacobian[2,1]-jacobian[1,2],
                     jacobian[0,2]-jacobian[2,0],
                     jacobian[1,0]-jacobian[0,1]])
    check('steady_fixture_potential_vorticity', x*curl[1]-y*curl[0]-q0*(x*x+y*y))
    lifted = [-beta0*coordinate for coordinate in x4]+[2*beta0*z-q0*rad2/2]
    lifted_divergence = sum(s.diff(lifted[i], x4[i]) for i in range(4))+s.diff(lifted[4], z)
    check('steady_fixture_lifted_divergence', lifted_divergence+2*beta0)
    missing_correction = -q0*lifted_divergence
    check('steady_fixture_missing_divergence_source', missing_correction-2*beta0*q0)
    assert missing_correction.subs({beta0: 1, q0: 1}) == 2
    checks['steady_fixture_zero_divergence_shortcut_fails'] = True

    # An actual unforced viscous Gaussian swirl column. Its initial speed
    # has a maximum independent of Ng, while swirl/r and its radial
    # derivative at the axis equal Ng. Thus velocity amplitude alone
    # cannot replace the first-derivative input of the swirl-source price.
    # The column is independent of z and has infinite whole-space energy;
    # these are local smooth NS identities, not global regularity data.
    tg, Ng = s.symbols('tg Ng', positive=True)
    width = 1 + 4*nu*Ng**2*tg
    ga = Ng/width**2
    gq = Ng**2/width
    factor = ga*s.exp(-gq*(x*x+y*y))
    gaussian_swirl = s.Matrix([-y*factor, x*factor, 0])
    gaussian_pressure = -ga**2*s.exp(-2*gq*(x*x+y*y))/(4*gq)
    gaussian_jacobian = gaussian_swirl.jacobian(coords)
    gaussian_laplacian = s.Matrix([
        sum(s.diff(component, coordinate, 2) for coordinate in coords)
        for component in gaussian_swirl
    ])
    gaussian_momentum = (gaussian_swirl.diff(tg)
                         + gaussian_jacobian*gaussian_swirl
                         - nu*gaussian_laplacian
                         + s.Matrix([s.diff(gaussian_pressure, coordinate) for coordinate in coords]))
    check('gaussian_swirl_physical_divergence', s.trace(gaussian_jacobian))
    for i in range(3):
        check(f'gaussian_swirl_unforced_momentum_{i}', gaussian_momentum[i])
    initial_swirl = Ng*R*s.exp(-Ng**2*R**2)
    check('gaussian_swirl_initial_axis_coefficient', s.limit(initial_swirl/R, R, 0)-Ng)
    check('gaussian_swirl_initial_axis_derivative', s.diff(initial_swirl,R).subs(R,0)-Ng)
    critical_radius = 1/(s.sqrt(2)*Ng)
    check('gaussian_swirl_initial_critical_radius', s.diff(initial_swirl,R).subs(R,critical_radius))
    check('gaussian_swirl_initial_speed_at_critical_radius',
          initial_swirl.subs(R,critical_radius)-s.exp(-s.Rational(1,2))/s.sqrt(2))

    # Direct PRELIMIT circulation barrier: no comparison for an unknown weak limit.
    T, Cv, Cw, C, hp = s.symbols('T Cv Cw C hp', positive=True)
    V, W = s.symbols('V W', real=True)
    aT = C*T**(-s.Rational(1,2)-hp)
    linear = aT*(R+2*Cv*(s.sqrt(T)-s.sqrt(-tau)))
    def operator(q):
        return s.diff(q,tau)+V*s.diff(q,R)+W*s.diff(q,Z)-s.diff(q,R,2)+s.diff(q,R)/R-d**2*s.diff(q,Z,2)
    check('linear_circulation_barrier', operator(linear)-aT*(Cv/s.sqrt(-tau)+V+1/R))
    check('linear_initial_bound', linear.subs(tau,-T)-aT*R)
    Q=1+R**2+Z**2
    k=Cv**2+Cw**2+4
    quad=s.exp(k*(tau+T))*Q
    check('quadratic_barrier_operator',operator(quad)-s.exp(k*(tau+T))*(k*Q+2*V*R+2*W*Z-2*d**2))
    # After 2VR>=-R^2-Cv^2, 2WZ>=-Z^2-Cw^2, delta^2<=1.
    lower=k*Q-R**2-Z**2-Cv**2-Cw**2-2
    check('quadratic_barrier_margin', lower-Q-((Cv**2+Cw**2+2)*(R**2+Z**2)+1))
    check('remote_past_decay_exponent', aT*s.sqrt(T)-C*T**(-hp))
    assert s.limit(T**(-hp),T,s.oo) == 0
    checks['remote_past_decay_requires_h_positive'] = True

    # Forced swirl ODE, with s=-t, G<=eta/(-t), |Ftheta|<=K(-t)^(-3/2).
    eta, K, A = s.symbols('eta K A', positive=True)
    barrier=A*(-tau)**(-eta)+K/(s.Rational(1,2)-eta)*(-tau)**(-s.Rational(1,2))
    check('forced_swirl_barrier',s.diff(barrier,tau)-eta/(-tau)*barrier-K*(-tau)**(-s.Rational(3,2)))

    # The troublesome quadratic complement term can move one curl derivative to the other factors.
    coords=(x,y,z)
    w=[s.Function('w'+str(i))(*coords) for i in range(3)]
    v=[s.Function('v'+str(i))(*coords) for i in range(3)]
    chi=s.Function('chi')(*coords)
    zeta=[sum(s.LeviCivita(i,aa,bb)*s.diff(w[bb],coords[aa]) for aa in range(3) for bb in range(3)) for i in range(3)]
    I=chi**2*sum(zeta[i]*s.diff(v[i],coords[j])*zeta[j] for i in range(3) for j in range(3))
    flux=0
    rest=0
    for i in range(3):
        for aa in range(3):
            for bb in range(3):
                eps=s.LeviCivita(i,aa,bb)
                if not eps:
                    continue
                for j in range(3):
                    core=eps*w[bb]*s.diff(v[i],coords[j])*zeta[j]
                    flux += s.diff(chi**2*core,coords[aa])
                    rest += 2*chi*s.diff(chi,coords[aa])*core
                    rest += chi**2*eps*w[bb]*(
                        s.diff(v[i],coords[aa],coords[j])*zeta[j]
                        +s.diff(v[i],coords[j])*s.diff(zeta[j],coords[aa]))
    check('complement_curl_integration_by_parts',I-flux+rest)

    # A kinematic energy-class field separates this condition from bounded C3.
    profile=(x*x-y*y)*s.exp(-(x*x+y*y+z*z))
    W0=s.Matrix([s.diff(profile,y),-s.diff(profile,x),0])
    check('kinematic_solenoidal_profile',sum(s.diff(W0[i],coords[i]) for i in range(3)))
    th=s.symbols('th',real=True)
    check('profile_zero_angular_mean',s.integrate(s.cos(2*th),(th,0,2*s.pi)))
    kap=s.Rational(1,4)
    # w=(-t)^(kap-1/2) W0(x/sqrt(-t)); all exponents follow from changes of variables.
    exponents={'velocity':kap-s.Rational(1,2),'gradient':kap-1,'third_derivative':kap-2,'energy':2*kap+s.Rational(1,2),'gradient_energy':2*kap-s.Rational(1,2),'weighted_defect':kap}
    assert exponents['energy']>=0 and exponents['gradient_energy']>-1
    assert exponents['velocity']<0 and exponents['third_derivative']<0 and exponents['weighted_defect']>0
    checks['kinematic_strict_weakening_energy_class'] = True

    # A zero-angular-mean solenoidal profile with nonzero azimuthal Reynolds force.
    # This disproves only an L3-to-pointwise-force estimate, not an NS regularity claim.
    r=s.symbols('r',positive=True)
    f2=r**2*s.exp(-r*r-z*z)
    g2=r**4*s.exp(-r*r-z*z)
    psi2=f2*s.cos(2*th)+g2*s.sin(2*th)
    wr=s.diff(psi2,th)/r
    wt=-s.diff(psi2,r)
    cov=s.integrate(s.expand(wr*wt),(th,0,2*s.pi))/(2*s.pi)
    check('L3_fixture_radial_angular_covariance',cov-2*r**4*s.exp(-2*(r*r+z*z)))
    ftheta=-s.diff(r*r*cov,r)/(r*r)
    check('L3_fixture_torque',ftheta-4*r**3*(2*r*r-3)*s.exp(-2*(r*r+z*z)))
    assert s.simplify(ftheta.subs({r:1,z:0})) == -4*s.exp(-2)
    checks['L3_fixture_nonzero_mean_torque']=True
    check('L3_fixed_norm_force_concentration_exponent',2*(-1)-1-(-3))

    # Bounded-C1 zero-mean solenoidal snapshots can have unbounded curl of
    # their exact angular Reynolds force. These are local polynomial formulas;
    # compact divergence-free extension and mean subtraction preserve the core.
    N=s.symbols('N',positive=True)
    Wfast=s.Matrix([2*x*s.sin(N*z)/N,-2*y*s.sin(N*z)/N,x*x-y*y])
    check('fast_force_fixture_divergence',sum(s.diff(Wfast[i],coords[i]) for i in range(3)))
    adv=s.Matrix([sum(Wfast[j]*s.diff(Wfast[i],coords[j]) for j in range(3)) for i in range(3)])
    subs_circle={x:r*s.cos(th),y:r*s.sin(th)}
    rotate_back=s.Matrix([[s.cos(th),s.sin(th),0],[-s.sin(th),s.cos(th),0],[0,0,1]])
    rotated_W=rotate_back*Wfast.subs(subs_circle,simultaneous=True)
    for i in range(3):
        mean_W=s.integrate(s.expand_trig(s.expand(rotated_W[i])),(th,0,2*s.pi))/(2*s.pi)
        check(f'fast_force_actual_vector_mean_zero_{i}',mean_W)
    rad_adv=(adv[0]*s.cos(th)+adv[1]*s.sin(th)).subs(subs_circle,simultaneous=True)
    ax_adv=adv[2].subs(subs_circle,simultaneous=True)
    mean_Fr=-s.integrate(s.expand_trig(s.expand(rad_adv)),(th,0,2*s.pi))/(2*s.pi)
    mean_Fz=-s.integrate(s.expand_trig(s.expand(ax_adv)),(th,0,2*s.pi))/(2*s.pi)
    check('fast_force_exact_radial_mean',mean_Fr-(-r**3*s.cos(N*z)-4*r*s.sin(N*z)**2/N**2))
    check('fast_force_exact_axial_mean',mean_Fz-(-4*r**2*s.sin(N*z)/N))
    mean_curl=s.diff(mean_Fr,z)-s.diff(mean_Fz,r)
    check('fast_force_unbounded_curl_at_core',mean_curl.subs({r:s.Rational(1,2),z:s.pi/(2*N)})-(N/s.Integer(8)+4/N))
    naive_horizontal=s.integrate(s.expand_trig(s.expand(adv[0].subs(subs_circle,simultaneous=True))),
                                 (th,0,2*s.pi))/(2*s.pi)
    check('fast_force_naive_component_mean_zero',naive_horizontal)
    assert mean_Fr.subs({r:s.Rational(1,2),z:0,N:1}) == -s.Rational(1,8)
    checks['fast_force_component_average_loses_actual_radial_source'] = True

    # Conditional bookkeeping, contingent on a universal principal enstrophy constant.
    coefficient_upper=s.Rational(1,64)+s.Rational(1,128)+s.Rational(1,128**2)+s.Rational(32,128**4)
    assert coefficient_upper<s.Rational(1,16)
    checks['conditional_enstrophy_exponent_arithmetic'] = True
    # The two asymmetry norms are incomparable, even among smooth preterminal
    # solenoidal energy-class kinematic fields (not asserted NS solutions).
    # w=s^(-a)W(x/s^b), with a fixed compact smooth zero-angular-mean W.
    examples = {
        'weighted_C1_without_LinfL3': (s.Rational(2,5),s.Rational(3,10)),
        'LinfL3_without_weighted_C1': (s.Rational(2,5),s.Rational(7,10)),
    }
    for name, (aa, bb) in examples.items():
        velocity_weight=s.Rational(1,2)-aa
        gradient_weight=1-aa-bb
        L3_weight=bb-aa
        energy_power=-2*aa+3*bb
        gradient_energy_power=-2*aa+bb
        assert energy_power>=0 and gradient_energy_power>-1
        if name=='weighted_C1_without_LinfL3':
            assert velocity_weight>0 and gradient_weight>0 and L3_weight<0
        else:
            assert L3_weight>0 and gradient_weight<0
        checks[name]=True

    # The general cylindrical stretching formula simplifies to CIV (5.7).
    vr_r,vr_z,vz_r,vz_z,vt_r,vt_z,vt_over_r,vr_over_r=s.symbols('vr_r vr_z vz_r vz_z vt_r vt_z vt_over_r vr_over_r',real=True)
    er=-vt_z
    ez=vt_r+vt_over_r
    et=vr_z-vz_r
    stretch_general=vr_r*er**2+vr_over_r*et**2+vz_z*ez**2+(vr_z+vz_r)*er*ez+(vt_r-vt_over_r)*er*et+vt_z*et*ez
    stretch_reduced=vr_r*er**2+vr_over_r*et**2+vz_z*ez**2+(vr_z+vz_r)*er*ez-2*vt_over_r*er*et
    check('axisymmetric_stretching_cancellation',stretch_general-stretch_reduced)

    # Scaled local dissipation from Y(t)<=C*(-t)^(-beta).
    rho,beta=s.symbols('rho beta',positive=True)
    expr=rho**(-1)*(rho**2)**(1-beta)/(1-beta)
    check('scaled_gradient_CKN_power',expr-rho**(1-2*beta)/(1-beta))
    assert 1-2*coefficient_upper>0
    checks['scaled_gradient_CKN_vanishes']=True

    result = {
        'status': 'PASS: exact algebra only',
        'checks': checks,
        'check_count': len(checks),
        'kinematic_profile_is_not_claimed_NS': True,
        'kinematic_force_fixture_is_not_claimed_NS_history': True,
        'steady_unforced_fixture': {
            'velocity': ['-beta0*x', '-beta0*y', '2*beta0*z-q0*(x*x+y*y)/2'],
            'pressure': '-beta0**2*(x*x+y*y)/2-2*beta0**2*z*z-2*nu*q0*z',
            'scope': ('Exact smooth steady unforced NS identity for positive viscosity. '
                      'Nontrivial members have infinite whole-space energy; '
                      'this is a local divergence check, not global regularity data.'),
        },
        'gaussian_swirl_unforced_fixture': {
            'width': '1+4*nu*Ng**2*tg',
            'velocity': ['-Ng*y*exp(-Ng**2*(x*x+y*y)/width)/width**2',
                         'Ng*x*exp(-Ng**2*(x*x+y*y)/width)/width**2', '0'],
            'pressure': '-exp(-2*Ng**2*(x*x+y*y)/width)/(4*width**3)',
            'scope': ('Actual smooth unforced viscous NS column for tg>=0 and nu>0. '
                      'The z-independent column has infinite whole-space energy. '
                      'Uniform initial speed does not bound initial swirl/r at the axis. '
                      'This tests the need for a radial derivative, not the full CIV criterion.'),
        },
        'kinematic_scaling_exponents': {k:str(v) for k,v in exponents.items()},
        'conditional_exponent_upper': str(coefficient_upper),
        'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'formal_scope': ('Exact finite identities only. The PDE argument is analytic; '
                         'no Lean certificate for the weighted-defect criterion.'),
    }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    payload = json.dumps(run(), indent=2) + "\n"
    if args.output:
        args.output.write_text(payload)
    else:
        print(payload, end="")
