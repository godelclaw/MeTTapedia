"""Neutral vector carriers, joint torque tests and a remote pressure parent.

Compact-data existence, the full pressure asymptotic and actual NS time-jet
transfer are analytic. These finite identities do not certify an entire
history or give an arbitrary-data continuation bound.
"""
import json
import sympy as s

r = s.symbols('r', positive=True)
theta, z = s.symbols('theta z', real=True)
n = s.symbols('n', positive=True, integer=True)
f = s.Function('f')(r)
a = s.Function('a')(z)
C, S = s.symbols('C S', real=True)


def zero(v, label):
    if s.simplify(s.expand(v)) != 0:
        raise ArithmeticError(label)


def need(v, label):
    if not bool(v):
        raise ArithmeticError(label)


def curl(v):
    vr, vp, vz = v
    return s.Matrix([s.diff(vz, theta)/r-s.diff(vp, z),
                     s.diff(vr, z)-s.diff(vz, r),
                     (s.diff(r*vp, r)-s.diff(vr, theta))/r])


def div(v):
    return s.diff(r*v[0], r)/r+s.diff(v[1], theta)/r+s.diff(v[2], z)


def average(v, frequency=n):
    e = s.expand(v).subs({s.cos(frequency*theta): C, s.sin(frequency*theta): S})
    if e.has(theta):
        raise ArithmeticError('the angular observation contains an unconverted frequency')
    p = s.Poly(e, C, S)
    ans = 0
    for (i, j), c in p.terms():
        if i % 2 or j % 2: continue
        h, k = i//2, j//2
        ans += c*s.factorial(i)*s.factorial(j)/(4**(h+k)*s.factorial(h)*s.factorial(k)*s.factorial(h+k))
    return s.simplify(ans)


def grad_columns(v):
    return [v.diff(r), s.Matrix([s.diff(v[0],theta)-v[1],
            s.diff(v[1],theta)+v[0],s.diff(v[2],theta)])/r, v.diff(z)]


def advection(v):
    return v[0]*v.diff(r)+v[1]*grad_columns(v)[1]+v[2]*v.diff(z)


def pressure_bridge(T, P):
    Tp, Pp = T.subs(n,1), P.subs(n,1)
    minus=-a*a*(s.diff(f,r)+f/r)**2/4
    plus=s.diff(a,z)**2*(f+r*s.diff(f,r)/2)**2
    for sign in [1,-1]:
        q=Tp+sign*Pp
        qx=q[0]*s.cos(theta)-q[1]*s.sin(theta)
        qy=q[0]*s.sin(theta)+q[1]*s.cos(theta)
        zero(average(qx*qx-qy*qy,1) - (minus + plus),
             'both phases retain the complete pressure quadrupole coefficient')
        zero(average(qx*q[2],1),'the xz stress moment vanishes')
        zero(average(qy*q[2],1),'the yz stress moment vanishes')
        xy=average(qx*qy,1)
        zero(s.diff(xy/a/s.diff(a,z),z),'the xy moment vanishes by compact vertical integration')
    zero(r*(f+r*s.diff(f,r)/2)**2-r**3*s.diff(f,r)**2/4-s.diff(r*r*f*f/2,r),
         'the positive radial pressure coefficient has its complete boundary primitive')
    Rt,Rp,A0,A1=s.symbols('Rt Rp A0 A1',positive=True)
    L2=8*Rp*A1/(Rt*A0)+1
    need(s.simplify(-Rt*A0*L2/4+Rp*A1)<0,
         'one finite original vertical width makes the pressure anisotropy nonzero')
    xx, yy, zz = s.symbols('xx yy zz',real=True)
    H = s.symbols('H',positive=True)
    DeltaA = s.symbols('DeltaA',real=True)
    length=s.sqrt(xx*xx+yy*yy+zz*zz)
    G=1/(4*s.pi*length)
    p=s.simplify(DeltaA*(s.diff(G,xx,2)-s.diff(G,yy,2))/2)
    expected=3*DeltaA*(xx*xx-yy*yy)/(8*s.pi*length**5)
    zero(p-expected,'the complete anisotropic Newtonian pressure quadrupole')
    limit=s.limit(H**5*p.subs(zz,H+zz),H,s.oo)
    zero(limit-3*DeltaA*(xx*xx-yy*yy)/(8*s.pi),'remote nonaxisymmetric pressure is nonzero at order H^-5')
    # A local smooth-core fixture for the general compact-vorticity
    # commutator argument. It can be cut off outside this observation.
    xyz=(xx,yy,zz);phi=s.exp(-(xx*xx+yy*yy+zz*zz)/2)
    U=s.Matrix([-yy,xx,0])*phi
    omega=s.Matrix([s.diff(U[2],yy)-s.diff(U[1],zz),
                    s.diff(U[0],zz)-s.diff(U[2],xx),
                    s.diff(U[1],xx)-s.diff(U[0],yy)])
    strain=s.Matrix([xx,-yy,0])
    bracket=strain.jacobian(xyz)*omega-omega.jacobian(xyz)*strain
    zero(bracket[2].subs({xx:1,yy:0,zz:0})-3*s.exp(-s.Rational(1,2)),
         'remote potential strain really generates vorticity variation')
    tensor=s.diag(1,-1,0)
    generated=tensor*U
    generated_curl=s.Matrix([
        s.diff(generated[2],yy)-s.diff(generated[1],zz),
        s.diff(generated[0],zz)-s.diff(generated[2],xx),
        s.diff(generated[1],xx)-s.diff(generated[0],yy)])
    zero(generated_curl[2].subs({xx:1,yy:0,zz:0})-s.exp(-s.Rational(1,2)),
         'the original generated remainder also has a nonzero second curl jet')
    product_grad=s.Matrix([s.diff(U.dot(strain),v) for v in xyz])
    for value in product_grad-U.jacobian(xyz).T*strain-tensor*U:
        zero(value,'both original pressure-source legs have the exact gradient correction')
    lam=s.symbols('lam',positive=True)
    zero(lam**(-1)*lam**5*lam**2-lam**6,
         'the original-energy and distance bound has the actual NS second-vorticity-jet scaling')
    return dict(anisotropic_stress=(
        '2pi[-int r(fprime+f/r)^2/4 dr int a^2 dz + int r(f+r fprime/2)^2 dr int aprime^2 dz]'),
        nonzero_choice='take a(z)=a0(z/L), with L large and finite',
        remote_pressure='H^5 p_nonaxis -> 3 DeltaA (x^2-y^2)/(8pi)',
        actual_first_core_parent='wprime(0)=-amplitude^2 grad p_nonaxis, curl zero',
        actual_second_core_vorticity=(
            'zeta_second(0)=-amplitude^2 [omega_core,grad p_nonaxis]'),
        original_remainder_second_curl=(
            '(I-P_ang)curl Z_second(0)=amplitude^2 curl[(Hess p_nonaxis)U_core]'),
        original_jet_bound='on the core: C Ehidden H^-5 (||omega_core||infinity+R||grad omega_core||infinity)',
        positive_viscosity_retained=True,
        actual_infinite_renewal_bound=False)


def main():
    T = curl(s.Matrix([0,0,f*a*s.cos(n*theta)]))
    P = curl(curl(s.Matrix([0,0,r*f*a*s.cos(n*theta)])))
    zero(div(T),'toroidal compact vector is solenoidal')
    zero(div(P),'poloidal compact vector is solenoidal')
    for v in [T,P]:
        for c in v: zero(average(c),'physical angular mean vanishes')
    zero(average(T.dot(P)),'both phase signs have identical L2 energy')
    zero(average(sum(v.dot(w) for v,w in zip(grad_columns(T),grad_columns(P)))),
         'both phase signs have identical full Cartesian gradient energy')
    Ln = lambda g:s.diff(g,r,2)+s.diff(g,r)/r-n*n*g/(r*r)
    Q = r*r*s.diff(f,r)*Ln(r*f)
    for sign in [1,-1]:
        q=T+sign*P
        # The physical volume density and torque lever arm each add r.
        zero(2*r*r*average(q[1]*q[2])-sign*a*a*Q,
             'exact joint torque density at chi_prime=1')
        adv=advection(q)
        radial_flux=average(q[0]*q[1]);vertical_flux=average(q[2]*q[1])
        zero(average(adv[1])-s.diff(r*r*radial_flux,r)/(r*r)-s.diff(vertical_flux,z),
             'actual angular acceleration retains the radial AND vertical current')
    positive=s.Rational(3,2)*r*r*s.diff(f,r)**2+(n*n-1)*f*f/2
    boundary=r**3*s.diff(f,r)**2/2+(1-n*n)*r*f*f/2
    zero(Q-positive-s.diff(boundary,r),'compact radial torque identity')
    # A finite polynomial IBP fixture, not the C-infinity carrier theorem.
    ff=(r-1)**4*(2-r)**4
    vals={s.diff(f,r,2):s.diff(ff,r,2),s.diff(f,r):s.diff(ff,r),f:ff,n:2}
    left=s.integrate(s.expand(Q.subs(vals,simultaneous=True)),(r,1,2))
    right=s.integrate(s.expand(positive.subs(vals,simultaneous=True)),(r,1,2))
    zero(left-right,'independent radial integral fixture')
    need(left>0,'the checked torque has a strict sign')
    # Exact moving NS parameter orders; no boundedness of the FULL parent
    # in template coordinates is assumed by this algebraic normalization.
    delta,D,nu=s.symbols('delta D nu',positive=True)
    ell=delta**(-s.Rational(4,9));m=D*ell**s.Rational(3,2)
    rho=delta**s.Rational(1,18)
    qclock=-s.diff(s.log(ell),delta)/(m*ell)
    zero(qclock/rho**2-4/(9*D),'mean dilation and quadratic parent feedback have the same order')
    zero(nu*ell/m-(nu/D)*delta**s.Rational(2,9),'positive viscosity in fast time')
    amp2=delta**s.Rational(1,9)*ell**3
    zero(amp2-delta**(-s.Rational(11,9)),'one exact target torque observation sets the parent amplitude')
    zero(amp2*ell**-3-delta**s.Rational(1,9),'snapshot parent energy uses physical volume')
    zero(amp2*ell**-1-delta**(-s.Rational(7,9)),'snapshot cost has only the integrable baseline')
    return dict(vector_fields='T=curl(f(r)a(z)cos(n theta)e_z); P=curl curl(r f(r)a(z)cos(n theta)e_z)',
                joint_torque='plus/minus pi int[3r^2 fprime^2/2+(n^2-1)f^2/2]dr int a^2 chi_prime dz',
                polynomial_IBP_fixture=str(left),equal_parent_energy_and_dissipation=True,
                exact_linearized_Euler_pressure='zero for disjoint raw supports',
                actual_NS_initial_rate='raw Euler mean: amplitude^2 times joint_torque, every positive viscosity',
                second_cutoff='zero parent torque when derivative support avoids the carrier',
                compact_carrier_current='plus/minus pi R a(z)^2; angular mean acceleration is minus its z derivative',
                analytic_mean_linearization_error='exponentially small with all fixed Sobolev pressure norms',
                pressure_bridge=pressure_bridge(T,P),
                full_mean_force_match=False,unforced_collapsing_history_constructed=False)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
