"""Scalar swirl entropies and an unobserved meridional stretching direction.

For actual smooth axisymmetric NS prefixes, set g=u_theta/r, a=u_r/r,
mu5=2*pi*r**3 dr dz. The lifted drift has divergence 2a. For s>0,
Phi_s(g)=|g|log(1+|g|/s), chi_s=g**2/(s+|g|), and

    H_s' + nu*int Phi_s''(g)|grad g|**2 = C_s,
    C_s = -2*int a*chi_s(g),
    J_s = ||u||2**2/s-H_s >= 0,
    J_s' + C_s + 2*nu*||curl u||2**2/s-nu*I_s = 0.

The last diffusion difference is nonnegative, but |C_s|<=||u||2**2.
This is an energy-class signed payment, not continuation control.
For a local density L(r,g), pointwise cancellation of every meridional
production requires r*L_r+2*L-2*g*L_g=0, hence L=r**(-2)*Psi(r*r*g).
This class is exactly physical-volume circulation functionals. It does
not include nonlocal, gradient, tensor, or coupled-parent reserves.

An actual-data test retains nonzero swirl. Write R2=x*x+y*y+z*z,
phi=z*(4*z*z-3*x*x-3*y*y)*exp(-R2),
M=(-x*phi_z,-y*phi_z,2*phi+x*phi_x+y*phi_y),
T=(-y,x,0)*exp(-R2). Initial fields A*M+c*T are smooth solenoidal
Schwartz fields. Opposite A give equal energy, enstrophy and swirl,
but opposite complete integrated stretching. A degree-three lifted
harmonic makes the compression of every radial function of g vanish
initially. This holds for arbitrary radial swirl and parent profiles.
It does not assert equality of subsequent swirl histories.

Concentrating the meridional part with fixed L2 energy preserves the
whole initial swirl field while producing stretching of order lambda**(9/2)
versus palinstrophy lambda**4. Thus an instantaneous enstrophy price
S<=theta*nu*Pal+K*Z with K determined only by that energy and swirl field
cannot hold uniformly. Dependence on full parent initial data is not
excluded. Strict initial signs persist on actual short local solutions;
no uniform interval, blowup, or arbitrary-history claim is made.

The polynomial and Gaussian checks below are exact. PDE integration,
local existence, classification by characteristics and concentration
are analytic arguments, not Lean-certified here. The power-weight
comparison is Shahmurov, arXiv:2605.01875v4, Theorem 3.1/Corollary 3.6.
"""

import json
import sympy as s


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def zero(value, label):
    value = s.factor(s.expand(value))
    if value != 0:
        value = s.simplify(value)
    require(value == 0, (label, value))


def scalar_reserve():
    g, h, a, nu = s.symbols('g h a nu', positive=True)
    phi = g*s.log(1+g/h)
    chi = g**2/(h+g)
    second = (g+2*h)/(g+h)**2
    zero(g*s.diff(phi, g)-phi-chi, 'the complete compression multiplier')
    zero(s.diff(phi, g, 2)-second, 'even entropy second derivative off zero')
    zero(2/h-second-g*(2*g+3*h)/(h*(g+h)**2), 'nonnegative diffusion slack')
    zero(a*a+g*g-2*a*chi-((a-g)**2+2*a*g*h/(g+h)),
         'absolute compression is at most radial-plus-swirl kinetic energy')
    E, Z, H, I, C = s.symbols('E Z H I C', real=True)
    Jprime = -2*nu*Z/h-(C-nu*I)
    zero(Jprime+C+2*nu*Z/h-nu*I, 'full unforced reserve balance')
    work, torque = s.symbols('work torque', real=True)
    forced = (-2*nu*Z+2*work)/h-(C-nu*I+torque)
    zero(forced+C+2*nu*Z/h-nu*I-(2*work/h-torque),
         'independent torque survives zero total force work')
    return dict(
        entropy='Phi_h(g)=|g| log(1+|g|/h), h>0 fixed from original data',
        stock='J=E/h-H>=0 since log(1+x)<=x',
        payment='Jprime+C+(2nu Z/h-nu I)=0, final diffusion difference>=0',
        limitation='|C|<=E; a finite signed payment does not control enstrophy',
        no_probability_identification_for_signed_g=True)


def local_classification():
    r = s.symbols('r', positive=True)
    g, xi = s.symbols('g xi', real=True)
    Psi, L = s.Function('Psi'), s.Function('L')
    candidate = Psi(r*r*g)/r**2
    zero(r*s.diff(candidate, r)+2*candidate-2*g*s.diff(candidate, g),
         'general circulation solution of pointwise compression cancellation')
    rho, eta, L0, Lr, Lg, t = s.symbols('rho eta L0 Lr Lg t', real=True)
    jet = L0+Lr*(r-rho)+Lg*(g-eta)
    curve = s.exp(2*t)*jet.subs({r:rho*s.exp(t), g:eta*s.exp(-2*t)})
    zero(s.diff(curve,t).subs(t,0)-(2*L0+rho*Lr-2*eta*Lg),
         'converse characteristic derivative, with every first jet independent')
    p, alpha = s.symbols('p alpha', real=True)
    density = r**(alpha-3)*g**p
    zero(s.simplify((r*s.diff(density,r)+2*density-2*g*s.diff(density,g))/density)
         -(alpha-2*p-1), 'power-weight comparison in lifted measure')
    zero((2*p+1)-(2*p-2)-3, 'three-power gap between cancellation and scale invariance')
    return dict(
        scope='pointwise cancellation for local time-independent L(r,g), no gradients or hidden state',
        general_solution='L(r,g)=r^-2 Psi(r^2 g); integrated stock=int_R3 Psi(Gamma)',
        converse='d_r[r^2 L(r,xi/r^2)]=r*(r L_r+2L-2g L_g)',
        scaling='every fixed Psi circulation stock scales lambda^-3 under NS concentration',
        power_weight_comparison='alpha_cancel=2p+1, alpha_scale=2p-2',
        integrated_cancellations_not_classified=True)


def angular_mean(poly, r, z, radius_squared):
    """Normalized S4 moments, with four transverse coordinates of radius r."""
    out = 0
    for (i,j), coefficient in s.Poly(s.expand(poly),r,z).terms():
        require(i % 2 == 0, 'radial polynomial must be Cartesian-smooth')
        if j % 2:
            continue
        i, j = i//2, j//2
        for k in range(i+1):
            out += (coefficient*s.binomial(i,k)*(-1)**k*radius_squared**(i+j)
                    *s.rf(s.Rational(1,2),j+k)/s.rf(s.Rational(5,2),j+k))
    return s.factor(out)


def whole_profile_annihilator():
    r = s.symbols('r', positive=True)
    z, R2, f0, f1, f2 = s.symbols('z R2 f0 f1 f2', real=True)
    H = z*(4*z*z-3*r*r)
    zero(s.diff(H,r,2)+3*s.diff(H,r)/r+s.diff(H,z,2),
         'degree-three harmonic in four transverse dimensions plus z')
    zero(r*s.diff(H,r)+z*s.diff(H,z)-3*H, 'harmonic homogeneity')
    a = -s.diff(H,z)*f0-2*z*H*f1
    radial_drift = f0*(-(r*r+z*z)*s.diff(H,z)+5*z*H)
    q = -H*(4*(r*r+z*z)*f2+22*f1)
    zero(angular_mean(a,r,z,R2), 'every radial swirl entropy sees zero compression initially')
    zero(angular_mean(radial_drift,r,z,R2), 'every radial test sees zero radial transport initially')
    zero(angular_mean(z*q,r,z,R2), 'full meridional vorticity misses the radial swirl source')
    return dict(
        harmonic='H3=z(4z^2-3r^2)',
        arbitrary_parent='phi=H3*f(r^2+z^2), q=-H3*(4R2*fsecond+22*ffirst)',
        arbitrary_swirl='g=G(r^2+z^2)',
        vanished_S4_means=['a','b dot (x_h,z)','z*q'],
        physical_consequence='C_Phi=0 initially for every scalar Phi(g); all cross stretching with radial swirl integrates to zero',
        time_scope='initial tangent only; geometry and parents subsequently evolve')


def gaussian_integral(poly, variables, rate):
    """Cartesian moments, normalized as an ordinary physical R3 integral."""
    value = 0
    rate = s.sympify(rate)
    for powers, coefficient in s.Poly(s.expand(poly),*variables).terms():
        if any(j % 2 for j in powers):
            continue
        for j in powers:
            coefficient *= s.factorial2(j-1)/(2**(j//2)*rate**s.Rational(j+1,2))
        value += coefficient
    return s.factor(value*s.pi**s.Rational(3,2))


def lifted_integral(poly, r, z, rate):
    """Independent cylindrical moments in mu5=2pi*r^3 dr dz."""
    value = 0
    rate = s.sympify(rate)
    for (i,j), coefficient in s.Poly(s.expand(poly),r,z).terms():
        if j % 2:
            continue
        value += (coefficient*s.gamma(s.Rational(i+4,2))*s.gamma(s.Rational(j+1,2))
                  /rate**s.Rational(i+j+5,2))
    return s.factor(s.pi*value)


def physical_fixture():
    x,y,z,A,c = s.symbols('x y z A c',real=True)
    xyz=(x,y,z)
    R2=x*x+y*y+z*z
    H=z*(4*z*z-3*x*x-3*y*y)
    derivative=lambda f,j:s.diff(f,j)-2*j*f
    mer=s.Matrix([-x*derivative(H,z),-y*derivative(H,z),
                  2*H+x*derivative(H,x)+y*derivative(H,y)])
    swirl=s.Matrix([-y,x,0])
    u=A*mer+c*swirl
    B=u.jacobian(xyz)-2*u*s.Matrix([[x,y,z]])
    zero(s.trace(B),'actual Cartesian incompressibility, all amplitudes')
    omega=s.Matrix([B[2,1]-B[1,2],B[0,2]-B[2,0],B[1,0]-B[0,1]])
    q=(22-4*R2)*H
    expected_mer=s.Matrix([-y*q,x*q,0])
    for v in omega.subs({A:1,c:0})-expected_mer:
        zero(v,'independent streamfunction and Cartesian curl')
    E=gaussian_integral(u.dot(u),xyz,2)
    Z=gaussian_integral(omega.dot(omega),xyz,2)
    Pal=gaussian_integral(sum(derivative(v,j)**2 for v in omega for j in xyz),xyz,2)
    S=gaussian_integral((omega.T*B*omega)[0],xyz,3)
    expected=[s.sqrt(2)*s.pi**s.Rational(3,2)*(231*A*A+8*c*c)/64,
              s.sqrt(2)*s.pi**s.Rational(3,2)*(3003*A*A+40*c*c)/64,
              35*s.sqrt(2)*s.pi**s.Rational(3,2)*(1287*A*A+8*c*c)/64,
              -64*s.sqrt(3)*s.pi**s.Rational(3,2)*A**3/9]
    for name,actual,want in zip(['E','Z','Pal','S'],[E,Z,Pal,S],expected):
        zero(actual-want,('full physical Gaussian moment',name))
    r=s.symbols('r',positive=True)
    Hr=z*(4*z*z-3*r*r)
    qr=(22-4*(r*r+z*z))*Hr
    ar=-s.diff(Hr,z)+2*z*Hr
    zero(lifted_integral(ar*qr**2,r,z,3)-S.subs(A,1),
         'independent lifted meridional calculation retains the whole stretching')
    for obs in (E,Z,Pal):
        zero(obs-obs.subs(A,-A),'opposite meridional parents retain the shared norm')
    zero(S+S.subs(A,-A),'opposite parents reverse the full stretching')
    unit=s.sqrt(2)*s.pi**s.Rational(3,2)
    # sqrt(3/2)>1, so this rational bound proves strictly positive NS growth.
    lower=(s.Rational(64,9)*256**3-s.Rational(35,64)*(1287*256**2+8))
    require(lower>0,'explicit positive-viscosity initial enstrophy growth')
    require(S.subs({A:-256,c:1})>Pal.subs({A:-256,c:1}),
            'full NS half-enstrophy rate is positive at nu=1')
    return dict(E=str(E),Z=str(Z),Pal=str(Pal),S=str(S),
        independent_cartesian_and_lifted_calculations_agree=True,
        opposite_parent_norms_equal=True,nonzero_swirl_retained=True,
        example={'A':-256,'c':1,'nu':1,'half_Zprime_divided_by_sqrt2_pi3half_lower':str(lower)},
        full_pressure='the actual canonical pressure is retained; its curl is zero in the exact NS enstrophy identity',
        actual_history='smooth local unforced solutions exist for these data; strict growth persists briefly, no common duration claimed')


def multiscale_gaussian():
    """Retain every mixed stretching term with independent Gaussian widths."""
    x,y,z=s.symbols('x y z',real=True)
    k=s.symbols('k',positive=True)
    xyz=(x,y,z)
    H=z*(4*z*z-3*x*x-3*y*y)
    derivative=lambda f,j,rate:s.diff(f,j)-2*rate*j*f
    M=s.Matrix([-x*derivative(H,z,k),-y*derivative(H,z,k),
                2*H+x*derivative(H,x,k)+y*derivative(H,y,k)])
    T=s.Matrix([-y,x,0])
    jac=lambda v,rate:v.jacobian(xyz)-2*rate*v*s.Matrix([[x,y,z]])
    Bm,Bt=jac(M,k),jac(T,1)
    curl=lambda B:s.Matrix([B[2,1]-B[1,2],B[0,2]-B[2,0],B[1,0]-B[0,1]])
    wm,wt=curl(Bm),curl(Bt)
    mixed=(wt.T*Bm*wt+wm.T*Bt*wt+wt.T*Bt*wm)[0]
    zero(gaussian_integral(mixed,xyz,k+2),'all mixed stretching, arbitrary relative Gaussian width')
    # Terms with two meridional and one swirl factor are also retained.
    odd_swirl=(wm.T*Bm*wt+wt.T*Bm*wm+wm.T*Bt*wm)[0]
    zero(s.expand(odd_swirl),'the other full cubic mixed sector vanishes pointwise')
    zero(M.dot(T),'pointwise kinetic cross term')
    zero(wm.dot(wt),'pointwise enstrophy cross term')
    zero(sum(derivative(wm[i],j,k)*derivative(wt[i],j,1)
             for i in range(3) for j in xyz),'complete palinstrophy cross term')
    S=gaussian_integral((wm.T*Bm*wm)[0],xyz,3*k)
    zero(S+64*s.sqrt(3)*s.pi**s.Rational(3,2)/(9*k**s.Rational(9,2)),
         'unmixed stretching at every Gaussian width')
    return dict(relative_width='k>0 arbitrary',mixed_stretching='zero after exact full physical integration',
                other_cubic_sector='zero pointwise',kinetic_enstrophy_palinstrophy_cross_terms='zero pointwise',
                meridional_stretching=str(S),finite_sample_interpolation_used=False)


def concentration():
    # Compute exponents from the changes of physical variables and time.
    beta=s.Rational(3,2)
    energy=2*beta-3
    enstrophy=2*(beta+1)-3
    palinstrophy=2*(beta+2)-3
    stretching=3*(beta+1)-3
    zero(energy,'parent concentration retains its entire kinetic energy')
    zero(enstrophy-2,'enstrophy concentration exponent')
    zero(palinstrophy-4,'palinstrophy concentration exponent')
    zero(stretching-s.Rational(9,2),'complete stretching concentration exponent')
    require(stretching>palinstrophy>enstrophy,'fixed energy and swirl cannot price stretching by Pal and Z')
    return dict(
        initial_field='u_lambda=lambda^(3/2)*(-M)(lambda*x)+c*T(x), c nonzero fixed',
        invariants='entire initial swirl field, kinetic energy, all scalar swirl/circulation functionals; C_Phi(0)=0',
        E_parent_exponent=str(energy),Z_parent_exponent=str(enstrophy),
        Pal_parent_exponent=str(palinstrophy),S_parent_exponent=str(stretching),
        failed_uniform_price='S<=theta*nu*Pal+K*Z with finite fixed K determined only by that energy and initial swirl field',
        full_original_data_payment_refuted=False,
        all_history_payment_refuted=False,
        regularity_refuted=False,
        domain='axisymmetric R3 only; no periodic analogue claimed')


def main():
    print(json.dumps(dict(scalar_reserve=scalar_reserve(),
        pointwise_local_classification=local_classification(),
        uniform_profile_annihilator=whole_profile_annihilator(),
        actual_NS_initial_data=physical_fixture(),
        independent_width_verification=multiscale_gaussian(),
        concentration=concentration(),
        scope='exact finite checks; continuum conclusions analytic; no new Lean or global theorem'),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
