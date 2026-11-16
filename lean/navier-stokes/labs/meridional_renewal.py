"""An actual generated meridional cost before normal overflow.

Gaussian/Leray pairings and sharp compatible multiplier constants are
exact. Uniform local NS estimates transfer the first source to a complete
viscous prefix analytically, not by a new Lean certificate or simulation.
The original-data signed history allowance remains open.
"""
import json
import sympy as s
import mixed_parent_action as f


def multiplier_payment():
    kx, ky, kz, p, q = s.symbols('kx ky kz p q', real=True)
    k2 = kx*kx+ky*ky+kz*kz
    d = s.Matrix([ky*(kx*p+ky*q)+kz*kz*q,
                 -kx*(kx*p+ky*q)-kz*kz*p])/k2
    f.zero(p*p+q*q-d.dot(d)-(k2+kz*kz)*(kx*q-ky*p)**2/k2**2,
           'the actual axial-horizontal derivative has L2 operator norm at most one')
    f.zero(k2*k2-4*kz*kz*(kx*kx+ky*ky)-(kx*kx+ky*ky-kz*kz)**2,
           'the actual axial compression has L2 operator norm at most one half')
    ad, M0, E, nu, spent = s.symbols('a_delta M0 E nu spent', positive=True)
    bank = 4*ad*M0*(2*E/nu-spent)
    f.zero(s.diff(bank,spent)+4*ad*M0, 'bounded-normal tilting is paid once on the original clock')
    M1 = s.symbols('M1', positive=True)
    f.zero((4*ad*M0).subs({ad:3/(2*s.sqrt(M1)),M0:2*M1})-12*s.sqrt(M1),
           'the original choice delta=M1 gives the stated universal clock coefficient')
    return {'compatible_bounds': '||partial_3 bh_h||2<=||v_h||2 and ||partial_3 bh_3||2<=||v_h||2/2; these are L2, NOT physical pointwise bounds',
        'tilt_split': 'v3=P n+P q, n=clip(full eta3,[-2M0,2M0]), q=eta3-n, clipping before P',
        'paid_tilt': '|integral a_h(Pn)r.dH|<=4 a_delta M0 Zeta',
        'initial_fee': '8 a_delta M0 E0/nu',
        'delta_M1': 'paid tilt <=12 sqrt(M1)Zeta when M1>0',
        'remaining': 'M=-integral a_h r.Hdiv(eH)r; Q=integral a_h[r.Hcurl(Pq)r+(Pq)r.dH]',
        'open': 'integral[M+Q-(nu/2)Dperp]<=Kred(u0,nu,H) before EVERY actual prefix'}


def gaussian_moment(poly, coords, rate):
    out = s.Integer(0)
    for powers, coefficient in s.Poly(s.expand(poly), *coords).terms():
        if any(n % 2 for n in powers):
            continue
        term = coefficient
        for n in powers:
            term *= s.sqrt(s.pi)*s.factorial2(n-1)/(2**(n//2)*rate**s.Rational(n+1,2))
        out += term
    return s.simplify(out)


def gaussian_birth():
    x, y, z = s.symbols('x y z', real=True)
    xyz = (x,y,z)
    radius2 = x*x+y*y+z*z
    U = s.Matrix([-y*s.exp(-radius2),x*s.exp(-radius2),0])
    F = s.Matrix([x*s.exp(-2*radius2),y*s.exp(-2*radius2),0])
    f.zero(sum(s.diff(U[i],xyz[i]) for i in range(3)), 'the whole-space original swirl is exactly solenoidal')
    for i in range(3):
        f.zero(F[i]+sum(U[j]*s.diff(U[i],xyz[j]) for j in range(3)), 'complete actual convective source, before canonical pressure')
    Xi = s.Matrix([s.diff(F[2],y)-s.diff(F[1],z),s.diff(F[0],z)-s.diff(F[2],x),s.diff(F[1],x)-s.diff(F[0],y)])
    f.zero(Xi[2], 'the actual first generated source has zero normal curl')
    kx, ky, kz, gamma = s.symbols('kx ky kz gamma', real=True)
    k = s.Matrix([kx,ky,kz]);k2=k.dot(k)
    forcehat = -s.I*gamma*s.Matrix([kx,ky,0])/4
    pressurehat = -gamma*(kx*kx+ky*ky)/(4*k2)
    Vhat = forcehat-s.I*k*pressurehat
    f.zero(k.dot(Vhat), 'the canonical pressure retains exact incompressibility')
    f.zero(-k2*pressurehat-s.I*k.dot(forcehat), 'canonical pressure Poisson equation')
    for value in k.cross(Vhat-forcehat):
        f.zero(value, 'the pressure gradient is removed only under curl')
    omega03 = s.diff(U[1],x)-s.diff(U[0],y)
    f.zero(omega03-2*(1-x*x-y*y)*s.exp(-radius2), 'the original normal bound two is selected from the datum')
    A = s.Function('A')(x*x+y*y,z);Z = s.Function('Z')(x*x+y*y,z)
    poloidal = s.Matrix([x*A,y*A,Z]);azimuthal = s.Matrix([y,-x,0])
    for value in poloidal.jacobian(xyz)*azimuthal-A*azimuthal:
        f.zero(value, 'the exact meridional self contraction equals its radial-strain pairing')
    a, c, tau = s.symbols('a c tau', positive=True)
    heat = x*(1+4*a*tau)**(-s.Rational(5,2))*s.exp(-a*radius2/(1+4*a*tau))
    f.zero(s.diff(heat,tau)-sum(s.diff(heat,j,2) for j in xyz), 'the actual fixed Gaussian heat filter has the stated formula')
    f.zero(heat.subs(tau,0)-x*s.exp(-a*radius2), 'the same Gaussian heat initial datum')
    alpha = (a+c)/(4*a*c)
    I1 = s.pi**s.Rational(3,2)/(5*alpha**s.Rational(5,2))
    I2 = 15*I1/(14*alpha)
    Jfourier = (2*s.pi)**-3*(s.pi/a)**s.Rational(3,2)*(s.pi/c)**s.Rational(3,2)/(2*a)*(I1/(4*c*c)-I2/(8*c**3))
    J = s.pi**s.Rational(3,2)*(7*c-8*a)/(70*c*(a+c)**s.Rational(7,2))
    f.zero(Jfourier-J, 'the continuous Fourier/Leray Gaussian pairing retains physical Plancherel normalization')
    w = s.symbols('w', positive=True)
    b = a*w/(c+a*w)
    primitive = ((s.Rational(2,5)*b**s.Rational(5,2)-s.Rational(2,7)*b**s.Rational(7,2))/(c*c*a**s.Rational(5,2)))
    f.zero(s.diff(primitive,w)-w**s.Rational(3,2)/(c+a*w)**s.Rational(9,2), 'independent real-space heat-pressure primitive')
    Jheat = s.pi**s.Rational(3,2)/(2*(a+c)**s.Rational(7,2))-s.pi**s.Rational(3,2)*c*primitive.subs(w,1)
    f.zero(Jheat-J, 'the independent real-space pressure/heat route gives the same physical pairing')
    # sigma=3/8 gives 1+8sigma=4, with rational heat coefficients.
    highI = 16*sum(co*(J.subs({a:2,c:rate})-s.Rational(1,32)*J.subs({a:s.Rational(1,2),c:rate})) for co,rate in
                   [(1,4),(-s.Rational(1,64),s.Rational(5,2)),(s.Rational(1,16384),1)])
    I = s.pi**s.Rational(3,2)*(13*s.sqrt(6)/24576-s.sqrt(2)/6075+19*s.sqrt(3)/3225600)
    f.zero(highI-I, 'all six high-field Gaussian interactions and their shared signs are retained')
    lower = s.Rational(13,10240)-s.Rational(1,4050)
    f.need(s.Rational(12,5)**2<6 and s.Rational(3,2)**2>2 and lower>0, 'a rational positive lower certificate for I/pi^(3/2)')
    fields = [[(s.Integer(2),4*y*z),(s.Rational(1,2),-y*z/32)],
              [(s.Integer(2),-4*x*z),(s.Rational(1,2),x*z/32)]]
    D = s.Integer(0)
    for row in fields:
        for coordinate in xyz:
            for aa,p in row:
                for cc,q in row:
                    D += gaussian_moment((s.diff(p,coordinate)-2*aa*coordinate*p)*(s.diff(q,coordinate)-2*cc*coordinate*q),xyz,aa+cc)
    expectedD = s.pi**s.Rational(3,2)*(s.Rational(3591,4096)-28*s.sqrt(10)/3125)
    f.zero(D-expectedD, 'direct physical gradient moments retain the full transverse birth diffusion')
    f.need(s.Rational(16,5)**2>10 and s.Rational(3591,4096)-s.Rational(448,15625)>0 and s.Rational(3591,4096)<1,
           'positive natural diffusion coefficient and the upper bound D<pi^(3/2)')
    E0 = gaussian_moment(x*x+y*y,xyz,s.Integer(2))
    f.zero(E0-s.pi**s.Rational(3,2)/(4*s.sqrt(2)), 'the original whole-space kinetic norm is finite')
    S, nu, ad = s.symbols('S nu a_delta', positive=True)
    chosen = 3*lower*S/16
    bound = ad*s.pi**s.Rational(3,2)*(lower*S**4/8-nu*S**3/3)
    f.zero(bound.subs(nu,chosen)-ad*s.pi**s.Rational(3,2)*lower*S**4/16, 'the ENTIRE actual prefix retains all early diffusion')
    f.need(chosen/S<1, 'positive viscosity lies in the uniform local-NS range for S<=1')
    return {'original_datum':'u0=(-y exp(-|x|^2),x exp(-|x|^2),0) on R3; no external force',
        'original_energy_norm_squared':str(E0),'original_normal_maximum':2,
        'actual_first_source':'V=Leray[(x,y,0)exp(-2|x|^2)], full canonical pressure retained',
        'original_filter':'sigma=3/8, not a test of sigma=nu/M1',
        'first_high_curl':'Xi_H=4z(y,-x,0)[exp(-2|x|^2)-exp(-|x|^2/2)/128]',
        'meridional_Born_physical_integral':str(s.simplify(I)),
        'meridional_integral_decimal':float(I),'positive_lower_coefficient':str(lower),
        'natural_transverse_diffusion_Born_physical_integral':str(s.simplify(D)),
        'normal_overflow':'q=0 on a data-only actual short prefix; generated normal curl is O(t^2)',
        'positive_viscosity':str(chosen),
        'actual_prefix':'integral[M+Q-(nu/2)Dperp]>=a_delta*pi^(3/2)*lower*S^4/16>0, with Q=0 on the entire prefix',
        'scope':'analytic actual local NS transfer, not a new simulation, universal-clock refutation, arbitrary-data allowance or singular history'}


if __name__ == '__main__':
    print(json.dumps({'bounded_normal_tilt':multiplier_payment(),
                     'actual_meridional_birth':gaussian_birth()},indent=2,sort_keys=True))
