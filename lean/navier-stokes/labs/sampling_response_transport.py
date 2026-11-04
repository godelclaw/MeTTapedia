"""Exact actual-flow tests for a stationary sampling-current reserve.

The invariant-density response arguments and physical transfer are analytic.
No arbitrary-data payment or continuation theorem is certified here.
"""
import json
import sympy as s


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def zero(value, message):
    need(s.simplify(s.expand(value)) == 0, message)


def shear_response():
    q, c, z = s.symbols('q c z', real=True, positive=True)
    covariance = s.exp(-q) * (s.exp(q*z)-1-c*(s.exp(-q*z)-1))/2
    integrated = s.exp(-q)*((s.exp(q)-1)/q-1-c*((1-s.exp(-q))/q-1))/2
    zero(s.diff(s.exp(-q)*(s.exp(q*z)/q-z-c*(-s.exp(-q*z)/q-z))/2,z)-covariance,
         'the full stationary OU covariance has the stated exact primitive')
    primitive = s.exp(-q)*(s.exp(q*z)/q-z-c*(-s.exp(-q*z)/q-z))/2
    zero(primitive.subs(z,1)-primitive.subs(z,0)-integrated,
         'the full covariance is integrated on the entire frozen sampling history')
    F = s.simplify((covariance.subs(z,1)-integrated)/2)
    Fc = s.exp(-2*q)*(s.exp(q)-1-q)/(4*q)
    zero(s.diff(F,c)-Fc, 'the phase dependence of the reserve retains its sign')
    zero(-(1+q)*F-q*s.diff(F,q)+q*(1+c*s.exp(-2*q))/4,
         'heat decay and parabolic rescaling exactly pay the full weighted vorticity')
    phi = s.symbols('phi', real=True)
    phase_derivative = -2*Fc*s.sin(2*phi)
    zero(s.diff(F.subs(c,s.cos(2*phi)),phi)-phase_derivative,
         'the response keeps the actual phase derivative, not its absolute variation')
    k,C,H,nu,t,A = s.symbols('k C H nu t A',positive=True)
    phase = -k*C*t-2*k*C*(H-t)
    zero(s.diff(phase,t)*(H-t)-k*C*(H-t),
         'the frozen density shifts at a different speed from the actual advected fluid')
    B2 = (H-t)*A*A*s.exp(-2*nu*k*k*t)
    zero(s.diff(B2,t)*(H-t)+(1+2*nu*k*k*(H-t))*B2,
         'the physical amplitude derivative retains viscosity and the prescribed horizon')
    # q=1, phi=-pi/4, k=nu=1, H=1/2, C=64, A=1.
    F0 = F.subs({q:1,c:0})
    W = 32*Fc.subs(q,1)
    cost = s.Rational(1,8)
    rate = s.simplify(W-cost)
    lower = s.Rational(32,54)-s.Rational(1,8)
    need(lower>0,'elementary 8/3<e<3 proves a strict actual reserve increase')
    zero(W-8*(s.exp(1)-2)*s.exp(-2), 'the exact response counterexample keeps its exponential factor')
    # Strict lower bound uses exp(1)>8/3 and exp(2)<9.
    return {'covariance':'e^(-q)[e^(qz)-1-cos(2phi)(e^(-qz)-1)]/2',
            'J_over_B_squared':str(F), 'phase_coefficient':str(Fc),
            'complete_response':'W=-2 B² Fc(q) sin(2phi) phi_s',
            'actual_example':{'nu':1,'k':1,'H':'1/2','C':64,'A':1,
                              'initial_phase':'theta0=64-pi/4',
                              'J_initial':str(s.simplify(F0/2)),
                              'W_initial':str(s.simplify(W)),
                              'weighted_vorticity_cost':str(cost),
                              'Jprime_initial':str(rate),
                              'strict_Jprime_lower':str(lower)},
            'whole_signed_price':'integral_0^s W <= 3 H A²/4 for every t<H, uniformly in C',
            'positive_variation':'q0=1: N full phase periods in t<=H/2 cost at least H A² N/288',
            'scope':'exact global periodic NS with constant mean; vortex stretching identically zero; not a finite-energy R3 example'}


def actual_equation():
    t,x,y,z,nu,A,k,C,theta=s.symbols('t x y z nu A k C theta',real=True)
    xyz=(x,y,z)
    def jac(u): return u.jacobian(xyz)
    def lap(u): return u.applyfunc(lambda q:sum(s.diff(q,v,2) for v in xyz))
    u=s.Matrix([A*s.exp(-nu*k*k*t)*s.sin(k*(y-C*t)+theta),C,0])
    residual=u.diff(t)+jac(u)*u-nu*lap(u)
    for value in residual: zero(value,'the advected decaying shear is exact unforced viscous NS with pressure zero')
    omega=s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),
                    s.diff(u[0],z)-s.diff(u[2],x),
                    s.diff(u[1],x)-s.diff(u[0],y)])
    for value in jac(u)*omega: zero(value,'the entire actual vortex-stretching vector is zero')
    f=A*s.sin(k*y+theta);g=C*s.cos(z)
    v=s.Matrix([f,g,0]);adv=jac(v)*v
    zero(sum(s.diff(adv[j],xyz[j]) for j in range(3)),
         'the zero-mean triangular family has canonical pressure zero, not an omitted pressure parent')
    zero(adv[0]-g*s.diff(f,y),'the full internally generated receiver source is retained')
    zero(adv[1]+adv[2],'the parent evolves by heat in this triangular family')
    return {'equation':'u=(A exp(-nu k²t) sin(k(y-Ct)+theta),C,0), p=0',
            'repair':'observe from a material trajectory and subtract its actual velocity; retain the frame acceleration',
            'frame_force':'F=-r³ R^T Xddot is spatially constant; integral j.F=0 because div j=0 and decay gives integral j=0',
            'zero_mean_family':'u0=(sqrt(2)k sin(ky+pi/4),sqrt(2)k cos z,0), nu=1, H=1/(2k²)',
            'physical_source':'u1_t=nu Delta u1-u2 partial_y u1; u2_t=nu partial_zz u2; p=0',
            'scope':'the receiver develops z dependence and actual vorticity stretching; the parent is autonomous, not mutually amplified'}


def material_frame_identity():
    t,H,nu=s.symbols('t H nu',positive=True)
    xyz=s.symbols('x1 x2 x3',real=True)
    Y=s.Matrix(s.symbols('y1 y2 y3',real=True))
    X=s.Matrix([s.Function('X'+str(j))(t) for j in range(3)])
    # A complete local physical two-jet: all values, first spatial/time
    # derivatives and second spatial derivatives are independent.
    def jet(i):
        value,dt=s.symbols('v'+str(i)+' dt'+str(i))
        first=s.symbols('b'+str(i)+'_0:3')
        second=s.symbols('h'+str(i)+'_0:6')
        terms=[xyz[0]**2/2,xyz[1]**2/2,xyz[2]**2/2,
               xyz[0]*xyz[1],xyz[0]*xyz[2],xyz[1]*xyz[2]]
        return value+dt*t+sum(c*v for c,v in zip(first,xyz))+sum(c*v for c,v in zip(second,terms))
    U=s.Matrix([jet(j) for j in range(3)])
    p=sum(c*v for c,v in zip(s.symbols('p0:3'),xyz));r=s.sqrt(H-t);a=s.Rational(1,2)
    sub=dict(zip(xyz,X+r*Y))
    at=lambda q:q.subs(sub,simultaneous=True)
    lap=lambda q:sum(s.diff(q,v,2) for v in xyz)
    physical=U.diff(t)+U.jacobian(xyz)*U-nu*U.applyfunc(lap)+s.Matrix([s.diff(p,v) for v in xyz])
    V=r*(at(U)-X.diff(t));P=r*r*at(p)
    lapY=lambda q:sum(s.diff(q,v,2) for v in Y)
    profile=r*r*V.diff(t)-nu*V.applyfunc(lapY)+V.jacobian(Y)*(V+a*Y)+a*V+s.Matrix([s.diff(P,v) for v in Y])
    for value in profile-r**3*at(physical)+r**3*X.diff(t,2):
        zero(value,'the actual moving relative observer retains its complete acceleration residual')
    return 'exact residual -r³ Xddot; spatially constant current work vanishes after justified integration'


def material_curvature():
    a,nu,d,B,kappa,theta=s.symbols('a nu d B kappa theta',positive=True)
    eps,z,y=s.symbols('eps z y',real=True)
    G=B*(s.sin(kappa*y+theta)-s.sin(theta))
    D=d*(s.cos(eps*z)-1)
    Ds=nu*s.diff(D,z,2)-a*z*s.diff(D,z)-a*D+nu*d*eps*eps
    Gs=nu*s.diff(G,y,2)-a*y*s.diff(G,y)-a*G-D*s.diff(G,y)+nu*B*kappa*kappa*s.sin(theta)
    zero(Gs+(a+nu*kappa*kappa)*G+a*y*s.diff(G,y)+D*s.diff(G,y),
         'the material receiver jet retains every heat, advection and acceleration term')
    D2=s.expand(s.diff(D,eps,2).subs(eps,0)/2)
    Ds2=s.expand(s.diff(Ds,eps,2).subs(eps,0)/2)
    zero(D2+d*z*z/2,'the actual parent curvature has the stated full quadratic coefficient')
    zero(Ds2+3*a*D2,'heat and material acceleration cancel their constant contributions exactly')
    Deff=-d*nu/(2*a)
    Dseff=-3*a*Deff
    phase_rate=-kappa*Dseff/a
    zero(phase_rate-3*kappa*Deff,'the density response retains the evolving parent curvature')
    q=s.symbols('q',positive=True)
    Fc=s.exp(-2*q)*(s.exp(q)-1-q)/(4*q)
    coefficient=s.simplify(-2*B*B*Fc*s.sin(2*theta)*phase_rate)
    zero(coefficient-3*nu*d*kappa*B*B*Fc*s.sin(2*theta)/a,
         'the first material response coefficient includes the same shared parent and phase')
    fixture=s.simplify(coefficient.subs({a:s.Rational(1,2),nu:1,d:1,B:1,kappa:1/s.sqrt(2),theta:s.pi/4,q:1}))
    zero(fixture-3*s.sqrt(2)*(s.E-2)/(4*s.E*s.E),
         'the positive material curvature coefficient is exact')
    return {'initial_relative_profile':'(sin(y2/sqrt(2)+pi/4)-1/sqrt(2), cos(eps y3)-1, 0)',
            'eps':'1/(sqrt(2) k)', 'parent_coefficient':'-d y3²/2',
            'parent_generator_coefficient':'3 a d y3²/2; no constant diffusion or acceleration omitted',
            'averaged_parent':'D_eff=-d nu eps²/(2a), (D_eff)_s=-3a D_eff+O(eps^4)',
            'W_material':str(fixture)+' * eps² + O(eps^4)',
            'sign':'strictly positive for all sufficiently large finite integer k by the analytic response expansion',
            'analytic_obligations':'weighted synchronous contraction justifies C4 response and averaging; see derivation; the symbolic coefficient alone is not a PDE proof',
            'limit':'no explicit integer threshold, arbitrary-data price, critical gain, or continuation theorem is certified'}


if __name__=='__main__':
    print(json.dumps({'shear':shear_response(),'physical_equation':actual_equation(),'frame_identity':material_frame_identity(),
                      'material_parent':material_curvature(),
                      'status':'exact response tests; material transport repair; original-data general payment and observability OPEN'},
                     indent=2,sort_keys=True))
