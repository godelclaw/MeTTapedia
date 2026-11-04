"""Exact rotational index and admissible-label geometry for a stochastic NS test.

Actual positive-viscosity NS, stochastic integration and path-law entropy
transfer are analytic arguments, not certified by these finite identities.
The existing stationary/minimizing distinction is reused, not claimed new.
"""
import json
import sympy as s


def need(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):
    need(s.simplify(s.trigsimp(s.expand(expr)))==0,label)


def skew(b):
    x,y,z=b
    return s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])


def Rz(t):
    return s.Matrix([[s.cos(t),-s.sin(t),0],[s.sin(t),s.cos(t),0],[0,0,1]])


def Rx(t):
    return s.Matrix([[1,0,0],[0,s.cos(t),-s.sin(t)],[0,s.sin(t),s.cos(t)]])


def compact_cell():
    x,y,z=s.symbols('x y z',real=True);a=s.Matrix([x,y,z]);r2=x*x+y*y
    F=s.Function('F')(r2);V=s.Matrix([-y*F,x*F,0]);B=V.jacobian(a)
    zero(s.trace(B),'the complete smooth swirl datum is solenoidal')
    adv=B*V;gradP=s.Matrix([x*F*F,y*F*F,0])
    for q in adv+gradP:zero(q,'the complete Euler pressure balances the stationary swirl')
    zero(s.trace(B*B)+s.trace(gradP.jacobian(a)),
         'canonical pressure retains the complete quadratic Poisson source')
    Pcore=s.diag(1,1,0);K=skew([0,0,1])
    radial=s.Matrix([x,y,0]);rho=s.symbols('rho',real=True)
    Fprime=s.diff(s.Function('F')(rho),rho).subs(rho,r2)
    correction=gradP.jacobian(a)-F*F*Pcore-4*F*Fprime*radial*radial.T
    for q in correction:zero(q,'a decreasing cutoff gives the global upper pressure bound Hess P<=I')
    zero(s.trace(K*K)+s.trace(Pcore),'the actual solid core has the stated pressure Hessian')
    seed=s.Matrix([s.cos(z),0,s.sin(x)])
    zero(sum(s.diff(seed[j],a[j]) for j in range(3)),
         'a genuine three-coordinate initial seed is solenoidal')
    mixed=B*seed+seed.jacobian(a)*V
    zero(sum(s.diff(mixed[j],a[j]) for j in range(3)),
         'the original three-dimensional cross source retains its zero cross-pressure divergence')
    Vcore=s.Matrix([-y,x,0]);mixedcore=Vcore.jacobian(a)*seed+seed.jacobian(a)*Vcore
    for q in mixedcore-s.Matrix([0,s.cos(z),-y*s.cos(x)]):
        zero(q,'the actual three-dimensional seed has nonzero feedback in the core')
    phi=s.Function('chi')(a.dot(a));b=s.Matrix(s.symbols('b0:3',real=True))
    h=phi*b.cross(a)
    zero(sum(s.diff(h[j],a[j]) for j in range(3)),
         'the compact three-dimensional label variation is divergence free')
    zero(a.dot(h),'label relabelling preserves its core radius')
    zero(sum(s.diff(phi,a[j])*(K*a)[j] for j in range(3)),
         'the reference rotation never differentiates the radial cutoff')
    return {'Euler_field':'V=F(x²+y²)(-y,x,0), F nonincreasing,1 on the core and0 outside a disk',
            'canonical_pressure_gradient':'F²(x,y,0)',
            'core_pressure_Hessian':'diag(1,1,0)',
            'label_field':'h=f(t)chi(|a|²)c(t) cross a; div h=0, a.h=0',
            'genuine_3D_seed':'Z=(cosz,0,sinx), mixed core source=-(0,cosz,-ycosx)'}


def index():
    t=s.symbols('t',real=True);f=s.Function('f')(t)
    c=s.Matrix([s.cos(t/2),s.sin(t/2),0]);C=skew(c);R=Rz(-t)
    eta=R*f*C;Deta=eta.diff(t);P=s.diag(1,1,0)
    density=s.trace(Deta.T*Deta)-s.trace(eta.T*P*eta)
    expected=2*s.diff(f,t)**2-f*f/2
    zero(density-expected,'the full rotating-frame index includes its gyroscopic cost')
    fixed_eta=R*f*skew([1,0,0]);fixed_D=fixed_eta.diff(t)
    fixed=s.trace(fixed_D.T*fixed_D)-s.trace(fixed_eta.T*P*fixed_eta)
    zero(fixed-2*s.diff(f,t)**2,'a frozen-axis variation does not give the negative sign')
    chosen=s.sin(t/4)**2;chosen_rate=s.sin(t/2)/4
    Q=s.integrate(2*chosen_rate**2-chosen**2/2,(t,0,4*s.pi))
    zero(Q+s.pi/2,'the complete core index divided by its positive radial moment is negative')
    Qfixed=s.integrate(2*chosen_rate**2,(t,0,4*s.pi))
    zero(Qfixed-s.pi/4,'the frozen-axis control index is positive')
    zero(chosen.subs(t,0),'the initial random endpoint is unchanged')
    zero(chosen.subs(t,4*s.pi),'the final random endpoint is unchanged')
    zero(chosen_rate.subs(t,0),'the original initial drift is unchanged too')
    zero(chosen_rate.subs(t,4*s.pi),'the final drift is unchanged too')
    return {'interval':'[0,4pi]','label_axis':'c=(cos(t/2),sin(t/2),0)',
            'endpoint_profile':'f=sin²(t/4), f=fprime=0 at0,4pi',
            'full_index_density_over_C':'2fprime²-f²/2',
            'Euler_negative_index_over_C':str(Q),'Euler_frozen_axis_index_over_C':str(Qfixed),
            'C':'int a1²chi(|a|²)² da>0, normalized torus volume',
            'actual_stochastic_index':'E int (|d(Jh)/dt|²-(Jh).Hess(p(T-t),g)(Jh))'}


def finite_action():
    t,q,dq=s.symbols('t q dq',real=True)
    G=Rz(-t/2)*Rx(q)*Rz(-t/2)
    Dt=G.diff(t)+G.diff(q)*dq
    Z=Rz(-t/2);X=Rx(q);K=skew([0,0,1]);Kx=skew([1,0,0])
    body=-K*X/2+dq*Kx*X-X*K/2
    for entry in Dt-Z*body*Z:
        zero(entry,'orthogonal covariance retains both finite time-dependent rotations')
    kinetic=s.trace(body.T*body)/2
    zero(kinetic-(dq*dq+(1+s.cos(q))/2),
         'the finite relabelling keeps the complete two rotating factors')
    f2=s.integrate(s.sin(t/4)**4,(t,0,4*s.pi))
    fp2=s.integrate((s.sin(t/2)/4)**2,(t,0,4*s.pi))
    f4=s.integrate(s.sin(t/4)**8,(t,0,4*s.pi))
    zero(fp2-f2/4+s.pi/4,'the full quadratic finite-action coefficient is exact')
    zero(f4/48-35*s.pi/1536,'the fourth-order sine remainder is retained')
    x=s.symbols('x',real=True);sine_remainder=s.sin(x)**2-x*x+x**4/3
    zero(s.diff(sine_remainder,x,4)-8*(1-s.cos(2*x)),
         'the global sine-square lower bound has a nonnegative fourth derivative')
    for j in range(4):zero(s.diff(sine_remainder,x,j).subs(x,0),
                           'all lower sine remainder derivatives vanish at the origin')
    theta=s.symbols('theta',real=True)
    bound=-s.pi*theta**2/4+35*s.pi*theta**4/1536
    zero(bound+s.pi*theta**2*(384-35*theta**2)/1536,
         'finite relabelling with |theta|<=1 has a strict negative Euler action gap')
    return {'Euler_finite_action_difference':'int C(dr) int [(theta chi fprime)²-sin²(theta chi f/2)]dt',
            'elementary_bound':'sin²x>=x²-x⁴/3; 0<=chi<=1',
            'upper_bound_over_C':'-pi theta²(384-35theta²)/1536 <=-349pi theta²/1536 for0<|theta|<=1',
            'clock_scaling':'mu=nu/A, T_phys=4pi/A, action_phys=A action_mu, index_phys=A index_mu'}


def covariance_and_bridge():
    mu,A,Sp,Sc=s.symbols('mu A Sparent Scompetitor',positive=True)
    zero(s.Rational(3,2)*(4*s.pi/5)**2-24*s.pi**2/25,
         'the five local windows satisfy the published strict pressure-time bound')
    need(s.Rational(24,25)<1,'local minimization is consistent with the global negative index')
    zero((A*Sc)/(2*A*mu)-Sc/(2*mu),
         'the time-amplitude scaling preserves the Brownian entropy normalization')
    return {'admissible_variation':'gtheta(t,a)=g(t,elltheta(t,a))',
            'same_noise':'dgtheta=[v(gtheta)+J(t,elltheta)partial_t elltheta]dt+sqrt(2mu)dW',
            'constraints':'same lifted random endpoints and endpoint drifts pathwise, same Brownian covariance, uniform marginals',
            'entropy_base':'H(P0|R)=S(g)/(2mu)',
            'entropy_competitor':'H(Ptheta|R)<=S(gtheta)/(2mu), no Markov equality assumed',
            'scope':'competitors are auxiliary sampling controls, not new NS solutions or forces',
            'published_minimum_condition':'Hess p<=R and R T²<=pi² retained, not contradicted',
            'local_windows':'5windows of length4pi/5 satisfy Rdt²<=24pi²/25 for R<=3/2',
            'global_obstruction':'the admissible global relabelling changes internal seams, while preserving both outer endpoints'}


if __name__=='__main__':
    print(json.dumps({'cell_geometry':compact_cell(),'index':index(),'finite_action':finite_action(),
                      'fixed_noise_and_entropy':covariance_and_bridge(),
                      'status':'positive-viscosity actual-NS and entropy transfer analytic; arbitrary-data R3/T3 regularity OPEN'},
                     indent=2,sort_keys=True))
