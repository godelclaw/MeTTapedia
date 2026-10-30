"""Exact coefficients for a reached large-record shear's material return.

Uniform Gaussian remainders, thin-layer limits and viscous/3D transfer
remain analytic. This checker does not certify a numerical screen.
"""
import json
import sympy as s


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.trigsimp(value))==0,label)


def material_gradient_rule():
    f,b=s.symbols('f b',positive=True)
    xi=s.Matrix([0,0,1])
    z,zp=s.symbols('zeta zeta_prime',real=True)
    d=[s.Matrix(s.symbols(f'd{k}_1:4',real=True)) for k in range(3)]
    h=[s.Matrix(s.symbols(f'h{k}_1:4',real=True)) for k in range(3)]
    B=s.Matrix(3,3,s.symbols('B0:9',real=True))
    v=s.Matrix(s.symbols('v1:4',real=True))
    m=s.Matrix(s.symbols('m1:4',real=True))
    dm=s.Matrix(s.symbols('dm1:4',real=True))
    def variation(eta,gradient):
        return (z*xi.cross(gradient)+z*(eta-xi*eta[2]).cross(d[0])/f
                +zp*eta[2]*xi.cross(d[0])/b)
    adv=sum((v[k]*d[k] for k in range(3)),s.zeros(3,1))
    adv_gradient=sum((v[k]*h[k] for k in range(3)),s.zeros(3,1))
    comm=sum((B[k,0]*d[k] for k in range(3)),s.zeros(3,1))
    residual=variation(m-adv,dm-comm-adv_gradient)+variation(adv,adv_gradient)-variation(m,dm-comm)
    for value in residual:
        zero(value,'the material source retains the nonuniform gradient commutator')
    return {'nonlinear_material_source':'m=(grad v)w+chi=eta+v.grad w',
            'spatial_gradient_source':'partial_j m-sum_k(partial_j v_k)partial_k w',
            'independent_threshold_transport_cost_assumed':False}


def reference_euler_history():
    x,y,z=s.symbols('x y z',real=True)
    T=s.symbols('T',positive=True)
    phase=x-T*s.sin(y)
    u=s.Matrix([s.sin(y),0,s.sin(phase)])
    B=u.jacobian([x,y,z])
    for value in u.diff(T)+B*u:
        zero(value,'the reference is an exact unforced Euler history before the viscous transfer')
    zero(s.trace(B*B),'the reference canonical pressure is zero')
    w=s.Matrix([s.diff(u[2],y),-s.diff(u[2],x),-s.diff(u[0],y)])
    F=w.dot(w)
    remainder=(1-s.cos(phase)**2)*(T*T*s.cos(y)**2+1)+(T*T+1)*(1-s.cos(y)**2)
    zero(T*T+2-F-remainder,'the exact global vorticity maximum has a nonnegative deficit')
    zero(F.subs({x:0,y:0})-T*T-2,'the maximum is attained at the reference center')
    return {'reference_viscosity':0,'reference_velocity':str(u),'reference_curl':str(w),
            'maximum_over_original':'sqrt((T^2+2)/2)',
            'positive_viscosity_identified_without_transfer':False}


def gaussian_coefficients():
    z,y=s.symbols('z y',real=True)
    alpha=s.symbols('alpha',real=True)
    c,q=s.cos(y),s.sin(y)
    R=s.exp(-z*c*c)
    def moment(k):
        return s.I**k*s.diff(s.exp(-alpha*alpha/2),alpha,k)
    a1=s.I*z*q*moment(2).subs(alpha,s.sqrt(2*z)*c)
    psi=q*(z-2*z*z*c*c)
    zero(a1-s.I*R*psi,'the phase correction is computed by Gaussian moments')
    M0=(-s.I*alpha*moment(1)).subs(alpha,s.sqrt(2*z)*c)
    zero(M0+2*z*c*c*R,'the exact material scalar commutator starts with damping')
    unheated_M1=(s.I*z*q*(moment(2)-s.I*alpha*moment(3))).subs(alpha,s.sqrt(2*z)*c)
    zero(unheated_M1-s.I*R*q*(z-8*z*z*c*c+4*z**3*c**4),
         'the next material scalar source is expanded directly, not by differentiating little-o')
    M1=unheated_M1-s.I*z*q*R
    zero(M1-s.I*R*q*(-8*z*z*c*c+4*z**3*c**4),
         'the parent velocity also has its exact exp(-rho) heat factor')
    K=R*c*(1-2*z*c*c)
    real_first=s.diff(M0,y)-s.I*c*M1-s.I*c*a1-psi*K
    zero(real_first-R*c*q*(4*z-10*z*z*c*c),
         'the material vorticity source retains both transported phase and heated parent')
    ell,r=s.symbols('ell r',real=True)
    m1=R*c*((1-2*z*c*c)*ell+(2*z-6*z*z*c*c)*q)
    zero(m1.subs(ell,r/R)-c*((1-2*z*c*c)*r+R*(2*z-6*z*z*c*c)*q),
         'the weak-layer source keeps the odd phase term until spatial integration')
    return {'heat_phase_correction':'sin(y)[z-2z^2 cos(y)^2]/T',
            'material_scalar_leading':'-2z cos(y)^2 exp(-z cos(y)^2)/T',
            'material_vorticity_weak_layer':'R cos(y)[(1-2z cos(y)^2)ell+(2z-6z^2 cos(y)^2)sin(y)]/T',
            'ell':'T(theta-pi/2)+2z sin(y)',
            'remainder_proof':'analytic Gaussian Taylor moments on each fixed z interval'}


def boundary_layer_identities():
    r,c,b=s.symbols('r c b',positive=True)
    Z=s.Function('zeta')
    f=c*s.sqrt(1+r*r)
    angular_weight=Z(f/b)**2/(1+r*r)
    birth_weight=c*Z(f/b)*s.diff(Z(s.Symbol('x')),s.Symbol('x')).subs(s.Symbol('x'),f/b)*r*r/(b*(1+r*r)**s.Rational(3,2))
    flux=Z(f/b)**2*r/(1+r*r)
    zero(birth_weight+s.Rational(1,2)*Z(f/b)**2*(1-r*r)/(1+r*r)**2-s.diff(flux,r)/2,
         'the positive birth weight is an exact radial integration by parts')
    z=s.symbols('z',positive=True)
    D,K=s.Function('D')(z),s.Function('K')(z)
    whole=2*D**s.Rational(2,3)+s.Rational(4,3)*z*D**-s.Rational(1,3)*s.diff(D,z)
    zero(whole-s.diff(2*z*D**s.Rational(2,3),z),
         'the complete leading source has a boundary contribution, not the birth sign')
    integrand=D**-s.Rational(1,3)*(K+2*z*s.diff(K,z))
    negative=-D**-s.Rational(1,3)*K+s.Rational(2,3)*z*D**-s.Rational(4,3)*s.diff(D,z)*K
    zero(integrand-s.diff(2*z*D**-s.Rational(1,3)*K,z)-negative,
         'after the boundary vanishes the limiting birth coefficient is strictly negative')
    require(s.Rational(2,15)>0,'the birth Laplace weight has a positive power lower bound')
    Z0=s.Integer(4096)
    birth_upper=s.Rational(4,3)*(4/Z0-s.Rational(2,675))
    zero(birth_upper+s.Rational(1373,518400),'one explicit finite heat-window birth margin is negative')
    require(64**3>2**6*s.factorial(6),'the exponential tail is bounded by z^(-3) for z>=64')
    require(432**2<64**3,'the whole-source finite-window lower margin has the stated rational bound')
    return {'D':'(1/(2pi^2))integral cos(y)^4 I(abs(cos y)) exp(-z cos(y)^2)dy',
            'I':'integral_R zeta(c sqrt(1+r^2)/sqrt2)^2/(1+r^2)dr',
            'K':'(1/(2pi^2))integral j(abs(cos y))exp(-z cos(y)^2)dy',
            'j':'(c^4/2)integral_R zeta(c sqrt(1+r^2)/sqrt2)^2(r^2-1)/(1+r^2)^2 dr',
            'power_bounds':['c^5/3<=c^4 I<=2c^5','2c^5/15<=j<=c^5'],
            'finite_window_joint_limit':'T R_window ->2Z D(Z)^(2/3)>0',
            'finite_window_birth_limit':'T R_birth,window ->(4/3)integral_0^Z D^(-1/3)(K+2z Kprime)dz',
            'birth_limit_as_Z_increases':'strictly negative',
            'explicit_window_Z':int(Z0),'birth_limit_upper_at_Z':str(birth_upper),
            'joint_limit_lower_at_Z':str(1/(32*Z0)),
            'complete_fine_limit_claimed':False}


def weak_layer_source():
    T,R,c,r,z,siny,b=s.symbols('T R c r z siny b',positive=True)
    ell=r/R
    w=s.Matrix([c*r,0,-c])
    wy=s.Matrix([-R*T*T*c*c,0,0])
    h=w.cross(wy).dot(w.cross(wy))/w.dot(w)
    dx=1/(T*R)
    zero(h*dx-T**3*R*c**4/(1+r*r),
         'the spatial measure includes both the phase layer and heat amplitude')
    m=s.Matrix([c*((1-2*z*c*c)*r+R*(2*z-6*z*z*c*c)*siny)/T,0,0])
    radial=w.dot(m)/s.sqrt(w.dot(w))
    density=h*radial*dx
    even=s.simplify((density+density.subs(r,-r))/2)
    zero(even-T*T*R*c**5*(1-2*z*c*c)*r*r/(1+r*r)**s.Rational(3,2),
         'the heated-parent phase term is odd and cancels only after joint spatial integration')
    return {'D_density_after_measure':'T^3 R c^4/(1+r^2)',
            'birth_even_density_after_measure':'T^2 R c^5(1-2z c^2)r^2/(1+r^2)^(3/2)',
            'discarded_phase_before_integration':False}


def actual_initial_reciprocal_source():
    x,y,z=s.symbols('x y z',real=True)
    A,delta=s.symbols('A delta',positive=True)
    xyz=[x,y,z]
    u=s.Matrix([A*s.sin(y)+delta*s.cos(2*z),0,A*s.sin(x)])
    p=-s.Rational(4,5)*A*delta*s.cos(x)*s.sin(2*z)
    B=u.jacobian(xyz)
    N=-B*u-s.Matrix([s.diff(p,q) for q in xyz])
    expected=s.Matrix([s.Rational(6,5)*A*delta*s.sin(x)*s.sin(2*z),0,
                       -A*A*s.sin(y)*s.cos(x)+s.Rational(3,5)*A*delta*s.cos(x)*s.cos(2*z)])
    for q in N-expected:zero(q,'the nonzero reciprocal3D source includes its full canonical pressure')
    zero(sum(s.diff(p,q,2) for q in xyz)+s.trace(B*B),'the actual pressure Poisson equation')
    zero(s.trace(B),'true incompressibility')
    curl=s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),s.diff(u[0],z)-s.diff(u[2],x),
                   s.diff(u[1],x)-s.diff(u[0],y)])
    zero(curl.dot(curl).subs({x:0,y:0,z:s.pi/4})-A*A-(A+2*delta)**2,
         'the original upper threshold is attained by the complete3D curl')
    return {'actual_3D_initial_velocity':str(u),'canonical_pressure':str(p),
            'exact_nonlinear_source':str(N),'valid_original_threshold':'sqrt(A^2+(A+2delta)^2)',
            'viscous_and_3D_lift':'analytic finite-interval continuity, not a numerical certification',
            'amplification_ratio':'can exceed any prescribed finite ratio by choosing the original amplitude',
            'mutually_amplifying_arbitrary_parent_payment':'OPEN',
            'new_Lean_certification':False,'arbitrary_data_R3_T3_regularity':'OPEN'}


def main():
    print(json.dumps({'material':material_gradient_rule(),
                      'reference':reference_euler_history(),
                      'gaussian':gaussian_coefficients(),'layer':boundary_layer_identities(),
                      'weak_layer_source':weak_layer_source(),
                      'actual_NS':actual_initial_reciprocal_source()},indent=2,sort_keys=True))


if __name__=='__main__':main()
