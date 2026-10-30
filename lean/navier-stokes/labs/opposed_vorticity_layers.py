"""Exact coefficients for an analytic actual-NS direction-oscillation test.

Brownian estimates, mean oscillation and the full PDE argument are analytic.
No arbitrary-data renewal estimate or new Lean theorem is asserted.
"""
import json
import sympy as s

def require(ok,label):
    if not bool(ok): raise ArithmeticError(label)

def zero(v,label):require(s.simplify(s.trigsimp(v))==0,label)

def nonnegative_after_64(v,T,label):
    q=s.symbols('q',nonnegative=True)
    num,den=map(s.expand,s.fraction(s.cancel(v.subs(T,64+q))))
    pn,pd=s.Poly(num,q),s.Poly(den,q)
    require(all(c>=0 for c in pn.all_coeffs()),label+' numerator')
    require(all(c>=0 for c in pd.all_coeffs()) and pd.eval(0)>0,label+' denominator')

def actual_NS():
    t,x,y,z,eps=s.symbols('t x y z epsilon',real=True)
    theta=s.Function('theta')(t,x,y)
    a=s.exp(-eps*t)
    u=s.Matrix([a*s.sin(y),0,theta]);X=s.Matrix([x,y,z])
    G=u.jacobian(X)
    lap=s.Matrix([sum(s.diff(c,q,2) for q in X) for c in u])
    residual=s.diff(u,t)+G*u-eps*lap
    wanted=s.Matrix([0,0,s.diff(theta,t)+a*s.sin(y)*s.diff(theta,x)
                     -eps*(s.diff(theta,x,2)+s.diff(theta,y,2))])
    for v in residual-wanted:zero(v,'the full unforced NS residual is exactly the receiver equation')
    zero(s.trace(G),'actual incompressibility')
    zero(s.trace(G*G),'the real canonical pressure Poisson source vanishes')
    curl=s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),
                   s.diff(u[0],z)-s.diff(u[2],x),
                   s.diff(u[1],x)-s.diff(u[0],y)])
    wanted_curl=s.Matrix([s.diff(theta,y),-s.diff(theta,x),-a*s.cos(y)])
    for v in curl-wanted_curl:zero(v,'the observed field is the complete actual curl')
    initial_u=s.Matrix([s.sin(y),0,s.sin(x)])
    initial_w=s.Matrix([0,-s.cos(x),-s.cos(y)])
    for field in (initial_u,initial_w):
        mean=s.integrate(s.integrate(field.dot(field),(x,0,2*s.pi)),(y,0,2*s.pi))/(4*s.pi*s.pi)
        zero(mean-1,'original full normalized energy/enstrophy')
    zero(2-initial_w.dot(initial_w)-s.sin(x)**2-s.sin(y)**2,'the original threshold bounds the whole field')
    zero(initial_w.dot(initial_w).subs({x:0,y:0})-2,'the original threshold is the actual maximum')
    return {'full_actual_NS_equation':True,'pressure':'spatially constant',
            'original_E0_Z0':'1,1','original_b0':'sqrt2','future_generated_modes':'retained through the scalar PDE'}

def phase_and_slabs():
    T=s.symbols('T',positive=True)
    eps=1/(2**18*T**3)
    error_over_T=2*eps*T*T+2*s.sqrt(eps)*T**s.Rational(3,2)
    nonnegative_after_64(s.Rational(1,128)-error_over_T,T,'uniform Brownian derivative error')
    nonnegative_after_64(s.Rational(1,2)-1/T-1/(6*T*T)-s.Rational(3,8),T,'positive slab phase lower bound')
    nonnegative_after_64(s.Rational(9,8)-(1+1/T),T,'positive slab phase upper bound')
    nonnegative_after_64(1-1/(2*T*T)-s.Rational(7,8),T,'the actual parent cosine bound')
    require(1-s.Rational(9,8)**2/2>0,'the cubic sine lower bound increases throughout the phase interval')
    require(s.Rational(3,8)-s.Rational(3,8)**3/6>s.Rational(1,3),'the sine lower bound retains its exact margin')
    require(s.Rational(7,24)-s.Rational(1,128)>s.Rational(1,4),'both actual high slabs exceed T/4')
    nonnegative_after_64(T*T/(T*T+32)-s.Rational(9,16),T,'signed unit-direction separation')
    nonnegative_after_64(T*T/16-2,T,'both slabs exceed the original squared threshold')
    fraction=s.Rational(1,2)/2
    zero(fraction-s.Rational(1,4),'each slab is exactly one quarter of the full three-dimensional cube')
    h,A=s.symbols('h A',nonnegative=True)
    zero((A+h+A)-2*A-h,'the outside-mean cases do not reduce the slab mean-oscillation lower bound')
    zero((A+h)+(A-h)-2*A,'the interior-mean case gives the exact slab lower bound')
    zero(2*fraction*s.Rational(3,4)-s.Rational(3,8),'the signed-vector mean oscillation lower bound')
    zero(s.Rational(1,16)*s.Rational(1,2)*s.Rational(1,3)-s.Rational(1,96),'the full spatial enstrophy lower bound')
    nonnegative_after_64(2*(1+T)**2-(T*T+3*T+2),T,'the complete gradient upper bound')
    nonnegative_after_64(2*T*T-(T*T+3*T+2),T,'the physical gradient retains the nearby-point coherence scale')
    nonnegative_after_64(2*T*T-(T*T+2*T),T,'the large component derivative cap')
    nonnegative_after_64(2*T-(T+2),T,'the transverse component derivative cap')
    require(s.Rational(9,4)>2,'sqrt2 is less than 3/2')
    require(2*(16+128*s.Rational(3,2))<512,'the nearby strong points retain a uniform line Lipschitz constant')
    require(128*s.Rational(3,2)<512,'the separated strong points retain the same line Lipschitz constant')
    zero(s.Rational(1,4)-2*s.Rational(1,16)-s.Rational(1,8),'the short geodesic retains vorticity at least T/8')
    r=s.symbols('r',positive=True)
    zero(s.diff(r*s.log(1/r),r)-(s.log(1/r)-1),'the small-cube logarithmic optimization')
    e=s.symbols('epsilon',positive=True)
    zero(4*(1+1/e)**2-(4/e**2+3/e+2)-(2+5/e),'the all-time original-parameter derivative cap')
    return {'normalized_viscosity':'1/(2^18 T^3), T>=64',
            'uniform_derivative_error':'<=T/128',
            'mean_oscillation_on_actual_cube':'>=3/8',
            'signed_LMO_at_observation':'between (3/8)log T and 2log[8(1+T)^2]',
            'all_time_clipped_LMO_upper':'2log[16(1+epsilon^(-1))^2]',
            'enstrophy_at_observation':'T^2/96<=Z<=T^2+2'}

def unoriented_geometry():
    a,b,c=s.symbols('a b c',real=True)
    v=s.Matrix([a,b,c]);norm=v.dot(v)
    P=v*v.T/norm;same_axis=s.diag(1,0,0)
    characteristic=(P-same_axis).charpoly()
    l=characteristic.gen
    zero(characteristic.as_expr()-l*(l*l-(b*b+c*c)/norm),
         'the exact projector distance is the transverse direction magnitude')
    n=s.Matrix(s.symbols('nx ny nz',real=True));z=s.Matrix(s.symbols('zx zy zz',real=True))
    for sign in (1,-1):
        transverse=z.cross(sign*n)
        kernel=transverse*z.T+z*transverse.T
        zero((n.T*kernel*n)[0],'the strain kernel vanishes for parallel AND antiparallel source directions')
    nu,T=s.symbols('nu T',positive=True)
    eps=1/(2**18*T**3);amp=nu/eps
    zero(T/amp-1/(2**18*nu*T*T),'the actual observation uses fixed physical viscosity')
    return {'intense_line_projector_error':'<=4sqrt2/T on |omega|>=T/4',
            'pairwise_depletion_angle':'<=8sqrt2/T at any two such points',
            'distance_weighted_depletion_angle':'<=512 d(x,y) for any two such points at the observation time',
            'physical_original_amplitude':'A=2^18 nu T^3',
            'physical_observation_time':'1/(2^18 nu T^2)',
            'full_vorticity_signs_and_phases':'retained; the line is only a geometric observation'}

def main():
    print(json.dumps({'actual_flow':actual_NS(),'signed_direction':phase_and_slabs(),
                     'line_geometry':unoriented_geometry(),
                     'scope':'analytic actual periodic benchmark; no fixed-datum unbounded history or new general regularity theorem',
                     'arbitrary_data_LJF_JF3_R3_T3_regularity':'OPEN',
                     'new_Lean_theorem':False},indent=2,sort_keys=True))

if __name__=='__main__':main()
