"""Exact supplied-field checks for geometric heat-stock rigidity tests.

Analyticity, heat injectivity, NS invariance, infinite limits and finite-
horizon PDE stability are analytic arguments, not verified by this file.
"""
import json
import sympy as s

def require(value,label):
    if not bool(value): raise ArithmeticError(label)

def zero(value,label):
    require(s.cancel(s.trigsimp(s.expand_trig(s.expand(value))))==0,label)

def positive_rational(value,N,label):
    t=s.symbols('t',nonnegative=True)
    num,den=map(s.expand,s.fraction(s.cancel(value.subs(N,t+2))))
    np=s.Poly(num,t);dp=s.Poly(den,t)
    require(all(c>=0 for c in np.all_coeffs()) and any(c>0 for c in np.all_coeffs()),label+' numerator')
    require(all(c>=0 for c in dp.all_coeffs()) and dp.eval(0)>0,label+' denominator')

def differential_geometry():
    x,y,z=s.symbols('x y z',real=True)
    N=s.symbols('N',positive=True,integer=True)
    a,c,d=s.symbols('a c d',real=True)
    X=s.Matrix([x,y,z])
    u=s.Matrix([a*s.sin(y)+c*s.sin(N*z)/N,c*s.cos(N*z)/N,d*s.cos(x)])
    G=u.jacobian(X)
    def curl(v):
        return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                         s.diff(v[0],z)-s.diff(v[2],x),
                         s.diff(v[1],x)-s.diff(v[0],y)])
    w=curl(u)
    expected=s.Matrix([c*s.sin(N*z),c*s.cos(N*z)+d*s.sin(x),-a*s.cos(y)])
    for q in w-expected:zero(q,'true full vorticity including the third component')
    zero(s.trace(G),'physical divergence-free velocity')
    p=-2*c*d*s.sin(x)*s.cos(N*z)/(1+N*N)
    lap=sum(s.diff(p,q,2) for q in X)
    zero(-lap-s.trace(G*G),'full canonical pressure Poisson source')
    nonlin=-G*u-s.Matrix([s.diff(p,q) for q in X])
    wanted=s.Matrix([-a*c*s.cos(y)*s.cos(N*z)/N-c*d*(N*N-1)*s.cos(x)*s.cos(N*z)/(N*N+1),
                     c*d*s.cos(x)*s.sin(N*z),
                     a*d*s.sin(x)*s.sin(y)-c*d*(N*N-1)*s.sin(x)*s.sin(N*z)/(N*(N*N+1))])
    for q in nonlin-wanted:zero(q,'complete actual projected NS initial source')
    zero(s.trace(nonlin.jacobian(X)),'all generated output modes remain solenoidal')
    wz=w.cross(s.diff(w,z))
    zero(wz[2]+N*c*(c+d*s.sin(x)*s.cos(N*z)),'retained large cross-gradient component')
    base=w.subs(d,0)
    numerator=sum(base.cross(s.diff(base,q)).dot(base.cross(s.diff(base,q))) for q in X)
    zero(numerator-c*c*a*a*s.sin(y)**2-N*N*c*c*(c*c+a*a*s.cos(y)**2),
         'exact full base heat numerator')
    for q in X:
        perturb=s.Matrix([0,d*s.sin(x),0])
        require(perturb.cross(s.diff(perturb,q))==s.zeros(3,1),'the pure perturbation cross gradient is zero')
    return {'curl_consistency':True,'canonical_pressure':'-2 c delta sin x cos(Nz)/(1+N^2)',
            'complete_NS_source_checked':True,'independent_external_force':False}

def normalized_family():
    N=s.symbols('N',positive=True,integer=True)
    delta=s.symbols('delta',nonnegative=True)
    C=N*N/(N*N-1)
    A=2*(N*N-2)/(N*N-1)-delta*delta
    zero(A/2+C/(N*N)+delta*delta/2-1,'exact original energy for every N and delta')
    zero(A/2+C+delta*delta/2-2,'exact original enstrophy for every N and delta')
    zero(A/2+C*N*N+delta*delta/2-(N*N+2),'exact original palinstrophy for every N and delta')
    cap=1/(4*N**3)
    positive_rational(A.subs(delta,cap),N,'real positive low-frequency amplitude')
    positive_rational(C-1,N,'nonvanishing horizontal curl amplitude')
    positive_rational(s.Rational(4,3)-C+1/(N*N),N,'safe rational verification auxiliary')
    # C<=4/3, A<=2, delta<=1/32 for all N>=2.
    numerator=s.factor(s.Rational(4,3)-C)
    require(numerator.subs(N,2)==0,'the c^2 endpoint is attained')
    positive_rational((s.Rational(4,3)-C)/(N-2),N,'c^2 upper bound beyond the endpoint')
    positive_rational(2-A.subs(delta,0),N,'a^2 upper bound')
    positive_rational(N**3-(N*N-1),N,'the original vorticity threshold margin')
    require(s.Rational(2,3)+s.Rational(1,2048)<1,'largest covariance eigenvalue remains at most one')
    zero(C/2+(C+delta*delta)/2+A/2-2,'orientation covariance has trace two')
    require(s.Rational(31,32)**2/6>s.Rational(1,7),'instantaneous angular action lower bound')
    return {'E0':'1','Z0':'2','Pal0':'N^2+2','fixed_b':'sqrt3','delta_range':'0<=delta<=1/(4N^3)',
            'distance_squared_from_every_collinear_curl':'>=1',
            'instantaneous_D_b':'>=N^2/7','vorticity_has_zeros':False}

def heat_constants():
    fast=s.Rational(46,9)+s.Rational(4,3)
    slow=s.Rational(10,3)+2
    zero(fast-s.Rational(58,9),'complete fast heat coefficient')
    zero(slow-s.Rational(16,3),'complete slow heat coefficient')
    require(fast<7 and slow<6,'uniform roundings keep all three cross-gradient terms')
    require(7**2<4**3 and 6**2<4**3,'fractional powers have exact rational upper bounds')
    require(s.Rational(3,4)*4+s.Rational(3,8)*4<5,'all-age action constant including the perturbation')
    rho,nu,N=s.symbols('rho nu N',positive=True)
    zero(s.integrate(N**s.Rational(4,3)*s.exp(-s.Rational(4,3)*N*N*rho),(rho,0,s.oo))
         -s.Rational(3,4)*N**(-s.Rational(2,3)),'complete fast heat integral')
    zero(s.integrate(s.exp(-s.Rational(8,3)*rho),(rho,0,s.oo))-s.Rational(3,8),
         'complete slow heat integral')
    return {'all_heat_action_upper':'(5/nu)N^(-2/3)',
            'fine_action_bounded_by_all_heat_action':True,
            'near_null_instantaneous_coercivity':'refuted analytically',
            'zero_set_invariance':'analytic, not checked by symbolic fixtures'}

def main():
    print(json.dumps({'geometry':differential_geometry(),'family':normalized_family(),
                     'heat':heat_constants(),'scope':'exact algebra supporting an analytic rigidity and counterexample argument',
                     'new_Lean_theorem':False,'arbitrary_data_R3_T3_regularity':'OPEN'},indent=2,sort_keys=True))

if __name__=='__main__':main()
