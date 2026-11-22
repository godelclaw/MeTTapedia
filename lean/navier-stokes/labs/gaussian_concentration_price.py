"""Exact finite controls for the conditional Gaussian concentration price.

These establish algebraic identities, not a profile's existence, a PDE
localization theorem, or arbitrary-data regularity. The Gaussian and
periodic fields are spatial controls, not asserted NS histories.
"""
import json
import numpy as np
import sympy as s

labels=[]


def need(ok,label):
    if not bool(ok):raise ArithmeticError(label)
    labels.append(label)


def zero(expr,label):
    need(s.simplify(s.expand(expr))==0,label)


x,y,g1,g2=s.symbols('x y g1 g2',real=True)
delta=s.symbols('delta',positive=True)
r=s.Matrix([x,y]);g=s.Matrix([g1,g2]);r2=r.dot(r);rho2=delta**2+r2
F=r/rho2**s.Rational(1,8)
DF=F.jacobian([x,y])
Phi=rho2**s.Rational(3,4)-delta**s.Rational(3,2)
a=s.Rational(3,2)/rho2**s.Rational(1,4)
for i in range(2):zero(s.diff(Phi,[x,y][i])-a*r[i],f'critical entropy gradient component {i}')
density=a*(g.dot(g)-r.dot(g)**2/(2*rho2))
zero((g.T*s.hessian(Phi,[x,y])*g)[0]-density,'the diffusion is the OWN full transverse Hessian')
positive=delta**2*(2*delta**2+3*r2)*g.dot(g)+(delta**2+2*r2)*(x*g2-y*g1)**2
zero(12*rho2**s.Rational(9,4)*(density-s.Rational(4,3)*(DF*g).dot(DF*g))-positive,
     'the vector transform comparison has an exact positive-squares certificate')
t=s.symbols('t',nonnegative=True)
radial=s.Rational(3,2)*(1-t/2)/(1-t/4)**2
zero(s.limit(radial,t,1)-s.Rational(4,3),'4/3 is sharp at large amplitude in the radial derivative direction')
zero(2*(r2/rho2)-1-(r2-delta**2)/rho2,
     'the cubed high-field comparison is nonnegative exactly when |r|>=delta')
need(s.Rational(1,1)-s.Rational(8,3)/6==s.Rational(5,9),'the local Holder volume exponent is 5/9')
need(s.Rational(5,9)*s.Rational(3,4)==s.Rational(5,12),'the final volume exponent is 5/12')
need(s.Rational(8,3)*s.Rational(3,4)==2,'the Holder power really controls the squared L6 norm')
need(s.Rational(1,3)*s.Rational(3,4)==s.Rational(1,4),'the high-field threshold contributes 2^(-1/4)')

tau,m,VR,CS,Cr=s.symbols('tau m VR CS Cr',positive=True)
highmass=m**2*tau**(-s.Rational(1,2))/2
volume=VR*tau**s.Rational(3,2)
lower=2**(-s.Rational(1,4))*highmass**s.Rational(3,4)*volume**(-s.Rational(5,12))
cF=m**s.Rational(3,2)/(2*VR**s.Rational(5,12))
zero(lower-cF/tau,'critical local curl mass forces the precise c_F/tau lower norm')
zero((delta**2*volume)/(m**2*tau**(-s.Rational(1,2)))-delta**2*VR*tau**2/m**2,
     'the discarded low-amplitude core mass is only a squared-time relative error')
zero(tau**s.Rational(3,4)/tau**(-s.Rational(1,4))-tau,
     'a bounded low background contributes only a relative tau error')
# The physical exponents are also checked directly to distinguish local
# mass from a pointwise bound.
need(s.Rational(3,4)-(-s.Rational(1,4))==1,
     'bounded-background L2 core size divided by critical curl mass is tau')
need(s.Rational(3,2)-s.Rational(5,2)==-1,'the entropy diffusion has critical time density tau^-1')
need(s.Rational(3,2)-2==-s.Rational(1,2),'the enstrophy has only time density tau^-1/2')
zero((4*cF/(3*CS)/tau-s.Rational(4,3)*delta**(-s.Rational(1,2))*Cr/tau**s.Rational(1,2))
     -(4/(3*tau))*(cF/CS-delta**(-s.Rational(1,2))*Cr*s.sqrt(tau)),
     'the retained torus L2 term is strictly lower order')

nu,J0,AS,JS,ID,IG=s.symbols('nu J0 AS JS ID IG',real=True)
lowerR=AS+JS-J0+3*nu*ID/4
zero(lowerR-nu*ID/2-(AS+JS-J0+nu*ID/4),
     'the full original source bank leaves a POSITIVE quarter-diffusion lower price')
E0=s.symbols('E0',positive=True)
zero(E0/(2*nu)+2*E0/nu-5*E0/(2*nu),'the complete original clock has coefficient 5/2')
aa,aa0=s.symbols('aa aa0',positive=True)
need(s.limit(2*(s.sqrt(aa0)-s.sqrt(aa)),aa,0)==2*s.sqrt(aa0),
     'the energy-level time density is integrable at collapse')
need(s.limit(s.log(aa0/aa),aa,0,dir='+')==s.oo,
     'the critical diffusion lower bound diverges logarithmically')

# H1 velocity error really does control L2 curl error, without any H2 claim.
G=s.Matrix(3,3,s.symbols('G0:9',real=True))
curl=s.Matrix([G[2,1]-G[1,2],G[0,2]-G[2,0],G[1,0]-G[0,1]])
squares=2*sum(G[i,i]**2 for i in range(3))+sum((G[i,j]+G[j,i])**2 for i in range(3) for j in range(i+1,3))
zero(2*sum(v*v for v in G)-curl.dot(curl)-squares,
     'sqrt(2) times the gradient norm bounds the actual curl error')

# A nonzero divergence-free L2 Gaussian with RANK-TWO covariance.
z=s.symbols('z',real=True);xyz=[x,y,z];R2=x*x+y*y+z*z;phi=s.exp(-R2)
curlop=lambda U:s.Matrix([s.diff(U[2],y)-s.diff(U[1],z),
    s.diff(U[0],z)-s.diff(U[2],x),s.diff(U[1],x)-s.diff(U[0],y)])
V=curlop(curlop(s.Matrix([0,0,phi])));Omega=curlop(V)
expected=s.Matrix([4*y*(2*R2-5)*phi,-4*x*(2*R2-5)*phi,0])
for i in range(3):zero(Omega[i]-expected[i],f'the R3 Gaussian curl control component {i}')
zero(sum(s.diff(Omega[i],xyz[i]) for i in range(3)),'the R3 covariance control is genuinely divergence free')


def moment(poly):
    total=s.Integer(0)
    for powers,c in s.Poly(s.expand(poly),x,y,z).terms():
        if any(k%2 for k in powers):continue
        v=c
        for k in powers:
            n=k//2
            v*=s.sqrt(s.pi)*s.factorial2(2*n-1)/(2**n*s.Integer(2)**(n+s.Rational(1,2)))
        total+=v
    return s.simplify(total)


polys=expected/phi
cov=s.Matrix(3,3,lambda i,j:moment(polys[i]*polys[j]))
k=cov[0,0]
need(k>0,'the rank-two Gaussian covariance has a strictly positive coefficient')
need(cov==s.diag(k,k,0),'positive definiteness is NOT required for uniform transverse mass')
n1,n2,n3=s.symbols('n1 n2 n3',real=True);axis=s.Matrix([n1,n2,n3])
mass=s.trace(cov)-(axis.T*cov*axis)[0]
zero(mass-k*(1+n3*n3)+k*(n1*n1+n2*n2+n3*n3-1),
     'every unit-axis transverse mass is at least k for this rank-two control')
reflection=s.diag(-1,1,1)
pull=lambda U:U.subs(x,-x)
actual=curlop(reflection*pull(V));right=-reflection*pull(Omega)
for i in range(3):zero(actual[i]-right[i],f'curl pseudovector reflection law component {i}')
need(any(s.simplify(a-b)!=0 for a,b in zip(actual,reflection*pull(Omega))),
     'dropping the reflection determinant sign is a detectable wrong transport')

# The axial-L2 assertion is false on a torus; this is a method control.
periodic=s.Matrix([0,s.sin(x),0]);pw=curlop(periodic)
need(pw==s.Matrix([0,0,s.cos(x)]),'a genuine periodic curl can have zero fixed transverse part')
grid=2*np.pi*np.arange(2048)/2048
raw=np.cos(grid)+.25*np.cos(2*grid)
transformed=raw/(1+raw*raw)**.125
need(abs(np.mean(raw))<1e-14 and abs(np.mean(transformed))>1e-3,
     'a mean-zero periodic curl does NOT make its nonlinear transform mean zero')

print(json.dumps(dict(checks=len(labels),labels=labels,gaussian_covariance=str(cov),
    nonlinear_periodic_mean=float(np.mean(transformed)),
    scope='finite identities and spatial controls; no NS profile, certificate or singularity is validated'),indent=2))
