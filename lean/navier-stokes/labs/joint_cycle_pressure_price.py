"""Symbolic complete cyclic pressure jets and spatial leading means."""
import json
import math
import sympy as s

sx,cx,sy,cy,sz,cz=s.symbols('sx cx sy cy sz cz',real=True)
phase=(sx,cx,sy,cy,sz,cz)
a,b,c,nu,T=s.symbols('a b c nu T',positive=True)

def dx(f,j):
    return s.expand(phase[2*j+1]*s.diff(f,phase[2*j])-phase[2*j]*s.diff(f,phase[2*j+1]))
def grad(f):return s.Matrix([dx(f,j) for j in range(3)])
def jac(v):return s.Matrix(3,3,lambda i,j:dx(v[i],j))
def lap(f):return sum(dx(dx(f,j),j) for j in range(3))
def adv(v,f):return sum(v[j]*dx(f,j) for j in range(3))
def vadv(v,w):return s.Matrix([adv(v,z) for z in w])
def hess(f):return jac(grad(f))
def trpair(A,B):return s.trace(A*B)
def zero(f,label):
    fs=list(f) if isinstance(f,s.MatrixBase) else [f]
    for z in fs:
        if s.expand(z)!=0:raise ArithmeticError(label,s.factor(z))
def reduce_circle(f):
    return s.rem(s.rem(s.rem(s.Poly(s.expand(f),cx,cy,cz).as_expr(),cx**2+sx**2-1,cx),cy**2+sy**2-1,cy),cz**2+sz**2-1,cz)
def moment(i,j):
    if i%2 or j%2:return s.Integer(0)
    p,q=i//2,j//2
    return s.Rational(math.factorial(2*p)*math.factorial(2*q),4**(p+q)*math.factorial(p)*math.factorial(q)*math.factorial(p+q))
def mean(f):
    poly=s.Poly(s.expand(f),*phase)
    return s.expand(sum(coeff*moment(exps[0],exps[1])*moment(exps[2],exps[3])*moment(exps[4],exps[5]) for exps,coeff in poly.terms()))

u0=s.Matrix([a*sy,b*sz,c*sx]);B=jac(u0)
w=s.Matrix([-b*cz,-c*cx,-a*cy])
N=-B*u0;D1=jac(N)
p1=-2*a*b*c*cx*cy*cz;Q1=hess(p1)
p2E=-s.Rational(4,3)*a*b*c*(c*sx*cx*cy*sz+a*sx*sy*cy*cz+b*cx*sy*sz*cz)
u1=nu*u0.applyfunc(lap)+N
u2=nu*u1.applyfunc(lap)-jac(u1)*u0-B*u1-grad(p1)
p2=p2E-6*nu*p1
zero(lap(p1)+2*trpair(B,jac(u1)),'first full canonical pressure time jet')
zero(reduce_circle(lap(p2)+2*trpair(jac(u1),jac(u1))+2*trpair(B,jac(u2))),
     'second full canonical pressure time jet, every viscosity')
M1=hess(p2)+Q1.applyfunc(lambda z:adv(u0,z)-nu*lap(z)+3*nu*z)
zero(M1-hess(p2E)-Q1.applyfunc(lambda z:adv(u0,z)),
     'all viscosity coefficients cancel in the first active pressure source')
p,q,bw=D1*w,Q1*w,B*w
mg=M1*w+Q1*bw;bb=w.dot(bw);g=w.dot(w)
PA=2*bb*p.dot(q)+g*p.dot(mg)
PB=bb*q.dot(q)+g*q.dot(mg)
G=q.dot(q)*g/2
s4=a**4+b**4+c**4;s22=a*a*b*b+b*b*c*c+c*c*a*a;v=(a*b*c)**2
A_expected=s.Rational(5,24)*v*(s4-3*s22)
G_expected=v*(11*s4+14*s22)/32
zero(mean(PA)-A_expected,'exact complete spatial pressure-return coefficient for all parent ratios')
zero(mean(PB),'the full T squared coefficient cancels only after spatial averaging')
flip={v:-v for v in phase}
zero(g.xreplace(flip)-g,'the normalization weight retains joint translation parity')
zero(PB.xreplace(flip)+PB,'the T squared term cancels against every weight depending on g')
P6=-2*bb*g*(p+T*q).dot(p+T*q)
zero((P6+P6.xreplace(flip))/2+4*T*bb*g*p.dot(q),
     'the finite-normalization pressure return retains the exact joint correlation')
zero(mean(G)-G_expected,'exact observed pressure square for all parent ratios')
visc=-2*sum(p.dot(jac(N).applyfunc(lambda z:dx(z,j))*s.Matrix([dx(z,j) for z in w])) for j in range(3))
gradp=sum(sum(dx(z,j)**2 for z in p) for j in range(3))
oriented=a**4*b*b+b**4*c*c+c**4*a*a
zero(mean(visc)+oriented/8,'complete leading mixed-viscosity coefficient')
zero(mean(gradp)-s.Rational(7,16)*oriented-s.Rational(9,8)*v,
     'complete leading observed gradient square')
zero(s.Rational(20,33)*G_expected-A_expected-s.Rational(235,264)*v*s22,
     'uniform pressure price leaves a positive joint-parent remainder')
case={a:1,b:10,c:50}
rho=A_expected.subs(case)/52;pd=G_expected.subs(case)/52
if not (pd/2<rho<s.Rational(20,33)*pd):raise ArithmeticError('half-price witness lost')
print(json.dumps({'pressure_first':str(p1),'pressure_second':str(p2),
    'mean_Euler_rho_leading':str(T*A_expected),'mean_T_squared_coefficient':'0',
    'finite_regularizer_viscosity_independent_return':'T mean[P_A/(delta+g)^2-4 b0 g(p.q)/(delta+g)^3]',
    'mean_pressure_Diss_leading':str(T*G_expected),
    'mean_viscous_rho_leading':str(-nu*oriented/8),
    'mean_gradient_Diss_leading':str(nu*(s.Rational(7,16)*oriented+s.Rational(9,8)*v)),
    'uniform_fraction':'20/33','nonnegative_slack':str(T*s.Rational(235,264)*v*s22),
    'positive_viscosity_retained_in_full_jets':True,
    'half_price_witness':{'shape':[1,10,50],'T_scaled':'1/52','rho_pressure_ratio':str(rho/pd)},
    'status':'exact first-activation coefficients; finite-normalization remainder and complete history still separate'},indent=2,sort_keys=True))
