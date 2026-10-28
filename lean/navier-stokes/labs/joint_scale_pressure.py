"""Exact scale dependence of the cyclic pressure first-return coefficient.

Phase differentiation retains the unequal wave numbers. Exact circle
moments and coefficientwise positivity prove a family identity, not a
sampled frequency test or a complete-history payment.
"""
import json,math
import sympy as s
sx,cx,sy,cy,sz,cz=s.symbols('sx cx sy cy sz cz',real=True);phase=(sx,cx,sy,cy,sz,cz)
k,a,b,c,nu=s.symbols('k a b c nu',positive=True)
weights=(s.Integer(1),s.Integer(1),k)
def dx(v,j):return s.expand(weights[j]*(phase[2*j+1]*s.diff(v,phase[2*j])-phase[2*j]*s.diff(v,phase[2*j+1])))
def grad(v):return s.Matrix([dx(v,j) for j in range(3)])
def jac(v):return s.Matrix(3,3,lambda i,j:dx(v[i],j))
def lap(v):return sum(dx(dx(v,j),j) for j in range(3))
def adv(u,v):return sum(u[j]*dx(v,j) for j in range(3))
def hess(v):return jac(grad(v))
def circle(v):
    v=s.together(v);num,den=s.fraction(v)
    for x,y in [(cx,sx),(cy,sy),(cz,sz)]:num=s.rem(num,x*x+y*y-1,x)
    return s.cancel(num/den)
def zero(v,label):
    for z in list(v) if isinstance(v,s.MatrixBase) else [v]:
        if s.cancel(s.expand(z))!=0:raise ArithmeticError(label,s.factor(z))
def moment(i,j):
    if i%2 or j%2:return 0
    p,q=i//2,j//2
    return s.Rational(math.factorial(2*p)*math.factorial(2*q),4**(p+q)*math.factorial(p)*math.factorial(q)*math.factorial(p+q))
def mean(v):
    poly=s.Poly(s.expand(v),*phase)
    return s.cancel(sum(coef*moment(e[0],e[1])*moment(e[2],e[3])*moment(e[4],e[5]) for e,coef in poly.terms()))
U=s.Matrix([a*sy,b*sz,c*sx]);B=jac(U);N=-B*U;D=jac(N)
p1=-6*a*b*c*k/(k*k+2)*cx*cy*cz
U2E=-D*U-B*N-grad(p1)
source2E=circle(2*s.trace(D*D)+2*s.trace(B*jac(U2E)))
bases=[sx*cx*cy*sz,sx*sy*cy*cz,cx*sy*sz*cz]
poly=s.Poly(source2E,*phase);coefs=[s.cancel(poly.coeff_monomial(v)) for v in bases]
zero(source2E-sum(v*z for v,z in zip(bases,coefs)),'complete second source uses exactly its actual output modes')
p2E=sum(v*z/d for v,z,d in zip(bases,coefs,[k*k+5,k*k+5,4*k*k+2]))
U1=nu*U.applyfunc(lap)+N
U2=nu*U1.applyfunc(lap)-jac(U1)*U-B*U1-grad(p1)
p2=p2E-2*nu*(k*k+2)*p1
zero(circle(lap(p1)+2*s.trace(B*jac(U1))),'complete pressure first jet')
zero(circle(lap(p2)+2*s.trace(jac(U1)**2)+2*s.trace(B*jac(U2))),'complete pressure second jet including viscosity')
Q1=hess(p1);M1=hess(p2E)+Q1.applyfunc(lambda z:adv(U,z))
w=s.Matrix([-b*k*cz,-c*cx,-a*cy]);pp=D*w;qq=Q1*w;zz=B*w;g=w.dot(w);bb=w.dot(zz);j=M1*w+Q1*zz
PA=2*bb*pp.dot(qq)+g*pp.dot(j);PB=bb*qq.dot(qq)+g*qq.dot(j);G=qq.dot(qq)*g/2
fix={a:1,b:1/k,c:s.Rational(127,16)}
C=s.factor(mean(PA.subs(fix)));GG=s.factor(mean(G.subs(fix)));ratio=s.factor(C/GG)
zero(mean(PB.subs(fix)),'full joint T squared cancellation survives unequal frequencies')
num,den=s.fraction(s.cancel(ratio-1));x=s.symbols('x',nonnegative=True)
poly=s.Poly(num,k)
if any(e[0]%2 for e,_ in poly.terms()):raise ArithmeticError('expected even wave dependence')
y=s.symbols('y');num_y=sum(coef*y**(e[0]//2) for e,coef in poly.terms())
coeffs=s.Poly(s.expand(num_y.subs(y,x+16)),x).all_coeffs()
if not all(z>0 for z in coeffs):raise ArithmeticError('no strictly positive coefficientwise frequency margin')
den_poly=s.Poly(den,k)
if any(e[0]%2 for e,_ in den_poly.terms()):raise ArithmeticError('expected even denominator')
den_y=sum(coef*y**(e[0]//2) for e,coef in den_poly.terms())
den_coeffs=s.Poly(s.expand(den_y.subs(y,x+16)),x).all_coeffs()
if not all(z>0 for z in den_coeffs):
    raise ArithmeticError('denominator positivity is not certified')
print(json.dumps({'pressure_first':str(s.factor(p1)),
 'second_pressure_coefficients':[str(s.factor(z/d)) for z,d in zip(coefs,[k*k+5,k*k+5,4*k*k+2])],
 'second_pressure_source_coefficients':[str(s.factor(z)) for z in coefs],
 'second_pressure_heat_coefficient':'-2nu(k^2+2)p1','fixed_gradient_family':'(sin y,k^-1 sin(kz),(127/16)sin x)',
 'M0':'129/16','leading_PA':str(C),'leading_G':str(GG),'pressure_ratio':str(ratio),
 'ratio_at_k4':str(ratio.subs(k,4)),'limit_k_infinity':str(s.limit(ratio,k,s.oo)),
 'ratio_minus_one_denominator':str(s.factor(den)),'positive_shift_coefficients':[str(z) for z in coeffs],
 'positive_denominator_shift_coefficients':[str(z) for z in den_coeffs],
 'domain':'positive integer k; exact leading coefficient, not complete finite-normalization history',
 'all_k_ge4_exceed_one':True},indent=2,sort_keys=True))
