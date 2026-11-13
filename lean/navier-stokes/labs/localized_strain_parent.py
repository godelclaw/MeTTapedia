"""Exact pressure response of a solenoidal radial cutoff of pure strain.

Checks Cartesian and cylindrical pressure sources, the radial identities,
and the full initial NS strain tangent. The continuum pressure kernel and
uniform short-time PDE argument are given in labs/README.md; these finite
checks do not constitute a Lean proof or a global regularity result.
"""
import json
import math

import sympy as s


def require_zero(expr, label):
    if s.expand(expr) != 0:
        raise ArithmeticError(label)


def spherical_mean(expr, xyz):
    result = 0
    for powers, coefficient in s.Poly(s.expand(expr), *xyz).terms():
        if any(k % 2 for k in powers):
            continue
        numerator = math.prod(int(s.factorial2(k-1)) for k in powers)
        denominator = int(s.factorial2(sum(powers)+1))
        result += coefficient*s.Rational(numerator, denominator)
    return s.factor(result)


def main():
    x,y,z = xyz = s.symbols('x y z', real=True)
    A,B,C,l1,l2 = s.symbols('A B C l1 l2', real=True)
    n = s.Matrix(xyz)
    S = s.diag(l1,l2,-l1-l2)
    potential = -n.cross(S*n)/3
    curl = s.Matrix([s.diff(potential[2],y)-s.diff(potential[1],z),
                     s.diff(potential[0],z)-s.diff(potential[2],x),
                     s.diff(potential[1],x)-s.diff(potential[0],y)])
    for e in curl-S*n:require_zero(e,'affine potential')
    # On the unit sphere: grad chi=B*n; Hess chi=B*I+(C-B)n*n^T.
    grad = B*n
    hess = B*s.eye(3)+(C-B)*n*n.T
    cols = [B*n[j]*(S*n)+A*S[:,j]+hess[:,j].cross(potential)
            +grad.cross(potential.diff(xyz[j])) for j in range(3)]
    J = s.Matrix.hstack(*cols)
    require_zero(s.trace(J),'solenoidal cutoff')
    Q = s.expand(s.trace(J*J))
    trS2 = s.trace(S*S)
    K = 18*A*B+3*A*C+2*B*B-B*C
    I = []
    for j in range(3):
        value = spherical_mean((3*n[j]*n[j]-1)*Q,xyz)
        expected = s.Rational(4,105)*K*(S[j,j]**2-trS2/3)
        require_zero(value-expected,'full quadrupole')
        I.append(value)
    for j in range(3):
        for k in range(j):
            require_zero(spherical_mean(3*n[j]*n[k]*Q,xyz),'off diagonal')
    qmean = spherical_mean(Q,xyz)
    require_zero(qmean-trS2*(45*A*A+54*A*B+6*A*C+B*B-2*B*C)/45,
                 'monopole')

    m = s.symbols('m',real=True)
    # Independent cylindrical Jacobian for S=diag(-1/2,-1/2,1).
    j11=-(A+B+(C-B)*m*m*(1-m*m))/2
    j22=-(A+B*m*m)/2
    j33=A+B*(1+m*m)/2+(C-B)*m*m*(1-m*m)/2
    j13j31=-(1-m*m)*m*m*(3*B+(C-B)*m*m)*(2*B+(C-B)*(1-m*m)/2)/2
    qcyl=s.expand(j11*j11+j22*j22+j33*j33+2*j13j31)
    qaxis=Q.subs({l1:-s.Rational(1,2),l2:-s.Rational(1,2),y:0,z:m})
    qcircle=0
    for (power,),coeff in s.Poly(qaxis,x).terms():
        if power%2:raise ArithmeticError('axis reflection')
        qcircle += coeff*(1-m*m)**(power//2)
    require_zero(qcircle-qcyl,'Cartesian versus cylindrical source')

    r=s.symbols('r',positive=True);f=s.Function('f')(r)
    radial={A:f,B:r*s.diff(f,r),C:r*r*s.diff(f,r,2)}
    primitive=s.Rational(15,2)*f*f+3*r*f*s.diff(f,r)-r*r*s.diff(f,r)**2/2
    require_zero(K.subs(radial)/r-s.diff(primitive,r),'radial primitive')
    # chi=1 near0 and compactly supported: [primitive]_0^infinity=-15/2.
    integrated=s.Rational(4,105)*(-s.Rational(15,2))
    pressure=-trS2*s.eye(3)/3+integrated*(S*S-trS2*s.eye(3)/3)
    expected=-s.Rational(2,7)*S*S-s.Rational(5,21)*trS2*s.eye(3)
    for e in pressure-expected:require_zero(e,'pressure Hessian')
    acceleration=-S*S-pressure
    for e in acceleration+s.Rational(5,7)*(S*S-trS2*s.eye(3)/3):
        require_zero(e,'actual strain tangent')

    q4=s.Rational(9,2)*s.integrate(s.expand(qcyl*s.legendre(4,m)),(m,-1,1))
    require_zero(q4-s.Rational(4,35)*(3*A*B-3*A*C+12*B*B+B*C),'fourth harmonic')
    q4integrand=q4.subs(radial)/(9*r**3)
    q4primitive=s.Rational(4,315)*(-3*f*s.diff(f,r)/r+s.diff(f,r)**2/2)
    require_zero(q4integrand-s.Rational(4,21)*s.diff(f,r)**2/r
                 -s.diff(q4primitive,r),'quartic harmonic price')
    q2=s.Rational(5,2)*s.integrate(s.expand(qcyl*s.legendre(2,m)),(m,-1,1))
    require_zero(q2-K/21,'second harmonic')
    if s.Rational(1,105)*(-s.Rational(15,2))!=-s.Rational(1,14):
        raise ArithmeticError('second harmonic pressure coefficient')
    rho2=x*x+y*y
    H4=z**4-3*z*z*rho2+s.Rational(3,8)*rho2*rho2
    require_zero(sum(s.diff(H4,c,2) for c in xyz),'harmonic quartic')
    core_pressure=-s.Rational(3,14)*rho2-s.Rational(9,28)*z*z
    core_hessian=s.hessian(core_pressure,xyz)
    for e in core_hessian-pressure.subs({l1:-s.Rational(1,2),l2:-s.Rational(1,2)}):
        require_zero(e,'whole core quadratic pressure')

    fixtures=[]
    for order in (2,4):
        t=s.symbols('t');c=s.factorial(2*order+1)/s.factorial(order)**2
        cutoff=1-c*s.integrate(t**order*(1-t)**order,(t,0,r-1))
        substitutions={A:cutoff,B:r*s.diff(cutoff,r),C:r*r*s.diff(cutoff,r,2)}
        weighted=s.Rational(2,105)*K.subs(substitutions)/r
        value=s.integrate(s.expand(weighted),(r,1,2))
        if value!=-s.Rational(1,7):raise ArithmeticError('exact radial fixture')
        fixtures.append({'cutoff_order':order,'quadrupole_integral':str(value)})
    axis=acceleration.subs({l1:-s.Rational(1,2),l2:-s.Rational(1,2)})
    if axis[2,2]!=-s.Rational(5,14):raise ArithmeticError('axial coefficient')
    print(json.dumps({'general_pressure_hessian':'-(2/7)S^2-(5/21)tr(S^2)I',
                      'actual_core_strain_tangent':'-(5/7)(S^2-tr(S^2)I/3)',
                      'axisymmetric_axial_coefficient':str(axis[2,2]),
                      'pressure_core_quartic_coefficient':'(4/21) integral chi_prime^2/r',
                      'radial_fixtures':fixtures,
                      'checks':'Cartesian/cylindrical source, all quadrupoles, radial IBP, pressure, complete NS tangent'},
                     sort_keys=True))


if __name__=='__main__':main()
