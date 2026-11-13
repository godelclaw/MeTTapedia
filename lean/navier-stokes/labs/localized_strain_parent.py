"""Whole-core pressure and uniform-time localization of a strain parent.

The initial pressure matrix and strain law reuse transverse_strain_history.
This checker adds the axial core's quartic harmonic and checks the initial
repair supplied by the existing exterior-parent construction. The uniform
short-time PDE argument remains analytic; no global payment is asserted.
"""
import json

import sympy as s

from transverse_strain_history import (
    check_compact_pressure, matrix_zero, reference_pressure,
    reference_strain_rate, zero,
)


def main():
    inherited = check_compact_pressure()
    l1,l2 = s.symbols('l1 l2', real=True)
    S = s.diag(l1,l2,-l1-l2)
    pressure = reference_pressure(S,s.zeros(3,1))
    acceleration = reference_strain_rate(S,s.zeros(3,1))
    matrix_zero(acceleration+S*S+pressure, 'inherited full NS strain tangent')
    # LG2 realizes every trace-free symmetric exterior Hessian initially.
    c = s.symbols('c', positive=True)
    repair = acceleration
    matrix_zero(-S*S-pressure-repair, 'exterior parent cancels initial rate')
    matrix_zero(-S*S-pressure-(repair-c*S)-c*S,
                'exterior parent initially strengthens strain')

    A,B,C,m = s.symbols('A B C m', real=True)
    j11=-(A+B+(C-B)*m*m*(1-m*m))/2
    j22=-(A+B*m*m)/2
    j33=A+B*(1+m*m)/2+(C-B)*m*m*(1-m*m)/2
    j13j31=-(1-m*m)*m*m*(3*B+(C-B)*m*m)*(2*B+(C-B)*(1-m*m)/2)/2
    source=s.expand(j11*j11+j22*j22+j33*j33+2*j13j31)
    if s.degree(source,m)!=4:raise ArithmeticError('whole source angular degree')
    q2=s.Rational(5,2)*s.integrate(s.expand(source*s.legendre(2,m)),(m,-1,1))
    K=18*A*B+3*A*C+2*B*B-B*C
    zero(q2-K/21,'second harmonic agrees with inherited pressure')
    q4=s.Rational(9,2)*s.integrate(s.expand(source*s.legendre(4,m)),(m,-1,1))
    zero(q4-s.Rational(4,35)*(3*A*B-3*A*C+12*B*B+B*C),
         'fourth harmonic of complete source')
    r=s.symbols('r',positive=True);f=s.Function('f')(r)
    radial={A:f,B:r*s.diff(f,r),C:r*r*s.diff(f,r,2)}
    q4integrand=q4.subs(radial)/(9*r**3)
    q4primitive=s.Rational(4,315)*(-3*f*s.diff(f,r)/r+s.diff(f,r)**2/2)
    zero(q4integrand-s.Rational(4,21)*s.diff(f,r)**2/r
         -s.diff(q4primitive,r),'quartic harmonic radial identity')

    x,y,z=s.symbols('x y z',real=True)
    rho2=x*x+y*y
    H4=z**4-3*z*z*rho2+s.Rational(3,8)*rho2*rho2
    zero(sum(s.diff(H4,q,2) for q in (x,y,z)),'harmonic quartic')
    core_pressure=-s.Rational(3,14)*rho2-s.Rational(9,28)*z*z
    axis={l1:-s.Rational(1,2),l2:-s.Rational(1,2)}
    matrix_zero(s.hessian(core_pressure,(x,y,z))-pressure.subs(axis),
                'whole core quadratic pressure matches inherited matrix')
    if acceleration.subs(axis)[2,2]!=-s.Rational(5,14):
        raise ArithmeticError('inherited axial coefficient')
    print(json.dumps({
        'inherited_compact_pressure':inherited,
        'inherited_initial_strain_law':'-(5/7)(S^2-tr(S^2)I/3)',
        'whole_core_quartic_coefficient':'(4/21) integral chi_prime^2/r',
        'initial_exterior_repair':'H=initial_rate-cS gives strain_rate=cS',
        'scope':'exact algebra; uniform-time PDE bridge analytic; no arbitrary-data payment',
    },sort_keys=True))


if __name__=='__main__':main()
