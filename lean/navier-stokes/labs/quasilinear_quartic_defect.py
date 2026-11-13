"""Exact quartic-observer defect of a conservative quasilinear reduction.

All Fourier products and the full Leray pressure are retained. The actual
local NS bridge and the uniform-cutoff argument are analytic in README.md;
this finite algebra is not a Lean or global regularity certificate.
"""
import json

import sympy as s

X, Y = s.symbols('X Y', nonzero=True)
A, eps = s.symbols('A eps', positive=True)
m = s.symbols('m', positive=True, integer=True)


def zero(expr, label):
    if s.factor(s.cancel(expr)) != 0:
        raise ArithmeticError(label)


def terms(expr):
    """Laurent coefficients, allowing rational symbolic wave numbers."""
    result = {}
    for term in s.Add.make_args(s.expand(expr)):
        numer, denom = term.as_numer_denom()
        dp = s.Poly(denom, X, Y)
        if len(dp.terms()) != 1:
            raise ArithmeticError('nonmonomial Fourier denominator')
        (powers, scale), = dp.terms()
        for powers_n, coefficient in s.Poly(numer, X, Y).terms():
            key = tuple(a-b for a,b in zip(powers_n,powers))
            result[key] = result.get(key,0)+coefficient/scale
    return {key:s.factor(value) for key,value in result.items()
            if s.factor(value) != 0}


def average(expr):
    return terms(expr).get((0,0),s.Integer(0))


def xmean(expr):
    return sum(value*Y**k[1] for k,value in terms(expr).items() if k[0]==0)


def field_zero(field, label):
    for component in field:
        if terms(component):
            raise ArithmeticError(label)


def wave(k,l):
    return (X**k*Y**l-X**(-k)*Y**(-l))/(2*s.I)


def dx(expr):
    return s.I*m*X*s.diff(expr,X)


def dy(expr):
    return s.I*Y*s.diff(expr,Y)


def source(u):
    adv = s.Matrix([u[0]*dx(c)+u[1]*dy(c) for c in u])
    q = dx(adv[0])+dy(adv[1])
    p = 0
    for k,value in terms(q).items():
        if k==(0,0):
            raise ArithmeticError('pressure source has a nonzero mean')
        p += value*X**k[0]*Y**k[1]/(m*m*k[0]**2+k[1]**2)
    return -adv-s.Matrix([dx(p),dy(p)])


def main():
    U = s.Matrix([A*wave(0,1),0])
    v = s.Matrix([-wave(1,1)/m,wave(1,0)+wave(1,1)])
    u = U+eps*v
    zero(dx(u[0])+dy(u[1]),'solenoidal initial datum')
    c=(m*m-1)/(m*m+1);d=m*m/(m*m+4);D=4*m*m+1
    linear=A*s.Matrix([
        c*(wave(1,-1)+wave(1,1))/2+d*wave(1,2),
        m*(c*(wave(1,-1)-wave(1,1))+wave(1,0)-d*wave(1,2))/2])
    nv=s.Matrix([-wave(0,1)/(2*m)+wave(2,1)/(2*m*D),-wave(2,1)/D])
    full=source(u)
    field_zero(full-eps*linear-eps**2*nv,'complete Leray source')
    parent=s.Matrix([-wave(0,1)/(2*m),0])
    residual=eps**2*(nv-parent)
    ql=eps*linear+eps**2*parent
    zero(average(u.dot(full)),'full nonlinear energy work')
    zero(average(u.dot(ql)),'QL nonlinear energy work')
    for component in residual:
        if any(abs(k[0])!=2 for k in terms(component)):
            raise ArithmeticError('omitted streamwise mode')
    for component in v:
        if any(abs(k[0])!=1 for k in terms(component)):
            raise ArithmeticError('initial fluctuation mode')
    e=u.dot(u)
    gfull=average(4*e*u.dot(full))
    gql=average(4*e*u.dot(ql))
    alpha=m/(m*m+4)
    beta=(8*m**4+m*m-12)/(4*m**3*(m*m+4))
    delta=(4*m*m+3)/(4*m**3*(4*m*m+1))
    zero(gql-A*eps**2*(-alpha*A*A+beta*eps*eps),'QL quartic source')
    zero(gfull-gql-A*eps**4*delta,'complete quartic defect')
    P=64*m**6+28*m**4-75*m*m-12
    ratio=8*m**4*(4*m*m+1)/P
    zero(ratio-2*alpha/(2*beta+delta),'uniform amplitude choice')
    gain=ratio*alpha*delta/(2*beta+delta)
    zero(ratio*(-alpha+ratio*(beta+delta))-gain,'positive full source')
    zero(ratio*(-alpha+ratio*beta)+gain,'negative QL source')
    zero(P-(64*(m*m-1)**3+220*(m*m-1)**2+173*(m*m-1)+5),
         'positive denominator for m>=1')

    # Independent polynomial extraction at m=1 checks the Laurent mean.
    raw=4*e*u.dot(full)
    poly=s.Poly(s.cancel(raw.subs(m,1)*X**8*Y**8),X,Y)
    zero(poly.coeff_monomial(X**8*Y**8)-gfull.subs(m,1),'independent constant term')
    d4=average(4*e*(dx(u).dot(dx(u))+dy(u).dot(dy(u)))
               +2*(dx(e)**2+dy(e)**2)).subs(m,1)
    zero(d4-(3*A**4+28*A*A*eps*eps+51*eps**4)/2,'full quartic diffusion')
    point={A:s.Integer(256),eps:s.Integer(512),m:s.Integer(1)}
    actual_rate=s.factor(gfull.subs(point)-d4.subs(point))
    ql_rate=s.factor(gql.subs(point)-d4.subs(point))
    if actual_rate<=0 or ql_rate>=0:
        raise ArithmeticError('positive-viscosity sign discrepancy')
    vm=v.subs(m,1);r=(nv-parent).subs(m,1)
    third=vm.dot(vm)*r+2*vm.dot(r)*vm
    field_zero(s.Matrix([xmean(c) for c in third])
               -wave(0,1)*s.Matrix([s.Rational(7,40),-s.Rational(1,10)]),
               'generated third moment')
    print(json.dumps({
        'full_quartic_m1':str(s.factor(gfull.subs(m,1))),
        'QL_quartic_m1':str(s.factor(gql.subs(m,1))),
        'omitted_quartic_coefficient':str(delta),
        'uniform_eps_squared_over_A_squared':str(ratio),
        'viscous_example':{'nu':1,'A':256,'eps':512,
                           'actual_rate':str(actual_rate),'QL_rate':str(ql_rate)},
        'energy_and_initial_mean_covariance_tangents_agree':True,
        'scope':'complete algebra; local PDE transfer analytic; no history payment',
    },sort_keys=True))


if __name__=='__main__':main()
