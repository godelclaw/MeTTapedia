"""Exact checks for a paid internal force in a weak critical-work variation.

The all-prefix norm bounds and integrations by parts are analytic.
These finite fixtures are not reached NS histories or Lean certificates.
No arbitrary-data renewal price or critical power gain is proved.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import datum,inner


def gaussian_constants():
    ell,r=s.symbols('ell r',positive=True)
    moment=4*s.pi*s.integrate(r**4*s.exp(-2*ell**2*r*r),(r,0,s.oo))
    expected=3*s.pi**s.Rational(3,2)/(2**s.Rational(7,2)*ell**5)
    f.zero(moment-expected,'whole-space Gaussian Fourier gradient moment')
    M=s.sqrt(3)/(2**s.Rational(9,4)*s.pi**s.Rational(3,4)*ell**s.Rational(5,2))
    f.zero(M*M-4*moment/(2*s.pi)**3,'original low-gradient bound coefficient')
    k2=1/(2*s.E*ell**2)
    q=s.symbols('q',positive=True)
    profile=q*s.exp(-2*ell**2*q)
    f.zero(s.diff(profile,q).subs(q,1/(2*ell**2)),'unique positive derivative maximum')
    f.zero(profile.subs(q,1/(2*ell**2))-k2,'Gaussian low derivative coefficient')
    f.zero(2*s.Rational(1,2)+2-3,'Gaussian internal-force original energy fee')
    f.zero(s.Rational(1,2)+2-s.Rational(5,2),'full generated internal-force energy fee')
    return {'whole_space_M_over_sqrt_E0':str(M),
            'effective_derivative_k_squared':str(k2),
            'full_force_fee':'(5/2) C_Pi C_S E0/nu',
            'Gaussian_remainder_force_fee':'3 C_Pi C_S E0/nu',
            'filter':'fixed original ell; I-exp(ell^2 Delta), not strict spectral support'}


def third_entropy_derivative():
    q=s.Matrix(s.symbols('q:3',real=True))
    phi=(7+q.dot(q))**s.Rational(3,4)
    at=s.Matrix([1,2,2])
    w=s.Matrix([2,-1,3])
    sub=dict(zip(q,at))
    sigma=s.Integer(16)
    a=s.Rational(3,4)
    exact=s.Matrix([sum(s.diff(phi,q[i],q[j],q[k]).subs(sub)*w[j]*w[k]
                        for j in range(3) for k in range(3)) for i in range(3)])
    expected=-a*(at*w.dot(w)+2*w*at.dot(w))/(2*sigma)
    expected+=5*a*at*at.dot(w)**2/(4*sigma**2)
    f.need(exact==expected,'full third critical derivative including radial weight')
    return [str(q) for q in exact]


def gaussian(v):
    # ell^2=log(2) makes every multiplier on this integer lattice rational.
    return [{k:a*(1-s.Rational(1,2)**sum(q*q for q in k)) for k,a in row.items()}
            for row in v]


def weak_force_fixture():
    u=datum(s.Rational(1,4))
    h=datum(0)
    B=gaussian(f.vadd(u,f.vscale(-1,h)))
    Nu,pu=f.source(u)
    NB,pB=f.source(B)
    F=f.vadd(gaussian(Nu),f.vscale(-1,NB))
    f.physical(B)
    f.need(not f.div(F),'complete internal force is solenoidal')
    v,G=f.curl(B),fc.grad(B)
    R=f.curl(F)
    z=fc.mv(G,v)
    GTv=fc.mv([[G[j][i] for j in range(3)] for i in range(3)],v)
    TR=f.vadd(f.curl(f.vadd(z,GTv)),f.vscale(-1,f.adv(v,v)))
    direct=inner(R,z)+inner(v,f.vadd(fc.mv(fc.grad(F),v),fc.mv(G,R)))
    weak=inner(F,TR)
    f.zero(direct-weak,'all three work-force contributions have one weak force test')
    MD=f.vscale(-2,fc.lap(v))
    directD=2*sum(inner([f.dx(a,j) for a in v],[f.dx(a,j) for a in R]) for j in range(3))
    weakD=inner(F,f.curl(MD))
    f.zero(directD-weakD,'two diffusion-force derivatives transfer without being dropped')
    theta,nu=s.Rational(50,121),s.Rational(2,7)
    TQ=f.vadd(TR,f.vscale(-theta*nu,f.curl(MD)))
    f.zero(direct-theta*nu*directD-inner(F,TQ),'full natural-fraction force variation')
    f.need(inner(F,TQ)!=0,'nontrivial exact weak-force fixture')
    return {'scope':'quadratic specialization; spatial identity calibration, not a reached generated prefix',
            'ell_squared':'log(2)',
            'full_pressure_modes':len(pu),'observer_pressure_modes':len(pB),
            'force_modes':len(set().union(*(a.keys() for a in F))),
            'work_variation':str(direct),'diffusion_variation':str(directD),
            'natural_fraction_variation':str(inner(F,TQ)),
            'derivative_trade':'force paired with curl(H z+G^T gradPhi)-H(v.grad)v; radial third derivatives retained for diffusion',
            'still_unpaid':'L3 norm of the complete current test field, not a derivative norm of F'}


if __name__=='__main__':
    print(json.dumps({'Gaussian':gaussian_constants(),
                      'critical_third_derivative':third_entropy_derivative(),
                      'weak_force':weak_force_fixture(),
                      'arbitrary_data_history_price':'OPEN; no critical gain or new Lean certificate'},
                     indent=2,sort_keys=True))
