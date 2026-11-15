"""Finite critical force input does not pay every generated self history.

The actual forced candidate is supplied by the imported Lean theorem.
The new entropy-transfer obstruction is analytic, not newly Lean-proved.
This checker verifies scalar prices and scaling, not a simulated flow.
"""
import json
import sympy as s


def need(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(q,label):
    need(s.simplify(q)==0,label)


def force_price():
    q,rho,delta=s.symbols('q rho delta',positive=True)
    phi=(delta*delta+q*q)**s.Rational(3,4)-delta**s.Rational(3,2)
    zero(s.diff(phi,q)-3*q/(2*(delta*delta+q*q)**s.Rational(1,4)),
         'actual critical observer gradient')
    zero(s.Rational(9,4)*q-9*q*q/(4*rho)
         -9*q*(rho-q)/(4*rho),'squared receiver bound uses rho>=q')
    g=rho**s.Rational(3,4)-delta**s.Rational(3,4)
    zero(rho**s.Rational(3,2)-delta**s.Rational(3,2)-g*g
         -2*delta**s.Rational(3,4)*g,'scalar square is below the critical observer')
    radial=s.Rational(3,2)/s.sqrt(rho)-3*q*q/(4*rho**s.Rational(5,2))
    dg=s.Rational(3,4)*q/rho**s.Rational(5,4)
    zero(radial-s.Rational(4,3)*dg*dg
         -3*(rho*rho-q*q)/(2*rho**s.Rational(5,2)),
         'radial Hessian pays scalar gradient; rho^2-q^2=delta^2')
    H,V,D0,G,nu,F2=s.symbols('H V D0 G nu F2',positive=True)
    price=s.Rational(3,2)*V**s.Rational(1,4)*G*H**s.Rational(3,4)*D0**s.Rational(1,4)
    need(s.Rational(1,4)+s.Rational(3,4)==1,'time Holder retains the supplied dissipation power')
    original=s.factor(price.subs(D0,F2*F2/(2*nu)))
    return {'critical_force_price':str(price),
            'data_only_price':str(original),
            'F2':'integral_0^H ||f(t)||2 dt',
            'G':'sup_(0<=t<=H)||curl f(t)||2',
            'D0':'one uniform integral_0^S ||grad u||2^2 bound',
            'V':'finite volume containing the same velocity support at every prefix',
            'absolute_cost':'int_0^S int |DPhi_delta(omega).curl f| <= price, uniformly in S<H and delta>0',
            'bulk_critical_vorticity':'int_0^S int|omega|^1.5 <= V^0.25 H^0.25 D0^0.75',
            'scope':'Holder and compact-support transfer analytic; no actual forcing profile is replaced'}


def critical_consumer():
    N,F,D,theta,nu=s.symbols('N F D theta nu',real=True)
    # The exact integrated entropy equation is A=N+F-nu D, since u0=0.
    zero((N+F-nu*D)+(1-theta)*nu*D-((N-theta*nu*D)+F),
         'the entire prefix retains its full nonlinear and force work')
    z,g,k,y,C=s.symbols('z g k y C',positive=True)
    zero(z+g*g-2*s.sqrt(z)*g-(s.sqrt(z)-g)**2,
         'forced enstrophy work has a finite independent quadratic price')
    vv=s.symbols('viscosity',positive=True)
    zero(vv*y+C*C*k*k*z/vv-2*C*k*s.sqrt(z*y)
         -(s.sqrt(vv*y)-C*k*s.sqrt(z/vv))**2,
         'actual stretching is absorbed using time-integrated L3 vorticity')
    zero(s.Rational(1,4)/2+s.Rational(3,4)/6-s.Rational(1,4),
         'L4 interpolation uses L2 and homogeneous L6')
    zero(s.Rational(8,3)*s.Rational(1,4)-s.Rational(2,3),
         'critical comparison retains the L2 power before integrating')
    H,G2,Q3=s.symbols('H G2 Q3',positive=True)
    return {'self_prefix_cap':'int_0^S[Rself-theta nu Deta]<=K at EVERY prefix, fixed theta<1',
            'would_imply':'Aeta+(1-theta)nu intDeta<=K+Kforce',
            'would_bound_L3_time':'8delta^(2/3)H^(1/3)D0^(2/3)+50Cphi(K+Kforce)^(4/3)*3/[4(1-theta)nu]',
            'forced_enstrophy':'Zprime <= (C^2 ||omega||3^2/nu+1) Z+||curl f||2^2',
            'would_bound_Z':str(H*G2*G2*s.exp(H+C*C*Q3/vv)),
            'contradiction_source':'Mettapedia.FluidDynamics.NavierStokes.ForcedCandidatePancake.no_uniform_gradient_energy',
            'conclusion':'actual imported forced candidates have no finite self-prefix cap for any fixed theta<1',
            'scope':'PDE entropy/Sobolev/Gronwall transfer analytic, not a new Lean theorem'}


def birth_screen():
    a,Ks,Bs,M,W,F,H,R=s.symbols('a Ks Bs M W F H R',positive=True)
    # Ks,Bs are the base Kstar and Bstar at fixed viscosity and horizon.
    kref=s.Rational(3,2)*((a*M)*a**3*Ks
        +(a*W*a*a*Bs+a*a*F)*H**s.Rational(2,3)*(a**3*Ks)**s.Rational(1,3))
    C4=s.Rational(3,2)*(M*Ks+W*Bs*H**s.Rational(2,3)*Ks**s.Rational(1,3))
    C3=s.Rational(3,2)*F*H**s.Rational(2,3)*Ks**s.Rational(1,3)
    zero(kref-C4*a**4-C3*a**3,'the full original allowance is retained under amplitude change')
    need(s.limit(R*a**s.Rational(3,2)/kref,a,s.oo)==0,
         'larger amplitude makes the already checked birth a weaker adversary to the complete candidate')
    return {'full_Kref_scaling':'C4 A^4+C3 A^3, at fixed physical viscosity and horizon',
            'controlled_birth_scaling':'A^1.5 times a bounded uniform small-viscosity prefix cost',
            'ratio_limit':'0',
            'decision':'do not call the old positive birth a counterexample to Kself=Kref',
            'unforced_Kself_le_Kref':'OPEN; the forced obstruction does not settle it'}


if __name__=='__main__':
    print(json.dumps({'force':force_price(),'consumer':critical_consumer(),
                     'birth_screen':birth_screen(),
                     'existing_actual_candidate':'NavierStokesR3.theorem_1_1_with_dissipation',
                     'retained_force_class':'globally C-infinity, compact spacetime support in positive time',
                     'certification_scope':'existing Lean source checked separately; new entropy obstruction analytic'},
                     indent=2,sort_keys=True))
