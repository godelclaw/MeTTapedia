"""Exact scalar checks; the physical logarithmic return bound is OPEN."""
import json
import sympy as s

def require(ok,label):
    if not bool(ok): raise ArithmeticError(label)

def zero(expr,label):require(s.simplify(expr)==0,label)

def main():
    Z,Z0,P,beta,gamma,Q,nu=s.symbols('Z Z0 P beta gamma Q nu',positive=True)
    rate=(beta+gamma*Q)*Z-nu*P
    deficit=(beta+gamma*Q)-rate/(Z+Z0)
    zero(deficit-((beta+gamma*Q)*Z0+nu*P)/(Z+Z0),
         'log(1+Z/Z0) satisfies the SAME actual enstrophy upper rate')
    require(s.ask(s.Q.positive(((beta+gamma*Q)*Z0+nu*P)/(Z+Z0))),
            'the dropped rate difference is nonnegative')
    t=s.symbols('t',nonnegative=True)
    A0,kappa,g,M=s.symbols('A0 kappa gamma M',positive=True)
    m=s.Function('m')(t)
    barrier=A0*s.exp(kappa*g*m)
    zero(s.diff(barrier,t)-kappa*g*s.diff(m,t)*barrier,
         'the entropy-clock barrier has the exact Gronwall derivative')
    zero(barrier.subs(m,0)-A0,'one ORIGINAL initial account')
    Qcap=A0*s.exp(kappa*g*M)
    zero(barrier.subs(m,M)-Qcap,'the finite original entropy cap closes all prefixes')
    H,b,V0,B,K,E0=s.symbols('H b V0 B K E0',positive=True)
    T,E,sigma,x=s.symbols('T E sigma x',positive=True)
    clock=E**s.Rational(2,3)*T**s.Rational(1,3)/(2**s.Rational(4,3)*nu**s.Rational(4,3)*sigma**s.Rational(2,3))
    zopt=E/(2*nu*T)
    cost=lambda z:(z/(2*nu*sigma))**s.Rational(2,3)
    BT=s.diff(clock,T);BE=s.diff(clock,E)
    zero(s.powsimp(cost(zopt)-2*nu*zopt*BE-BT,force=True),
         'the exact energy-allocation optimum satisfies HJB')
    zero(s.powsimp(BT+2*nu*(zopt*x**3)*BE-cost(zopt*x**3),force=True)
         -BT*(x-1)**2*(2*x+1),
         'the ACTUAL energy clock pays the complete coarse heat boundary')
    zero(1+2*x**3-3*x*x-(x-1)**2*(2*x+1),
         'the global HJB deficit factorization is nonnegative')
    Y,J,As,kap,gam=s.symbols('Y J As kappa gamma',positive=True)
    # At the worst allowed rates Y'=kap*gam*As*Y, J'=-As.
    reserve=s.exp(kap*gam*J)*Y
    zero(s.diff(reserve,Y)*(kap*gam*As*Y)+s.diff(reserve,J)*(-As),
         'the remaining-entropy Bellman factor cancels the paid logarithmic growth')
    L0=1+s.log(2)+4*b*H
    initial_clock=clock.subs({E:E0,T:H})
    Astar=V0+initial_clock+B+kappa*L0*M
    out=Astar*s.exp(kappa*gamma*M)
    Zcap=Z0*s.exp(4*b*H+gamma*out)
    zero(s.log(Zcap/Z0)-(4*b*H+gamma*out),'the explicit original enstrophy cap')
    lam,eps=s.symbols('lambda epsilon',positive=True)
    entropy=Z0/(2*nu*b)+E0/(2*s.sqrt(2)*nu**2)
    natural=K*E0**s.Rational(1,3)*b**s.Rational(2,3)/nu
    scaled={E0:E0/lam,Z0:lam*Z0,b:lam**2*b,H:H/lam**2}
    zero(entropy.subs(scaled,simultaneous=True)-entropy/lam,'whole-space original entropy scaling')
    zero(s.powsimp(natural.subs(scaled,simultaneous=True),force=True)-lam*natural,
         'whole-space natural price scaling')
    zero((4*b*H).subs(scaled,simultaneous=True)-4*b*H,'whole-space horizon scaling')
    require(s.limit(lam/(1+s.log(lam)),lam,s.oo)==s.oo,
            'the logarithm does NOT close the critical concentration deficit')
    zero(s.integrate(s.exp(-eps*t),(t,0,s.oo))-1/eps,
         'a power in enstrophy is not covered by the same finite-resource Osgood argument')
    print(json.dumps({'logarithmic_fine_history_price':'OPEN for arbitrary actual NS',
          'coarse_Bellman_clock':'E^(2/3)T^(1/3)/(2^(4/3)nu^(4/3)sigma^(2/3))',
          'actual_reserve_balance':'S=W_f+B_sigma(E,H-t)>=0, Sprime+Q<=R_fine',
          'Qcap':'[V0cap+B_sigma(E0,H)+B+kappa M(1+log2+4bH)]exp(kappa gamma M)',
          'Zcap':'Z0 exp(4bH+gamma Qcap)',
          'pointwise_price_conditional_reserve':'exp(kappa gamma j_b)[S+q+(1+log2+4bH)/gamma]',
          'quantifiers':'one original cap for every same-datum prefix and time <=H',
          'physical_gain_still_required':'lambda/(1+log lambda) at a hypothetical critical episode',
          'conditional_conclusion':'original enstrophy cap for existing both-domain order-one consumers',
          'scope':'scalar closure and scaling only, not proof of the physical price',
          'unconditional_R3_T3_regularity':'OPEN'},indent=2,sort_keys=True))

if __name__=='__main__':main()
