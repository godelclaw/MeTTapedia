"""A paid comparison of full and observed-high critical diffusion.

The norm estimates and all-prefix NS transfer are analytic, not Lean
certificates. Finite checks retain the Hessian, viscosity fraction and
original fee. The high-history payment remains open.
"""
import json
import sympy as s
import mixed_parent_action as f


def hessian_and_fee():
    q=s.Matrix(s.symbols('q0:3',real=True))
    l=s.Matrix(s.symbols('l0:3',real=True))
    delta=s.symbols('delta',positive=True)
    r2=delta**2+q.dot(q)
    a=3/(2*r2**s.Rational(1,4))
    H=a*(s.eye(3)-q*q.T/(2*r2))
    da=-a*q.dot(l)/(2*r2)
    formula=da*(s.eye(3)-q*q.T/(2*r2))-a*(l*q.T+q*l.T)/(2*r2)+a*q*q.T*q.dot(l)/r2**2
    for i in range(3):
        for j in range(3):
            actual=sum(s.diff(H[i,j],q[k])*l[k] for k in range(3))
            f.zero(actual-formula[i,j],'the full entropy Hessian has its stated displacement derivative')
    x=s.symbols('x',real=True)
    f.zero(s.Rational(11,4)-s.Rational(3,2)*x-s.Rational(5,4)*x**3
           -(1-x)*(5*x*x+5*x+11)/4,'the relative derivative constant keeps every term')
    f.need(s.Rational(11,2)<6,'a conservative global relative Hessian constant')
    e,ad,k,E,nu,I=s.symbols('epsilon a_delta kappa E0 nu I',positive=True)
    c=(1+e)**2
    B=(1+1/e)*ad*k*k
    bank=nu*B*(2*E/nu-I)/(2*c)
    initial=ad*k*k*E/(e*(1+e))
    f.zero(bank.subs(I,0)-initial,'the diffusion comparison has a finite original fee')
    f.zero(s.diff(bank,I)+nu*B/(2*c),'spent curl energy is not recharged at seams')
    f.zero(1/(1-e/(1+e))-(1+e),'the original regularizer gives the declared Hessian ratio')
    f.zero((6*(1+e)/e).subs(e,s.Rational(1,10))-66,'fixed original regularizer threshold')
    f.zero((1/(2*c)).subs(e,s.Rational(1,10))-s.Rational(50,121),'the natural diffusion fraction is retained')
    # The existing critical-profile self-bound used by entropy reconstruction.
    t=s.symbols('t',positive=True)
    f.zero(4*t**5-3*t**4-4*t*t+3
           -(t-1)**2*(4*t**3+5*t*t+6*t+3),'the entropy gradient price retains its exact remainder')
    return {'relative_Hessian_constant':'6/delta',
            'original_regularizer':'delta>=6 M_kappa(1+epsilon)/epsilon',
            'both_diffusion_orders':'Dhigh<=c Dfull+B Zeta and Dfull<=c Dhigh+B Zeta',
            'c':'(1+epsilon)^2','B':'(1+1/epsilon)a_delta kappa^2',
            'original_diffusion_fee':str(initial),
            'epsilon_one_tenth':{'delta_threshold':'66 M_kappa','natural_viscosity_fraction':'50/121'},
            'remaining_OPEN':'one original Kv bounds integral[Rpure-(nu/(2c))Dhigh] before every same-datum prefix'}


def kinematic_projection_obstruction():
    n=4096
    b=f.vadd(f.harmonic((0,1,0),(n,0,0)),
             f.harmonic((n,0,0),(0,-s.Rational(1,n),0)))
    expected=f.vadd(f.harmonic((0,1,0),(0,0,n),True),
                    f.harmonic((n,0,0),(0,0,1),True))
    f.physical(b)
    f.exact(f.curl(b),expected,'the counterfamily is a genuine smooth solenoidal curl')
    f.zero(f.energy(b)-(s.Rational(n*n,2)+s.Rational(1,2*n*n)),
           'the kinematic counterfield has finite energy')
    f.need(64**4>36**4*8,'the analytic diffusion-ratio lower bound exceeds three halves')
    return {'family':'b=(L cos y,-cos(Lx)/L,0), integer L>=3, delta=1, cutoff=2',
            'Dhigh_over_Dfull_lower':'sqrt(L)/(24*2^(3/4))',
            'at_L_4096_lower_exceeds':'3/2',
            'scope':'kinematic diffusion obstruction, not an actual generated NS prefix or a stretching counterexample'}


if __name__=='__main__':
    print(json.dumps({'paid_transfer':hessian_and_fee(),
                      'unqualified_projection_obstruction':kinematic_projection_obstruction(),
                      'scope':'finite algebra checks; analytic all-prefix transfer; no new Lean claim or critical history bound'},indent=2,sort_keys=True))
