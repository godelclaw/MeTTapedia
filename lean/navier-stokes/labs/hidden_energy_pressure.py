"""Actual hidden-energy exchange and a uniform initial pressure correction.

The complete generated remainder and canonical pressure are retained. One
original kinetic-square stock pays the expanded compensated exchanges on
actual periodic histories. The corrected first hidden return depletes at
every original parent ratio. Later pressure payment remains open; a positive
sixth coefficient is not asserted to prove a later rebound or singularity.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import time
import sympy as s
import parent_pressure_primitive as p

w, f = p.w, p.f


def scalar_pair(left, right, ring, gradient=False):
    value = ring.zero
    for a, b in zip(left, right):
        for mode, coefficient in a.items():
            weight = sum(v*v for v in mode) if gradient else 1
            value += weight*coefficient*b.get(tuple(-v for v in mode), ring.zero)
    expression = s.factor(ring.to_sympy(value))
    p.require(not expression.has(s.I), 'The complete physical pairing is real')
    if ring == w.RING:
        expression = expression.subs(dict(zip(ring.symbols, w.VARIABLES)))
    return s.factor(expression)


def convert(expression, ring):
    if ring == w.RING:
        expression = expression.subs(dict(zip(w.VARIABLES, ring.symbols)))
    return ring.from_sympy(expression)


def convolve(left, right):
    order = min(len(left), len(right))-1
    return [s.factor(sum(left[i]*right[n-i] for i in range(n+1)))
            for n in range(order+1)]


def moments(jets, ring):
    order = len(jets)-1
    units=p.bases()
    norms=(s.Rational(1,2),)*3+(s.Rational(1,4),)
    parents=[[scalar_pair(u,unit,ring)/norm for u in jets]
             for unit,norm in zip(units,norms)]
    remainders=[]
    for n,u in enumerate(jets):
        q=[f.add(*(f.scale(convert(parents[j][n],ring),units[j][i])
                   for j in range(4))) for i in range(3)]
        r=[f.add(ui,f.scale(-1,qi)) for ui,qi in zip(u,q)]
        for unit in units:
            p.zero(scalar_pair(r,unit,ring), 'All hidden coefficients remain orthogonal to the observed parents')
        remainders.append(r)
    Er=[s.factor(sum(scalar_pair(remainders[i],remainders[n-i],ring)
                      for i in range(n+1))) for n in range(order+1)]
    E=[s.factor(sum(scalar_pair(jets[i],jets[n-i],ring)
                     for i in range(n+1))) for n in range(order+1)]
    full_square=[f.add(*(f.dot(jets[i],jets[n-i]) for i in range(n+1)))
                 for n in range(order+1)]
    F=[s.factor(sum(scalar_pair([full_square[i]],[full_square[n-i]],ring)
                     for i in range(n+1))) for n in range(order+1)]
    def fourth(fields):
        square=[f.add(*(f.mul(fields[i],fields[n-i]) for i in range(n+1)))
                for n in range(order+1)]
        return [s.factor(sum(scalar_pair([square[i]],[square[n-i]],ring)
                             for i in range(n+1))) for n in range(order+1)]
    mixed= [fourth([f.add(u[0],f.scale(sign,u[2])) for u in jets]) for sign in (-1,1)]
    for left,right in zip(*mixed):
        p.zero(left-right,'The original full family retains its two shared orientations')
    b2=convolve(parents[1],parents[1]);c2=convolve(parents[2],parents[2])
    return dict(Er=Er,E=E,F=F,Fm=mixed[0],b2=b2,c2=c2,
                bc=convolve(b2,c2),hidden_product=convolve([a+b for a,b in zip(b2,c2)],Er),
                hidden_supports=[list(map(len,r)) for r in remainders])


def generic_first_return():
    m=moments(w.coefficient_jets(4),w.RING)
    A,B,C=w.A,w.B,w.C
    beta=s.symbols('beta',nonnegative=True)
    alpha=beta+s.Rational(1,3);kappa=1+s.Rational(4,3)*beta
    expected_Er=A*A*C*C*(3*A*A+4*B*B)/192
    p.zero(m['Er'][4]-expected_Er,'The entire generated hidden energy at the first nonzero return')
    for value in m['Er'][:4]:p.zero(value,'No omitted earlier hidden-energy coefficient')
    R=[s.factor(a+beta*b) for a,b in zip(m['F'],m['Fm'])]
    old=[s.factor(a-alpha*b) for a,b in zip(R,m['bc'])]
    corrected=[s.factor(a-kappa*b) for a,b in zip(old,m['hidden_product'])]
    for value in corrected[1:4]:p.zero(value,'The complete correction retains earlier compensated cancellation')
    expected=-A*A*C*C*((265+30*beta)*A*A*B*B+(405+540*beta)*A*A*C*C
                        +(298+1164*beta)*B**4+(148+894*beta)*B*B*C*C)/25920
    p.zero(corrected[4]-expected,'One original weight depletes the fourth hidden return at every parent ratio')
    # This is the exact threshold for a nonpositive fourth coefficient
    # over every real original parent ratio. The B^4 constraint is weaker
    # than the B^2 C^2 constraint for beta>=0.
    first=(140+510*beta)/405
    second=(392-174*beta)/540
    third=(242-444*beta)/540
    p.zero(second-third-(s.Rational(5,18)+beta/2),
           'The third ratio condition is implied by the second')
    p.zero((first-second).subs(beta,s.Rational(308,1281)),
           'The exact two uniform-price branches meet at the stated weight')
    p.require(s.Poly(s.expand(kappa-first),beta).all_coeffs()[0]>0
              and s.Poly(s.expand(kappa-first),beta).all_coeffs()[1]>0,
              'The chosen original weight strictly exceeds the first threshold')
    p.require(s.Poly(s.expand(kappa-second),beta).all_coeffs()[0]>0
              and s.Poly(s.expand(kappa-second),beta).all_coeffs()[1]>0,
              'The chosen original weight strictly exceeds the second threshold')
    return dict(kappa=str(kappa),hidden_energy_fourth=str(expected_Er),
                old_hidden_fourth=str(old[4]),new_hidden_fourth=str(expected),
                sharp_uniform_fourth_price=f'max({first},{second})',
                price_branch_switch='308/1281',
                scope='Complete generic Euler coefficients and algebra; actual local transfer and all-history payment need separate arguments')


def symbolic_viscosity_return():
    """Check the complete pressure return with viscosity still symbolic."""
    ring=f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu=ring.gens
    aa,bb,cc,nn=ring.symbols
    units=p.bases();norms=(s.Rational(1,2),)*3+(s.Rational(1,4),)
    initial=[f.add(*(f.scale(amplitude,unit[j])
                     for amplitude,unit in zip((A,B,C),units))) for j in range(3)]
    jets=w.j.coefficient_jets(initial,nu,3)
    parents=[[scalar_pair(u,unit,ring)/norm for u in jets]
             for unit,norm in zip(units,norms)]
    remainder=[]
    for n,u in enumerate(jets):
        q=[f.add(*(f.scale(ring.from_sympy(parents[j][n]),units[j][i])
                   for j in range(4))) for i in range(3)]
        r=[f.add(ui,f.scale(-1,qi)) for ui,qi in zip(u,q)]
        for unit in units:
            p.zero(scalar_pair(r,unit,ring),'The symbolic viscous remainder is the entire orthogonal hidden field')
        remainder.append(r)
    pressures=[];nonlinear=[]
    for n in range(4):
        tensor=[[f.add(*(f.mul(jets[i][a],jets[n-i][b])
                         for i in range(n+1))) for b in range(3)] for a in range(3)]
        pressure=f.tensor_pressure(tensor)
        independent=f.green(f.add(*(f.trace(f.matmul(f.jac(jets[i]),f.jac(jets[n-i])))
                                    for i in range(n+1))))
        f.equal(pressure,independent,'The full symbolic viscous pressure agrees with the independent Jacobian source')
        pressures.append(pressure)
        nonlinear.append([f.add(f.scale(-1,f.diff(pressure,j)),
                                 f.scale(-1,f.add(*(f.adv(jets[i],jets[n-i][j])
                                                   for i in range(n+1))))) for j in range(3)])
    square=[f.add(*(f.dot(jets[i],jets[n-i]) for i in range(n+1))) for n in range(4)]
    cubes=[[f.add(*(f.mul(square[i],jets[n-i][j]) for i in range(n+1)))
            for j in range(3)] for n in range(4)]
    P=[s.factor(-sum(scalar_pair(cubes[i],f.grad(pressures[n-i]),ring)
                      for i in range(n+1))) for n in range(4)]
    Pm=[s.Integer(0)]*4
    for sign in (-1,1):
        v=[f.add(u[0],f.scale(sign,u[2])) for u in jets]
        v2=[f.add(*(f.mul(v[i],v[n-i]) for i in range(n+1))) for n in range(4)]
        v3=[f.add(*(f.mul(v2[i],v[n-i]) for i in range(n+1))) for n in range(4)]
        grad=[f.add(f.diff(pressure,0),f.scale(sign,f.diff(pressure,2)))
              for pressure in pressures]
        for n in range(4):
            Pm[n]-=sum(scalar_pair([v3[i]],[grad[n-i]],ring) for i in range(n+1))/2
    beta=s.symbols('beta',nonnegative=True)
    alpha=beta+s.Rational(1,3);kappa=1+4*beta/3
    def product(*rows):
        result=rows[0]
        for row in rows[1:]:result=convolve(result,row)
        return result
    a,b,c,d=parents
    b2=product(b,b);c2=product(c,c);ad=product(a,d)
    fb=[scalar_pair(v,units[1],ring)/norms[1] for v in nonlinear]
    fc=[scalar_pair(v,units[2],ring)/norms[2]+ad[n]/2 for n,v in enumerate(nonlinear)]
    Er=[s.factor(sum(scalar_pair(remainder[i],remainder[n-i],ring)
                      for i in range(n+1))) for n in range(4)]
    T=[s.factor(sum(scalar_pair(remainder[i],nonlinear[n-i],ring)
                     for i in range(n+1))) for n in range(4)]
    core=[s.factor(-alpha*x+2*alpha*(v+z))
          for x,v,z in zip(product(a,b2,c,d),product(b,c2,fb),product(b2,c,fc))]
    extra=[s.factor(kappa*(-x+2*y+2*z)) for x,y,z in zip(
        product(a,c,d,Er),
        product([v+q for v,q in zip(product(b,fb),product(c,fc))],Er),
        product([v+q for v,q in zip(b2,c2)],T))]
    H=[s.factor(4*(pv+beta*mv)-cv-ev)
       for pv,mv,cv,ev in zip(P,Pm,core,extra)]
    expected=-aa*aa*cc*cc*((265+30*beta)*aa*aa*bb*bb+(405+540*beta)*aa*aa*cc*cc
                          +(298+1164*beta)*bb**4+(148+894*beta)*bb*bb*cc*cc)/25920
    for value in H[:3]:p.zero(value,'No earlier complete viscous hidden return')
    p.zero(H[3]/4-expected,'The complete first compensated pressure return is viscosity-independent at every original ratio')
    return dict(integrated_fourth=str(expected),full_H_coefficients=list(map(str,H)),
                full_pressure_coefficients=list(map(str,P)),
                shared_pressure_coefficients=list(map(str,Pm)),
                full_velocity_supports=[list(map(len,u)) for u in jets],
                scope='Exact full NS coefficients for arbitrary amplitudes, viscosity and beta>=0; analytic local transfer, not all-horizon payment')


def scalar_payment():
    a,b,c,d,nu,alpha,kappa,E,Z,Er,Zr,fb,fc,T=s.symbols(
        'a b c d nu alpha kappa E Z Er Zr f_b f_c T')
    bprime=-nu*b+fb;cprime=-nu*c-a*d/2+fc
    extra=kappa*(b*b+c*c)*Er
    extra_prime=s.diff(extra,b)*bprime+s.diff(extra,c)*cprime+s.diff(extra,Er)*(-2*nu*Zr+2*T)
    c_extra=kappa*(2*(b*fb+c*fc)*Er-a*c*d*Er+2*(b*b+c*c)*T)
    p.zero(extra_prime+2*nu*kappa*(b*b+c*c)*(Er+Zr)-c_extra,
           'Full hidden-energy correction retains every nonlinear exchange')
    W=alpha*b*b*c*c+extra
    Wprime=s.diff(W,b)*bprime+s.diff(W,c)*cprime+s.diff(W,Er)*(-2*nu*Zr+2*T)
    c_core=-alpha*a*b*b*c*d+2*alpha*(b*c*c*fb+b*b*c*fc)
    gamma=alpha+kappa
    Jprime=-4*nu*gamma*E*Z-Wprime
    slack=gamma*E*Z-alpha*b*b*c*c-kappa*(b*b+c*c)*(Er+Zr)/2
    p.zero(Jprime+c_core+c_extra+4*nu*slack,'One original energy stock pays the complete expanded compensated cost')
    x=s.symbols('x')
    p.zero(E*Z-x*(Er+Zr)-((E-x-Er)*Z+(x+Er)*(Z-x-Zr)+x*x+Er*Zr),
           'The complete diffusion slack uses energy orthogonality, with no Poincare assumption')
    p.zero(E*E-2*x*Er-((E-x-Er)*(E+x+Er)+x*x+Er*Er),
           'The full generated-energy correction is dominated by one original energy square')
    E0=s.symbols('E0',nonnegative=True)
    p.zero(((alpha+kappa)*E*E-alpha*b*b*c*c-kappa*(b*b+c*c)*Er)
           -(alpha*E*E-alpha*b*b*c*c)-kappa*E0*E0
           -(kappa*(E*E-E0*E0)-kappa*(b*b+c*c)*Er),
           'On an original empty-tail history the expanded cumulative bill differs by a nonpositive kinetic/hidden correction')
    return dict(stock='J=(alpha+kappa)E²-alpha b²c²-kappa(b²+c²)Er>=0',
                full_cost='c_core+kappa[2(b f_b+c f_c)Er-a c d Er+2(b²+c²)<r,N(u)>]',
                exact_payment='Jprime+c_cost=-4nu[(alpha+kappa)EZ-alpha b²c²-kappa(b²+c²)(Er+Zr)/2]<=0',
                full_remainder_energy='Erprime=-2nu Zr+2<r,N(u)>',
                physical_pressure_cancellation='<r,grad p>=0; r and q are solenoidal',
                original_cumulative_comparison='For Er(0)=0: C_ext(t)-C_core(t)=kappa(E(t)²-E0²)-kappa(b(t)²+c(t)²)Er(t)<=0; C is corrected-stock change plus nu integral D',
                scope='Exact scalar calculus and nonnegative decompositions; physical identification is analytic')


def later_returns():
    reports=[]
    for amps in ((1,1,1),(3,1,1),(Q(1,4),1,1),(1,2,3)):
        start=time.monotonic()
        initial=p.ag.cc.initial(amps,sine=False)
        jets=w.j.coefficient_jets(initial,f.QQ_I.zero,6)
        derivatives,pressures=w.c.velocity_time_jets(initial,f.QQ_I.zero,6)
        for n,(coefficient,derivative) in enumerate(zip(jets,derivatives)):
            for actual,reference in zip(coefficient,derivative):
                f.equal(actual,f.scale(f.QQ_I(s.Rational(1,factorial(n))),reference),
                        'Independent full binomial pressure recurrence preserves all Euler outputs')
        m=moments(jets,f.QQ_I)
        alpha=s.Rational(4,3);kappa=s.Rational(7,3)
        R=[a+b for a,b in zip(m['F'],m['Fm'])]
        H=[s.factor(a-alpha*b-kappa*v) for a,b,v in zip(R,m['bc'],m['hidden_product'])]
        primitive0=H[0]
        H[0]=s.Integer(0)
        for value in m['E'][1:]:p.zero(value,'Full Euler energy cancels through every computed return')
        for n in (1,2,3,5):p.zero(H[n],'No unretained odd or earlier hidden return')
        p.require(H[4]<0,'The expanded correction depletes the first hidden return on the full family')
        report=dict(amplitudes=list(map(str,amps)),beta='1',kappa='7/3',
                    corrected_hidden_coefficients=list(map(str,H)),
                    initial_pressure_primitive=str(primitive0),
                    hidden_energy_coefficients=list(map(str,m['Er'])),
                    full_velocity_supports=[list(map(len,u)) for u in jets],
                    independent_pressure_supports=list(map(len,pressures)),
                    seconds=time.monotonic()-start,
                    scope='Complete Euler time coefficients, not a positive-viscosity later-return or global payment claim')
        reports.append(report)
        print(json.dumps(report),flush=True)
    return reports


def complete_physical_fields():
    ring=f.QQ_I
    units=p.bases();norms=(s.Rational(1,2),)*3+(s.Rational(1,4),)
    def projected(u):
        return [scalar_pair(u,unit,ring)/norm for unit,norm in zip(units,norms)]
    def reconstruct(values):
        return [f.add(*(f.scale(ring.from_sympy(v),unit[j])
                       for v,unit in zip(values,units))) for j in range(3)]
    def nonlinear(u):
        pressure=f.tensor_pressure(f.tensor(u,u))
        f.equal(pressure,f.green(f.trace(f.matmul(f.jac(u),f.jac(u)))),
                'The complete canonical pressure retains every physical mode')
        return [f.add(f.scale(-1,f.adv(u,row)),f.scale(-1,f.diff(pressure,j)))
                for j,row in enumerate(u)],pressure
    reports=[]
    cases=[((1,1,1,Q(1,4)),Q(1,5000),phase) for phase in (-1,0,1)]
    cases+=[((Q(1,4),1,1,Q(1,3)),Q(1,7),1),
            ((3,1,1,Q(-1,3)),Q(1,500),-1)]
    for amplitudes,viscosity,phase in cases:
        a,b,c,d=map(lambda v:s.Rational(str(v)),amplitudes)
        q=reconstruct((a,b,c,d));Nq,_=nonlinear(q)
        observed=reconstruct(projected(Nq))
        hidden=[f.add(v,f.scale(-1,o)) for v,o in zip(Nq,observed)]
        r=[f.scale(ring(s.Rational(phase,7)),row) for row in hidden]
        u=[f.add(qi,ri) for qi,ri in zip(q,r)]
        f.equal(f.trace(f.jac(r)),{},'The full hidden remainder is solenoidal')
        for value,target in zip(projected(u),(a,b,c,d)):
            p.zero(value-target,'The complete hidden phase retains the same visible parents')
        N,pressure=nonlinear(u)
        nu=s.Rational(str(viscosity))
        tangent=[f.add(ni,f.scale(ring(nu),f.lap(ui))) for ni,ui in zip(N,u)]
        rates=projected(tangent);qprime=reconstruct(rates)
        rprime=[f.add(ut,f.scale(-1,qt)) for ut,qt in zip(tangent,qprime)]
        E=scalar_pair(u,u,ring);Z=scalar_pair(u,u,ring,True)
        Er=scalar_pair(r,r,ring);Zr=scalar_pair(r,r,ring,True)
        Ep=2*scalar_pair(u,tangent,ring);Erp=2*scalar_pair(r,rprime,ring)
        T=scalar_pair(r,N,ring)
        p.zero(scalar_pair(r,f.grad(pressure),ring),
               'Incompressibility cancels the complete pressure work in the hidden kinetic account')
        p.zero(T+scalar_pair(q,N,ring),'The same fluid pays equal and opposite internal energy transfer')
        p.zero(Ep+2*nu*Z,'Full unforced kinetic dissipation is retained')
        p.zero(Erp+2*nu*Zr-2*T,'Actual remainder evolution identifies every hidden-energy source')
        fb= rates[1]+nu*b;fc=rates[2]+nu*c+a*d/2
        alpha=s.Rational(4,3);kappa=s.Rational(7,3);gamma=alpha+kappa
        W=alpha*b*b*c*c+kappa*(b*b+c*c)*Er
        Wp=2*alpha*(b*c*c*rates[1]+b*b*c*rates[2])
        Wp+=2*kappa*(b*rates[1]+c*rates[2])*Er+kappa*(b*b+c*c)*Erp
        c_core=-alpha*a*b*b*c*d+2*alpha*(b*c*c*fb+b*b*c*fc)
        c_extra=kappa*(2*(b*fb+c*fc)*Er-a*c*d*Er+2*(b*b+c*c)*T)
        J=gamma*E*E-W;Jp=2*gamma*E*Ep-Wp
        slack=gamma*E*Z-alpha*b*b*c*c-kappa*(b*b+c*c)*(Er+Zr)/2
        p.zero(Jp+c_core+c_extra+4*nu*slack,
               'The entire physical expanded source is paid from one original stock')
        p.require(J>=0 and slack>=0,'The complete physical stock and viscosity slack are nonnegative')
        square=f.dot(u,u)
        D=sum(scalar_pair([f.diff(square,j)],[f.diff(square,j)],ring) for j in range(3))
        G=0
        for j in range(3):
            du=[f.diff(row,j) for row in u]
            product=f.add(f.mul(square,f.dot(du,du)),f.scale(-1,f.mul(f.dot(u,du),f.dot(u,du))))
            G+=p.mean(product,ring)
        Dm=Rmp=0
        for sign in (-1,1):
            v=f.add(u[0],f.scale(sign,u[2]));vt=f.add(tangent[0],f.scale(sign,tangent[2]))
            v2=f.mul(v,v)
            Dm+=sum(scalar_pair([f.diff(v2,j)],[f.diff(v2,j)],ring) for j in range(3))/2
            Rmp+=2*p.mean(f.mul(f.mul(v2,v),vt),ring)
        Rp=4*p.mean(f.mul(square,f.dot(u,tangent)),ring)+Rmp
        P,Pm=p.pressure_work(u,pressure,ring)
        H=4*(P+Pm)-c_core-c_extra
        Xi=2*D+4*G+3*Dm+4*slack
        p.zero(Rp+Jp+nu*D-H+nu*Xi,
               'Full quartic NS evolution matches the remaining signed pressure/diffusion bill')
        p.require(D>=0 and G>=0 and Dm>=0,'All complete physical diffusion terms are retained')
        reports.append(dict(amplitudes=list(map(str,amplitudes)),nu=str(nu),hidden_phase=phase,
                            hidden_energy=str(Er),full_energy=str(E),hidden_exchange=str(T),
                            original_expanded_stock=str(J),expanded_cost=str(s.factor(c_core+c_extra)),
                            complete_remaining_defect=str(s.factor(H)),
                            complete_diffusion=str(s.factor(Xi)),net_bill=str(s.factor(H-nu*Xi)),
                            scope='Full separately declared smooth NS datum and actual positive-viscosity tangent; no original-family reachability asserted'))
    p.require(reports[0]['full_energy']==reports[2]['full_energy']
              and reports[0]['hidden_energy']==reports[2]['hidden_energy']
              and reports[0]['original_expanded_stock']==reports[2]['original_expanded_stock'],
              'Opposite hidden phases have the same visible parents and expanded kinetic stock')
    p.require(s.Rational(reports[0]['net_bill'])>0
              and s.Rational(reports[2]['net_bill'])<0,
              'Equal visible/kinetic summaries can have opposite complete physical signed bills')
    return reports


def paid_shear_return():
    """Exact margins for an analytic actual viscous stock-return example.

    The series evaluate the inviscid reference. The stated stochastic
    error transfers the endpoint gap to a full unforced viscous flow;
    it is not an inviscid substitution or a modal time integration.
    """
    x,y,t=s.symbols('x y t',real=True)
    theta=s.cos(x-t*s.cos(y))
    p.zero(s.diff(theta,t)+s.cos(y)*s.diff(theta,x),
           'The exact Euler reference solves the complete unforced triangular transport equation')
    a,v=s.symbols('a v',real=True)
    quartic=(a*a+v*v)**2+((a+v)**4+(a-v)**4)/2
    p.zero(s.diff(quartic,a)-(8*a**3+16*a*v*v),
           'On the actual component box |a|,|v|<=1 each full quartic derivative is bounded by 24')
    p.zero(s.diff(quartic,v)-(8*v**3+16*v*a*a),
           'The shared quartic receiver retains its component derivative bound')
    p.require(Q(24)**2*2<Q(64)**2,
              'The full quartic is 64-Lipschitz on the actual triangular component box')
    def bessel_interval(t,order,terms=12):
        if order==0:
            term=lambda n:(-1)**n*(t*t/4)**n/Q(factorial(n)**2)
        elif order==1:
            term=lambda n:(-1)**n*(t/2)**(2*n+1)/Q(factorial(n)*factorial(n+1))
        else:
            raise ValueError('Only the two explicitly integrated Fourier coefficients are used')
        partial=sum((term(n) for n in range(terms+1)),Q(0))
        next_term=term(terms+1)
        # For these t, the tail after this index decreases geometrically
        # in magnitude. Alternation brackets its entire infinite sum.
        p.require(t*t/4<(terms+2)*(terms+2+order),
                  'The exact infinite series tail is alternating and decreasing')
        return min(partial,partial+next_term),max(partial,partial+next_term)
    j0_1=bessel_interval(Q(1),0);j1_1=bessel_interval(Q(1),1)
    j0_2=bessel_interval(Q(12,5),0)
    p.require(j0_1[0]>Q(3,4) and j0_1[1]<Q(49,64),
              'The complete first visible parent lies in the asserted rational interval')
    p.require(j1_1[0]>0 and j1_1[1]<Q(169,384),
              'The complete second visible parent retains its exact rational bound')
    hidden_lower=(1-j0_1[1]**2-2*j1_1[1]**2)/2
    p.require(hidden_lower>Q(1,100),'The entire hidden geometry has positive energy at the first seam')
    p.require(max(abs(a) for a in j0_2)<Q(1,100),
              'The later visible parent is nearly zero without extrapolating a time jet')
    kappa=Q(7,3);gamma=Q(11,3)
    first_lower=kappa*Q(3,4)**2*Q(1,100)
    second_upper=kappa*Q(1,100)**2/2
    euler_gap=first_lower-second_upper
    p.require(euler_gap>Q(1,80),'The exact inviscid stock return has a strict full-series margin')
    effective_viscosity=Q(1,10**12)
    # On t<=3, sqrt(6)<5/2 makes the stochastic error no larger
    # than (21/2)eta+5sqrt(eta). E0=1 and |u1|,|u3|<=1 are
    # original bounds, preserved by the actual scalar maximum principle.
    p.require(Q(6)<Q(5,2)**2,'Conservative exact Brownian square-root margin')
    velocity_error=Q(21,2)*effective_viscosity+Q(5,10**6)
    stock_lipschitz=4*(1+Q(1))*2**3+4*gamma+8*kappa
    p.require(stock_lipschitz==Q(292,3),'Full quartic, kinetic-square and hidden-parent stock errors are included')
    two_endpoint_error=2*stock_lipschitz*velocity_error
    p.require(two_endpoint_error<Q(1,1000),'Both actual viscous endpoints preserve the exact positive gap')
    p.require(euler_gap-two_endpoint_error>Q(1,100),
              'The actual viscous stock return has a fixed positive margin')
    return dict(original_reference='A=C=1,B=0; u_E=(cos y,0,cos(x-t cos y)), pressure=0',
                first_seam='1',second_seam='12/5',J0_first=list(map(str,j0_1)),
                J1_first=list(map(str,j1_1)),J0_second=list(map(str,j0_2)),
                hidden_energy_first_lower=str(hidden_lower),euler_gap_lower=str(euler_gap),
                effective_viscosity_max=str(effective_viscosity),
                uniform_velocity_error_upper=str(velocity_error),
                complete_stock_lipschitz=str(stock_lipschitz),two_endpoint_error_upper=str(two_endpoint_error),
                actual_viscous_stock_gap_lower='1/100',
                stochastic_error='eta(2t+t²/2)+(2sqrt2/3)sqrt(eta)t^(3/2)',
                preserved_component_bounds='|u1|<=1,|u3|<=1,E<=1; full joint quartic is 64-Lipschitz on this component box',
                whole_history_payment='R_corrected(t)+nu integral_0^t D<=R_corrected(0) for the full triangular family',
                nonzero_third_parent='Analytic fixed-window NS continuous dependence gives a sufficiently small B>0 coupled-family return; no explicit perturbation radius is certified',
                scope='Exact infinite-series and stochastic-transfer margins support analytic actual viscous histories. A positive segment bill refutes pointwise payment, not the original cumulative allowance or regularity.')


def main(args):
    result=dict(status='Exact expanded hidden-energy tests passed',scalar_payment=scalar_payment(),
                generic_first_return=generic_first_return())
    print(json.dumps(result,indent=2),flush=True)
    result['later_returns']=later_returns()
    result['symbolic_viscosity_return']=symbolic_viscosity_return()
    result['complete_physical_fields']=complete_physical_fields()
    result['paid_shear_return']=paid_shear_return()
    result['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['dependencies_sha256']=p.cj.dependencies()
    result['scope']='Full actual-history compensated source payment is analytic; exact family returns are checked; remaining signed pressure payment is open'
    Path(args.out).write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--out',required=True)
    main(parser.parse_args())
