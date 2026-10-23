#!/usr/bin/env python3
"""A joint generated-field stock tested against full unforced NS.

Let H_s=exp(s Delta), N(u)=-Pi div(u tensor u),
 B(u)=integral_0^infinity H_s N(H_s u) ds,
 M=||Lambda^.5 u||2^2, L=||Lambda^1.5 u||2^2,
 C3=2<Lambda u,B(u)>, R4=||Lambda^.5 B(u)||2^2.
C3 is the existing cubic heat primitive, not a new correction. Retaining
the full joint field gives, for c>1, the coercive stock
 Rc=M+C3/nu+c R4/nu^2
   =(1-1/c)M+c||Lambda^.5(B/nu+u/c)||2^2.
Its actual full NS derivative is
 Rc'+2nu L=(Q4+c H4)/nu+c G5/nu^2,
 Q4=DC3[N], H4=DR4[Delta u], G5=DR4[N].
No current generated modes, shared phases or pressure terms are dropped.
B is an explicit functional of the current velocity, not an independently
evolving generated fluid. Its derivative is taken along the actual NS field.

On a single periodic shell |k|=kappa, Q4+2H4<=-||N(u)||2^2/(9kappa).
The complete quartic term is therefore favorable at every amplitude.
If a translation maps the entire input to -u, then G5=0. In particular
this holds for single shells with odd integer squared radius. This is a
statement at the current shell state, not a preserved geometry theorem.

The four-pair, three-dimensional sqrt(2)-shell fixture below has G5>0.
At nu=1/128, Rc'>0 for EVERY c>=0, although M'<0. Thus no constant
coercive completion weight, even chosen from this datum, makes Rc a
universal monotone stock. These are actual unforced NS initial derivatives
with every output and canonical pressure, not Galerkin or controlled paths.
Continuity gives one positive local interval of growth for all c>=0.

The bilinear heat bound and NS differentiation hold on R3 and the mean-zero
torus. A Schwartz packet localization transfers the monotonicity failure to
R3. The exact single-shell estimate itself is periodic; a nonzero R3 L2 field
cannot be supported on a sphere. Continuum bounds, localization and local
intervals are analytic, not new Lean proofs. Complete original-data history
payment and arbitrary-data global regularity remain OPEN on both domains.
"""

import json
from math import isqrt

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
import shared_plane_history as h
import helicity_renewal as hr
import critical_heat_resolvent as cr


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(x,label):
    require(s.simplify(s.expand(x))==0,(label,x))


def add(a,b):
    return [f.add(x,y) for x,y in zip(a,b)]


def scale(a,u):
    return [f.scale(a,x) for x in u]


def generated(u,direction=None):
    """Exact B and DB[direction], keeping the physical current input heat ages."""
    out=[[{}, {}, {}],[{}, {}, {}]]
    for (k,age,degree),value in cr.gnonlinear(cr.grade(u,direction)).items():
        denominator=sum(x*x for x in k)+age
        for j in range(3):
            out[degree][j]=f.add(out[degree][j],{k:value[j]/denominator})
    return [[f.clean(z) for z in row] for row in out]


def resources(u):
    N,pressure=c.nonlinear(u)
    heat=[f.lap(z) for z in u]
    B,DBN=generated(u,N)
    DBheat=generated(u,heat)[1]
    for a,b in zip(DBheat,scale(-1,add([f.lap(z) for z in B],N))):
        f.equal(a,b,'DB[Delta u]+Delta B=-N, with every source mode')
    p=hr.sobolev_pair
    C3=2*p(u,B)
    Q4=2*p(N,B)+2*p(u,DBN)
    H4=2*p(B,DBheat)
    G5=2*p(B,DBN)
    viscosity,weight=s.symbols('viscosity weight',positive=True)
    direct_M=2*viscosity*p(u,heat)+2*p(u,N)
    direct_C=2*viscosity*(p(heat,B)+p(u,DBheat))+2*p(N,B)+2*p(u,DBN)
    direct_R=2*viscosity*p(B,DBheat)+2*p(B,DBN)
    zero(direct_M+direct_C/viscosity+weight*direct_R/viscosity**2
         +2*viscosity*p(u,u,3)-(Q4+weight*H4)/viscosity-weight*G5/viscosity**2,
         'the entire viscosity and completion-weight polynomial, not fitted samples')
    oldC3=cr.primitives(u,N)[0]
    zero(C3-oldC3[0],'the same accepted scalar heat primitive')
    zero(Q4-oldC3[1],'all three derivative positions of the accepted primitive')
    # Independent exact quadratic polarization, with all output frequencies.
    Bplus=generated(add(u,N))[0]
    BN=generated(N)[0]
    for a,b in zip(DBN,add(add(Bplus,scale(-1,B)),scale(-1,BN))):
        f.equal(a,b,'complete directional field derivative by exact polarization')
    for nu in [s.Rational(1,128),s.Rational(2,7)]:
        du=add(N,scale(nu,heat))
        DBdu=generated(u,du)[1]
        for weight in [s.Rational(3,2),s.Integer(2),s.Integer(7)]:
            direct=2*p(u,du)+2*(p(du,B)+p(u,DBdu))/nu+2*weight*p(B,DBdu)/nu**2
            formula=-2*nu*p(u,u,3)+(Q4+weight*H4)/nu+weight*G5/nu**2
            zero(direct-formula,'entire actual NS stock derivative, not an autonomous generated field')
    return dict(u=u,N=N,pressure=pressure,B=B,DBN=DBN,
                M=p(u,u),L=p(u,u,3),C3=C3,R4=p(B,B),Q4=Q4,H4=H4,G5=G5)


def rational_interval(expr):
    lo=hi=s.Integer(0)
    den=10**8
    for term in s.Add.make_args(s.expand(expr)):
        coefficient,root=term.as_coeff_Mul()
        if root==1:
            require(coefficient.is_Rational,'exact rational term')
            lo+=coefficient;hi+=coefficient
            continue
        require(coefficient.is_Rational and root.is_Pow and root.exp==s.Rational(1,2)
                and root.base.is_Integer and root.base>0,'exact linear radical expression')
        integer=isqrt(int(root.base)*den*den)
        lower,upper=s.Rational(integer,den),s.Rational(integer+1,den)
        require(lower**2<=root.base<upper**2,'proved rational radical enclosure')
        lo+=coefficient*(lower if coefficient>=0 else upper)
        hi+=coefficient*(upper if coefficient>=0 else lower)
    return lo,hi


def shell_identity(row):
    u,N=row['u'],row['N']
    radii={sum(a*a for a in k) for k in hr.modes(u)}
    require(len(radii)==1,'the stated current single-shell hypothesis')
    radius2=radii.pop();kappa=s.sqrt(radius2)
    spectral=s.Integer(0)
    for k in hr.modes(N):
        q2=sum(a*a for a in k)
        require(0<q2<=4*radius2,'full convolution support; no invented shell confinement')
        energy=s.Rational(hr.coefficient_inner(hr.coefficient(N,k),hr.coefficient(N,k)))
        spectral+=2*(s.sqrt(q2)-kappa)*energy/(q2+2*radius2)
        for j in range(3):
            require(row['B'][j].get(k,f.ZERO)==N[j].get(k,f.ZERO)/(q2+2*radius2),
                    'exact complete generated field on a shell')
    zero(row['C3'],'single-shell cubic critical forecast, distinct from older quintic pressure forecasts')
    zero(row['Q4']-spectral,'complete Q4 source formula')
    zero(row['H4']+4*radius2*row['R4'],'complete quartic heat derivative')
    margin=-row['Q4']-2*row['H4']-s.Rational(h.energy(N))/(9*kappa)
    require(rational_interval(s.expand(margin))[0]>=0,'uniform favorable quartic bound in the actual fixture')
    return dict(kappa=str(kappa),quartic=str(s.expand(row['Q4']+2*row['H4'])),
                source_energy=str(h.energy(N)),G5=str(s.expand(row['G5'])))


def universal_algebra():
    x=s.symbols('x',nonnegative=True)
    numerator=x**3-x*x-2*x-2
    factor=(x-2)*(x**3+20*x*x+26*x+16)
    zero(18*numerator+(x*x+2)**2-factor,'uniform source coefficient on0<=x<=2')
    require(all(a>=0 for a in s.Poly(x**3+20*x*x+26*x+16,x).all_coeffs()),
            'the positive factor proves the claimed sign on the entire interval')
    M,C3,R4,nu,weight=s.symbols('M C3 R4 nu weight',positive=True)
    # Squared Hilbert expressions retain the SAME generated-field witness.
    expanded=(1-1/weight)*M+weight*(R4/nu**2+C3/(weight*nu)+M/weight**2)
    zero(expanded-(M+C3/nu+weight*R4/nu**2),'exact joint coercive completion, c>1')
    # Critical NS scaling: actual stock does not remove any unknown dynamics.
    return dict(single_shell_bound='Q4+2H4<=-||N(u)||2^2/(9kappa)',
                sign_factor='(x-2)*(x^3+20x^2+26x+16)<=0 for0<=x<=2',
                stock_lower='Rc>=(1-1/c)M, c>1',
                initial_upper='M0+2CB*M0^(3/2)/nu+c*CB^2*M0^2/nu^2',
                heat_bound='||Lambda^.5 B(u)||2<=CB*M; CB=CN*sqrt(pi/8)',
                heat_identity='DB(u)[Delta u]+Delta B(u)=-N(u)',
                odd_shell_cancellation='integer |k|^2 odd => translation pi*(1,1,1) sends u to-u => G5=0',
                cancellation_scope='current periodic shell state only; actual NS immediately generates other shells')


def simple_counterexample():
    ks=[(1,1,0),(1,-1,0),(1,0,1),(0,1,1)]
    ps=[(1,-1,0),(1,1,0),(1,0,-1),(0,1,-1)]
    qs=[(0,0,1),(0,0,1),(0,1,0),(1,0,0)]
    data=[]
    for k,p,q in zip(ks,ps,qs):
        data.extend([(k,p,True),(k,q,False)])
    u=h.waves(data);row=resources(u)
    require(s.Matrix(ks).rank()==3,'genuine three-dimensional frequency span')
    require(len(hr.modes(row['N']))==20 and len(row['pressure'])==24
            and len(hr.modes(row['DBN']))==76,'all nonlinear, pressure and changing-parent outputs')
    for a,b in zip(c.nonlinear(u)[0],row['N']):
        f.equal(a,b,'canonical full unforced NS source')
    zero(row['M']-6*s.sqrt(2),'critical moment')
    zero(row['L']-12*s.sqrt(2),'complete physical critical diffusion')
    expected_R=s.Rational(1,8)+4*s.sqrt(6)/75+s.sqrt(2)/8
    expected_G=-37*s.sqrt(6)/1800+s.sqrt(2)/240+s.Rational(1,12)
    zero(row['R4']-expected_R,'exact generated-field moment')
    zero(row['G5']-expected_G,'shared changing-parent feedback, including all phases')
    nu=s.Rational(1,128)
    # Rc'/128 = base + c*slope, with exact positive bounds for BOTH coefficients.
    base=s.expand(row['Q4']-row['L']/8192)
    slope=s.expand(row['H4']+128*row['G5'])
    require(rational_interval(base)[0]>s.Rational(8,5),'positive term independent of the completion weight')
    require(rational_interval(slope)[0]>s.Rational(3,2),'positive term multiplying EVERY nonnegative weight')
    minus=resources(scale(-1,u))
    zero(minus['R4']-row['R4'],'phase reversal preserves the generated-field norm')
    zero(minus['Q4']-row['Q4'],'phase reversal preserves the full quartic term')
    zero(minus['H4']-row['H4'],'phase reversal preserves the full heat term')
    zero(minus['G5']+row['G5'],'phase reversal flips the complete quintic return')
    double=lambda v,a:[{tuple(2*x for x in k):a*z for k,z in component.items()} for component in v]
    doubled=double(u,2)
    doubled_N,doubled_pressure=c.nonlinear(doubled)
    for a,b in zip(doubled_N,double(row['N'],8)):
        f.equal(a,b,'doubling retains the entire nonlinear NS equation')
    f.equal(doubled_pressure,double([row['pressure']],4)[0],'complete doubled pressure')
    doubled_B=generated(doubled)[0]
    for a,b in zip(doubled_B,double(row['B'],2)):
        f.equal(a,b,'doubled joint heat functional retains every generated parent')
    zero(hr.sobolev_pair(doubled,doubled)-8*row['M'],'periodic critical-stock cover factor')
    zero(hr.sobolev_pair(doubled_B,doubled_B)-8*row['R4'],'periodic generated-stock cover factor')
    return dict(shell=shell_identity(row),M=str(row['M']),L=str(row['L']),C3=str(row['C3']),
                R4=str(row['R4']),Q4=str(s.expand(row['Q4'])),H4=str(s.expand(row['H4'])),
                G5=str(s.expand(row['G5'])),viscosity='1/128',
                actual_critical_rate=str(-2*nu*row['L']),
                stock_rate='Rcprime=128*(base+c*slope)>128*(8/5+3c/2), ALL c>=0',
                base=str(base),slope=str(slope),
                initial_modes=8,nonlinear_modes=20,pressure_modes=24,changing_parent_modes=76,
                initial_frequencies=ks,cosine_polarizations=ps,sine_polarizations=qs,
                actual_unforced_initial_jet=True,external_force=False,
                all_constant_coercive_completion_weights_fail_monotonicity=True,
                data_dependent_but_time_constant_weight_also_fails=True,
                current_same_norm_phase_reversal_changes_feedback=True,
                actual_positive_interval='analytic local existence and two-coefficient continuity give one common interval for all c>=0; not a Fourier-closed evolution')


def main():
    odd=h.waves([((1,0,0),(0,1,2),False),((0,1,0),(3,0,-1),True),
                 ((0,0,1),(1,2,0),False)])
    oddrow=resources(odd)
    zero(oddrow['G5'],'odd squared-radius shell quintic cancellation')
    print(json.dumps(dict(
        uniform_generation_law=universal_algebra(),
        odd_shell_calibration=shell_identity(oddrow),
        complete_unforced_counterexample=simple_counterexample(),
        full_actual_stock_law='Rcprime+2nuL=(Q4+cH4)/nu+cG5/nu^2',
        scaling=dict(R3_stock='invariant',R3_rate='lambda^2',
                     periodic_doubling_stock='8Rc',periodic_doubling_rate='32Rcprime',
                     full_NS_dynamics_retained=True),
        scope=dict(new_Lean_certification=False,full_original_data_payment=False,
                   actual_unforced_blowup=False,all_reserves_refuted=False,
                   exact_shell_theorem='periodic, not a nonzero R3 L2 sphere-supported field',
                   whole_space_failure='analytic Schwartz localization; full actual unforced local prefixes',
                   future_single_shell_persistence_assumed=False,
                   autonomous_evolution_of_generated_or_filtered_field_assumed=False,
                   original_residual_cross_sector_history_payment='OPEN')),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
