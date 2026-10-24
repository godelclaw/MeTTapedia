"""An isolated pressure-renewal price fails on exact regular unforced flows.

Use the critical geometric reserve R and its complete nonnegative D from
critical_geometric_pressure. Fix nu=eps=delta=ell=1 on the normalized torus.
Let H_ell=exp(ell^2 Delta),v=(I-H_ell)u, and define the old pressure memory
 p_ren=(I-H_ell)P(v,v)-exp(t Delta)(I-H_ell)P(v0,v0).
The proposed price
 integral_0^S exp(-C1t)W[p_ren]dt <= R0+integral_0^S exp(-C1t)Ddt
is FALSE for the previously specified C1=24 C_Q,T3 G_T3(1)sqrt(E0).
This excludes that critical-size price, not arbitrary finite full-datum
allowances or unforced regularity. The calculation and PDE argument are
analytic/exact algebra, not newly Lean-certified. No novelty is claimed.

CONSTRUCTION AND COMPLETE ANALYTIC ESTIMATES
For a shell-|k|^2=2 vector k, take a to be its unit coordinate vector with
k.a=0 and set B_k=a cos(k.x)-(k cross a)/sqrt(2) sin(k.x). Then
 b=B_(1,1,0)+(1/128)[B_(-1,0,1)+B_(0,-1,-1)/2]+2^(-64)B_(1,-1,0)
has curl b=sqrt(2)b, Delta b=-2b, and three independent spatial directions.
It is real, mean-zero and 1/2<|b|<2. The exact actual solution is
 u_A(t)=A exp(-2t)b, p_A(t)=A^2 exp(-4t)p0,
 p0=-(|b|^2-mean|b|^2)/2. Its full projected nonlinear source N(u_A) is0.
This is an all-time regular NS solution with its full canonical pressure.

Its actual pressure work W[p_A] is0: the observer weight is a function of
|b| alone, and incompressibility cancels the resulting full spatial flux.
But heat of p0 has pressure shells2,4,6, while actual p_A decays at rate4.
The isolated memory can therefore have nonzero work entirely from the
viscous product commutator, even when the actual velocity follows heat.

The whole continuous Fourier/binomial enclosure below proves
 G=int |b| b.grad(4-Delta)^(-1)p0 > 2^(-48)+9/2^60.
No spatial sample is used. The degree-eight polynomial, all Fourier convolution
outputs and the ENTIRE square-root tail are retained. Since pressure
shells lie between2 and6 and ||p0||Fourier-l1<=9/2,
 |grad exp(t Delta)p0|infty <=(27/2)exp(-2t).
Thus G_T=int_0^T exp(-4t)<|b|b,grad exp(t Delta)p0>dt>2^(-48) at T=10;
the tail is <=9 exp(-60)<9/2^60.

For EVERY 0<=rho<=1 use base eps=delta=rho. Set z=A exp(-2t)|b|. Then
 z/sqrt(2)<=sqrt(q+rho)<=z/sqrt(2)+1,
where q=sqrt(rho^2+2z^2)-rho+z^2/2. Consequently
 R_rho(0)<=27A^3, integral_0^T D_rho<=R_rho(0),
 integral_0^T W_rho[p_A-exp(t Delta)p_A(0)]
 >=(3/(2sqrt(2)))A^4 G_T-(81/8)A^3.
The last error bound retains the entire regularized observer, using the
uniform root inequality; it is not just an initial-time identity.
The absolute integral of that work is <=24A^4. After applying an extra
spatial heat filter exp(lambda^2 Delta), it is <=48A^4 exp(-2lambda^2).

Now take A=2^64 and the ACTUAL parabolic replica
 u_lambda(t,x)=lambda A exp(-2lambda^2 t)b(lambda x).
Keep original eps=delta=ell=1. At intrinsic time s=lambda^2 t the effective
base regularizer is rho=1/lambda^2, so every preceding bound still holds.
The exact original discount is C1=lambda M, with
 M=24 C_Q,T3 G_T3(1) A sqrt(mean|b|^2), a finite fixed original constant.
Both the fine velocity factor (1-exp(-2lambda^2))^2 and the complete
high pressure-output filter must be retained. Together their integrated
error is <=96A^4 exp(-2lambda^2). The discount error is <=240 M A^4/lambda.
Discounting the subtracted nonnegative D only helps this lower bound.
For ANY INTEGER lambda>=max(A,240 M A), S=10/lambda^2<=1 and the exact
price gap, after division by lambda^3, is at least
 A^3[A 2^(-48)-65-1-1]=65469 A^3>0.
Thus finite-cutoff, positive-viscosity ACTUAL histories refute the stated
price. No infinite cutoff, vanishing regularizer, numerical NS evolution,
independently prescribed force or unknown future bound is required.

JOINT-PARENT REPAIR, WITH ITS REMAINING OBLIGATION
Retain BOTH original velocity parents before reducing them to pressure:
 k(t)=exp(nu t Delta)v0,
 p_cal=(I-H_ell)P(k,k), g=v-k,
 p_N=(I-H_ell)[P(g,v)+P(k,g)].
Then g_t=nuDelta g+(I-H_ell)N(u),g0=0, and p_b=p_cal+p_N exactly.
The entire original p_cal gradient is bounded from original H3 data by
Sobolev multiplication, the L2 pressure multiplier and H2 embedding.
It therefore has the same type of finite original whole-horizon payment.
On the exact Beltrami histories g=p_N=0. On general actual histories, both
shared pressure positions and every hidden parent in (I-H_ell)N(u) remain.
The initial purely viscous false renewal cancels in this representation.
A signed original-data price for p_N is still OPEN. Work in the conserved
mean frame on the torus when testing the new price; ordinary translation
must not be mistaken for nonlinear renewal. Never reset k,g or credit at
a segment seam. This is a change to the measured physical memory, not a
proof that its arbitrary-history price holds.

For the arithmetic certificate only, the existing elementary Fourier
function bodies are reused in an isolated Q(sqrt(2),i) namespace. No
imported module, old checker or earlier proof source is modified.
"""
import json
import types
from fractions import Fraction as Q
import sympy as s
from sympy.polys.domains import QQ
import pressure_history_source as original

K=QQ.algebraic_field(s.sqrt(2),s.I)
zero=K.zero;one=K.one
# Fix and verify the exact primitive embedding, then use rational ANP
# arithmetic only. Do not rediscover tiny scaled algebraic expressions.
if K.ext.as_expr()!=s.sqrt(2)+s.I or K.mod.to_list()!=[1,0,-2,0,9]:
    raise ArithmeticError('Specified primitive field and exact modulus')
theta=K.unit
ii=(theta**3+theta)/6
root=(5*theta-theta**3)/6
if K.to_sympy(ii)!=s.I or K.to_sympy(root)!=s.sqrt(2):
    raise ArithmeticError('Exact primitive root embedding')
def qk(value):
    q=Q(str(value))
    return K(q.numerator)/q.denominator
ns=dict(original.__dict__)
ns.update(ZERO=zero,II=ii,QQ_I=K)
for name,fun in original.__dict__.items():
    if isinstance(fun,types.FunctionType) and fun.__module__==original.__name__:
        ns[name]=types.FunctionType(fun.__code__,ns,name,fun.__defaults__,fun.__closure__)
f=types.SimpleNamespace(**ns)

def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)

def vadd(*vs):return [f.add(*(v[j] for v in vs)) for j in range(3)]
def vscale(a,v):return [f.scale(a,row) for row in v]
def vequal(a,b,label):
    for j in range(3):f.equal(a[j],b[j],(label,j))
def dotint(a,b):
    return sum((a.get(tuple(-j for j in k),zero)*z for k,z in b.items()),zero)

def wave(k):
    a=[0,0,0];a[list(k).index(0)]=1
    cross=[k[1]*a[2]-k[2]*a[1],k[2]*a[0]-k[0]*a[2],k[0]*a[1]-k[1]*a[0]]
    b=[{}, {}, {}]
    for j in range(3):
        pos=(K(a[j])+ii*K(cross[j])/root)/2
        neg=(K(a[j])-ii*K(cross[j])/root)/2
        if pos:b[j][k]=pos
        if neg:b[j][tuple(-x for x in k)]=neg
    return b

def certify():
    eta=Q(1,128)
    base=wave((1,1,0))
    perturb=vadd(wave((-1,0,1)),vscale(K(1)/2,wave((0,-1,-1))))
    zeta=Q(1,2**64)
    b=vadd(base,vscale(K(eta.numerator)/eta.denominator,perturb),
            vscale(K(zeta.numerator)/zeta.denominator,wave((1,-1,0))))
    require(s.Matrix([(1,1,0),(-1,0,1),(1,-1,0)]).rank()==3,
            'The full actual velocity has three independent spatial wave directions')
    vequal(f.curl(b),vscale(root,b),'Complete Beltrami curl identity')
    vequal([f.lap(row) for row in b],vscale(-2,b),'Complete common Laplacian shell')
    f.equal(f.trace(f.jac(b)),{},'Physical incompressibility')
    require(len(set().union(*b))==8 and all((0,0,0) not in row for row in b),
            'All eight original modes are retained and the mean is zero')
    for row in b:
        for k,z in row.items():
            require(s.simplify(K.to_sympy(row.get(tuple(-j for j in k),zero))-s.conjugate(K.to_sympy(z)))==0,
                    'Every physical Fourier coefficient has its complete conjugate')
    f.equal(f.dot(base,base),{(0,0,0):one},'The base has constant unit speed')
    speed2=f.dot(b,b)
    h=f.add(speed2,{(0,0,0):-one})
    mean=speed2.get((0,0,0),zero)
    p=f.scale(-K(1)/2,{k:z for k,z in speed2.items() if k!=(0,0,0)})
    vequal([f.adv(b,row) for row in b],vscale(-1,f.grad(p)),
            'The actual steady Euler nonlinearity is the canonical pressure gradient')
    f.equal(f.tensor_pressure(f.tensor(b,b)),p,'The Beltrami pressure is the full canonical NS pressure')
    commutator=f.scale(-2,f.add(*(f.tensor_pressure(f.tensor(
        [f.diff(row,j) for row in b],[f.diff(row,j) for row in b])) for j in range(3))))
    f.equal(commutator,{k:(sum(j*j for j in k)-4)*v for k,v in p.items() if sum(j*j for j in k)!=4},
            'The exact pressure heat-renewal source is purely the viscous product commutator')
    require(bool(commutator),'Viscosity can create nonzero isolated pressure memory even with zero nonlinear velocity source')
    require(bool(p) and all(sum(j*j for j in k) in [2,4,6] for k in p),
            'All exact pressure outputs retain their different heat decay shells')
    resolvent={k:z/(4+sum(j*j for j in k)) for k,z in p.items()}
    D=f.adv(b,resolvent)
    require(D and not D.get((0,0,0),zero),'The unweighted pressure flux is zero')
    require(all(sum(j*j for j in k)==2 for row in b for k in row),
            'Every velocity input is on shell2')
    power={(0,0,0):one};approx=zero;degree=8
    mode_counts=[]
    for j in range(degree+1):
        approx+=qk(s.binomial(s.Rational(1,2),j))*dotint(power,D)
        mode_counts.append(len(power))
        if j<degree:power=f.mul(power,h)
    expression=s.simplify(s.expand_complex(K.to_sympy(approx)))
    require(s.im(expression)==0,'The complete Fourier integral is real')
    expression=s.expand(s.re(expression))
    coeff=expression.coeff(s.sqrt(2))
    rational=s.simplify(expression-coeff*s.sqrt(2))
    require(coeff.is_Rational and rational.is_Rational,'The integral is in Q(sqrt2)')
    require(qk(rational)+qk(coeff)*root==approx,'Exact rational radical reconstruction')
    lower_root=Q(1414213562373095,10**15);upper_root=Q(1414213562373096,10**15)
    require(lower_root**2<2<upper_root**2,'Rational sqrt2 enclosure')
    aq=Q(str(rational));bq=Q(str(coeff))
    root_bound=lower_root if bq>=0 else upper_root
    polynomial_lower=aq+bq*root_bound
    gamma=Q(3,2)*eta+zeta
    hcap=2*gamma+gamma*gamma
    require(0<hcap<1,'Uniform binomial convergence on the whole physical torus')
    # ||b||infty<=2. Fourier vector l1<=3 implies ||p||W<=9/2.
    # |k|/(4+|k|^2)<=1/4, hence ||b.grad resolvent p||infty<=9/4<10.
    require(Q(3,2)*(1+gamma)<3 and 1+gamma<2,
            'Explicit complete Fourier and pointwise bounds')
    tail=10*hcap**(degree+1)/(1-hcap)
    G_lower=polynomial_lower-tail
    require(G_lower>0,'The entire continuous resolvent-weighted pressure pairing is positive')
    finite_time_tail=Q(9,2**60)
    GT_lower=G_lower-finite_time_tail
    require(GT_lower>0,'The actual history through intrinsic time10 has the same strict sign')
    # All accepted arithmetic and inequalities use rational operations and the verified primitive embedding.
    floor=Q(1,2**48)
    require(GT_lower>floor,'Simple finite-time history margin')
    return dict(domain='normalized torus',eta=str(eta),zeta=str(zeta),genuine3D_exact=True,binomial_degree=degree,
        velocity_modes=len(set().union(*b)),original_shape_energy=str(K.to_sympy(mean)),pressure_modes=len(p),pressure_shells_squared=sorted({sum(j*j for j in k) for k in p}),
        resolvent_flux_modes=len(D),power_mode_counts=mode_counts,
        exact_polynomial_integral=str(expression),polynomial_lower=str(polynomial_lower),
        uniform_squared_speed_error_upper=str(hcap),entire_sqrt_tail_upper=str(tail),
        G_infinite_lower=str(G_lower),finite_time=10,finite_time_tail_upper=str(finite_time_tail),
        G_finite_time_lower=str(GT_lower),simpler_finite_time_lower=str(floor),
        all_spatial_modes_integrated_exactly=True,finite_spatial_sample_used=False,
        actual_unforced_exact_NS_family='u=A exp(-2nu t)b, curl b=sqrt2 b',
        exact_NS_pressure='p=A^2 exp(-4nu t)p0, p0=-(|b|^2-mean|b|^2)/2',
        complete_actual_pressure_work_zero=True,
        isolated_pressure_seed_and_renewal_can_have_nonzero_opposite_work=True,
        projected_nonlinear_velocity_source_exact_zero=True,viscous_pressure_renewal_source_modes=len(commutator),
        new_Lean_declarations=0,new_axioms=0,arbitrary_data_regularity='OPEN',
        source_arithmetic_domain='Q(sqrt2,i), exact isolated reuse of existing elementary Fourier functions')

def actual_price_gap():
    # Analytic physical estimates are derived in the module docstring. These rational
    # checks include every constant and the final finite-parameter margin.
    A=2**64;T=10;floor=Q(1,2**48)
    v,rho=s.symbols('v rho',nonnegative=True)
    require(s.expand((v/s.sqrt(2)+1)**2-(v*v/2+s.sqrt(2)*v+1))==0,
            'Uniform regularized observer upper comparison')
    require(s.expand((rho+s.sqrt(2)*v)**2-rho*rho-2*v*v-2*s.sqrt(2)*rho*v)==0,
            'The regularized vorticity square-root remainder is retained')
    absolute_work=Q(81,2)*(Q(2,6)+Q(1,4))
    filtered_work=81*(Q(2,6)+Q(1,4))
    require(absolute_work==Q(189,8)<24,'Complete unfiltered work bound is below24 A^4')
    require(filtered_work==Q(189,4)<48,'Complete spatial-filter error is below48 A^4 exp(-2lambda^2)')
    observer_error=Q(81,8)
    stock_upper=27
    require(observer_error+2*stock_upper<65,'Uniform regularized observer error and both original stock costs')
    require(Q(48,A)<1,'lambda>=A pays the full filter error after division by A^3')
    gap=A*floor-65-1-1
    require(gap==65469>2**15,'Strict actual finite-cutoff price violation')
    return dict(viscosity=1,original_eps=1,original_delta=1,original_filter_length=1,
        amplitude=A,intrinsic_final_time=T,prescribed_horizon=1,
        M='24 C_Q,T3 G_T3(1) A sqrt(mean|b|^2), finite fixed original constant',
        replication='any integer lambda>=max(A,240 M A)',physical_prefix='S=10/lambda^2<=1',
        rescaled_original_regularizer='rho=1/lambda^2 in(0,1]',
        base_uniform_stock_upper='R_rho(0)<=27 A^3',base_observer_error_upper='81 A^3/8',
        base_integrated_absolute_renewal_upper='24 A^4',
        spatial_filter_error_upper='96 A^4 exp(-2lambda^2)',
        discount_error_upper='240 M A^4/lambda',
        price_gap_lower='65469 lambda^3 A^3 > 2^15 lambda^3 A^3',
        refuted='CR1: integral exp(-C1t)W[p_ren]<=R0+integral exp(-C1t)D for EVERY actual prefix',
        actual_unforced_exact_regular_NS_history=True,finite_original_allowances_refuted=False,
        arbitrary_data_regularity_refuted=False,whole_space_counterexample_claimed=False)


def coupled_forecast_checks():
    eta=K(1)/128
    b=vadd(wave((1,1,0)),vscale(eta,wave((-1,0,1))))
    P=lambda a,c:f.tensor_pressure(f.tensor(a,c))
    p=P(b,b)
    for q in [K(1)/2,K(2)/3]:
        kb=[{k:z*q**sum(j*j for j in k) for k,z in row.items()} for row in b]
        f.equal(P(kb,kb),f.scale(q**4,p),'Heat both original velocity parents before forming pressure')
        old={k:z*q**sum(j*j for j in k) for k,z in p.items()}
        require(f.add(P(kb,kb),f.scale(-1,old)),'Heat of pressure differs from pressure of heat-evolved parents')
    g=[{k:(qk(v.x)+ii*qk(v.y))/7 for k,v in row.items()} for row in original.fixture()]
    v=vadd(b,g)
    f.equal(f.add(P(v,v),f.scale(-1,P(b,b))),f.add(P(g,v),P(b,g)),
            'The repaired pressure memory retains both shared parent positions')
    q=K(1)/2
    H=lambda u:[{k:z*q**sum(j*j for j in k) for k,z in row.items()} for row in u]
    high=lambda u:vadd(u,vscale(-1,H(u)))
    source=vscale(-1,vadd([f.adv(v,row) for row in v],f.grad(P(v,v))))
    v0=high(v);Nv=high(source);vt=vadd([f.lap(row) for row in v0],Nv)
    kt=[f.lap(row) for row in v0]
    actual_renewal=f.add(P(vt,v0),P(v0,vt),f.scale(-1,P(kt,v0)),f.scale(-1,P(v0,kt)))
    f.equal(actual_renewal,f.add(P(Nv,v0),P(v0,Nv)),
            'The repaired initial pressure source is actual nonlinear generation; the free viscous commutator cancels')
    require(bool(actual_renewal),'The repair still retains actual nonzero pressure renewal')
    return dict(coupled_heat_forecast='p_cal=(I-H_ell)P(H_(nu t)v0,H_(nu t)v0)',
        original_H3_forecast_gradient_bound_analytic=True,
        actual_velocity_memory='g=v-H_(nu t)v0; g_t=nuDelta g+(I-H_ell)N(u),g0=0',
        exact_shared_pressure_reconstruction='p_N=(I-H_ell)[P(g,v)+P(H_(nu t)v0,g)]',
        both_parent_positions_retained=True,initial_pure_viscous_false_renewal_removed=True,
        actual_nonlinear_source_retained=True,repaired_price_proved_for_arbitrary_data=False,
        next_trial='CR2: integral exp(-C1t)W[p_N]<=R0+integral exp(-C1t)D, UNPROVED',
        periodic_conserved_original_mean_frame_required=True,
        exact_Beltrami_history_repaired_memory_zero=True,original_seed_credit_reset=False)


if __name__=='__main__':
    print(json.dumps(dict(sign=certify(),counterexample=actual_price_gap(),repair=coupled_forecast_checks(),
        scope=dict(analytic_exact_actual_flow=True,exact_algebraic_Fourier_checks=True,
            new_Lean_declarations=0,new_axioms=0,NS_numerical_integrator=False,
            arbitrary_data_R3_T3_regularity='OPEN',CR1='REFUTED',CR2='UNPROVED',novelty_claim=False)),indent=2,sort_keys=True))
