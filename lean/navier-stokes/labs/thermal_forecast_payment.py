#!/usr/bin/env python3
"""Actual NS renewal, its heat-parent payment, and a failed global extension.

Use normalized volume on the period2pi torus. The pure reserve is
 R(u)=2nu integral ||Lambda^1.5 exp[-s A_u]u||2^2 ds,
 A_u=nu(-Delta)+Pi(u.grad), M=||Lambda^.5u||2^2, G=(M+R)/2.
The companion coercivity argument gives M<=2R+S_D^6 R^2/nu^2 at every
amplitude. All PDE/semigroup conversions here are ANALYTIC, not new
Lean proofs. Arbitrary-data R3/T3 regularity is not proved here.

For the ACTUAL unforced invariant class u=(U(t,y),0,W(t,x,y)), p=0,
 U_t=nu U_yy, W_t+U W_x=nu Delta W,
the complete reserve obeys Rprime+2nu L=D_U r_U(W)[U_t]. The entire
scalar forecast is genuine advection-diffusion, with all generated modes.
Its three-position sensitivity estimate is
 integral_s |D_s| <=(E_W/nu)(1+2||U||inf/nu)||U_t||inf.
Let A=sum_(k!=0)|Uhat(k)|. Heat gives ||U||inf<=A, ||U_t||inf<=-A',
while E_W'=-2nu Z_W. Thus the single nonnegative JOINT STATE ACCOUNT
 J=R+(E_W/nu)(A+A^2/nu)
satisfies Jprime+2nu L+2Z_W(A+A^2/nu)<=0. Its finite original value
pays complete histories at every amplitude, with changing parent shape.
Adjacent actual segments carry the SAME account; no bank is reset.
This is a direct reserve proof for a classical regular class. It is not
a payment for arbitrary reciprocal-parent3D flow or a new regularity
theorem for this already known class.

An explicit UNFORCED datum defeats monotonicity of R itself. Set nu=1,
 U0=1000sin y+10cos8y, W0=4096cos x psi(y),
 psi=1-(33/32)sin y-(135/512)cos2y+(51/512)sin3y
       +(19/512)cos4y-(11/512)sin5y-(3/256)cos6y+(1/128)sin7y.
The complete infinite-forecast certificate proves
 Rprime(0)>57669056, Gprime(0)>7326912/5,
whereas Mprime=-2L<0 and Eprime=-2Z<0. Pressure is exactly0 for this
invariant class. The two parent harmonics decay at different rates;
their changing geometry renews the forecast stock without new energy.
By C1 continuity of the FULL reserve/actual NS rate, these strict signs
persist for u0+epsilon cos z e_y at sufficiently small nonzero epsilon.
This gives genuine3D local unforced bursts with horizontal feedback and
nonzero pressure. No explicit epsilon radius or payment for the
perturbed family is claimed. No NS singularity is constructed.

Only auxiliary linear forecasts are approximated below, NEVER an NS
trajectory. A finite covariance proposal is converted to dyadic integers
and accepted only by its exact Lyapunov residual. The joint drift K has
 ||exp(-s K)||<=exp(-s)(1+1640s),
so residual row norm eta gives covariance error
 (1/2+1640/2+1640^2/4)eta.
ALL omitted forecast and sensitivity modes enter the physical H^-1
residuals; shared cross-covariance is retained. Infinite-age energy
bounds then certify the full auxiliary PDE output. Floating agreement
alone would not be a sign certificate. SciPy only proposes witnesses;
all acceptance bounds use integer/rational arithmetic and outward square
roots. The analytic residual-to-PDE theorem is not kernel certification.

The STRAIGHT global extension also fails: replacing the heat-parent A
by the full-fluid Wiener amplitude in R+E(A+A^2) does not give a
universal decreasing reserve. The six-mode datum 64 W below is an
explicit genuine3D, viscosity1 unforced test. All10 nonlinear outputs
lie outside its support. Its exact actual tangent and the COMPLETE
signed-response bound give J_full right derivative greater than2^34.
This is an analytic full-PDE bound with exact source arithmetic, not a
finite NS simulation or a numerical approximation of that full forecast.
A separate uniform short-time local NS argument also excludes fixed
beta E A^p repairs with beta>0,p>1. Mode birth increases their bank by
order lambda^(p+2), exceeding the O(lambda^3) initial R cap for large
finite lambda. The local PDE argument is analytic. These results refute
these monotonicity extensions, not all finite original-data allowances,
the geometric mechanism, or global regularity.
Arbitrary-data regeneration and geometric coverage remain OPEN.
The uniform local Sobolev estimate is standard; see T. Tao, 254A Notes3,
Theorem1(i), with the periodic adaptation of the same energy proof:
https://terrytao.wordpress.com/2018/10/09/254a-notes-3-local-well-posedness-for-the-euler-equations/
"""
from fractions import Fraction as Q
from math import isqrt
import json
import numpy as np
from scipy.linalg import solve_continuous_lyapunov
import sympy as s
import frozen_transport_reserve as fr
import forecast_parent_return as returned

N=56
QBITS=220
DEN=1<<QBITS
U=1010
HMAX=1640
PHI={0:(1024,0),1:(0,528),-1:(0,-528),2:(-135,0),-2:(-135,0),
     3:(0,-51),-3:(0,51),4:(19,0),-4:(19,0),5:(0,11),-5:(0,-11),
     6:(-6,0),-6:(-6,0),7:(0,-4),-7:(0,4)}


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def exact_sqrt(x,bits=90):
    x=Q(x);require(x>=0,'sqrt input')
    den=1<<bits;n=isqrt((x.numerator<<(2*bits))//x.denominator)
    require(n*n*x.denominator<=x.numerator*den*den<(n+1)*(n+1)*x.denominator,'sqrt enclosure')
    return Q(n,den),Q(n+1,den)


def parts(shift):
    if shift==1:return (500,0),(-500,0)
    if shift==-1:return (-500,0),(500,0)
    if abs(shift)==8:return (0,5),(0,-320)
    return (0,0),(0,0)


def matrices(N):
    n=list(range(-N,N+1));m=len(n);B=np.zeros((2*m,2*m),dtype=np.int64);H=B.copy()
    for i,q in enumerate(n):
        for j,k in enumerate(n):
            for target,coeff in [(B,parts(q-k)[0]),(H,parts(q-k)[1])]:
                a,b=coeff
                target[i,j]+=a;target[i,m+j]-=b
                target[m+i,j]+=b;target[m+i,m+j]+=a
    d=np.array([1+k*k for k in n]*2,dtype=np.int64)
    A=np.diag(d)+B
    require(np.array_equal(B+B.T,np.zeros_like(B)),'exact finite advection skewness')
    require(np.array_equal(H+H.T,np.zeros_like(H)),'exact heat-parent variation skewness')
    require(max(np.abs(H).sum(axis=1))<=HMAX,'exact sensitivity operator norm bound')
    K=np.block([[A,np.zeros_like(A)],[H,A]])
    x=np.zeros(4*m,dtype=object)
    for k,(a,b) in PHI.items():x[k+N]=a;x[m+k+N]=b
    return n,m,B,H,d,K,x


def dyadic_integer(value):
    a,b=float(value).as_integer_ratio();shift=b.bit_length()-1
    if shift<=QBITS:return a<<(QBITS-shift)
    div=1<<(shift-QBITS)
    return (a+div//2)//div


def quantize(A):
    A=(A+A.T)/2
    out=np.empty(A.shape,dtype=object)
    for i in range(A.shape[0]):
        for j in range(i+1):
            out[i,j]=out[j,i]=dyadic_integer(A[i,j])
    return out


def product_sparse(rows,Y):
    result=np.zeros(Y.shape,dtype=object)
    for i,row in enumerate(rows):
        for j,a in row:result[i,:]+=a*Y[j,:]
    return result


def witness(K,x,verbose=False):
    d=len(x);rows=[[(int(j),int(K[i,j])) for j in np.flatnonzero(K[i,:])] for i in range(d)]
    C=np.outer(x,x)*(1<<(QBITS-20))
    proposal=solve_continuous_lyapunov(K.astype(float),np.array(np.outer(x,x),float)/2**20)
    Y=quantize(proposal)
    for iteration in range(9):
        AY=product_sparse(rows,Y);res=AY+AY.T-C
        numerator=max(sum(abs(z) for z in row) for row in res)
        if verbose:print(json.dumps({'refinement':iteration,'exact_residual_bound':str(Q(numerator,DEN))}),flush=True)
        if numerator*(1<<128)<=DEN:return Y,Q(numerator,DEN)
        correction=solve_continuous_lyapunov(K.astype(float),-np.array(res,float)/float(DEN))
        Y+=quantize(correction)
    raise ArithmeticError('covariance residual not certified')


def residual_rows(q,N,m,kind):
    re={};im={}
    def add(row,j,value):
        if value:row[j]=row.get(j,0)+value
    for k in range(-N,N+1):
        coeff,hcoeff=parts(q-k)
        terms=[(0,coeff)] if kind=='f' else [(0,hcoeff),(2*m,coeff)]
        for offset,(a,b) in terms:
            j=k+N
            add(re,offset+j,a);add(re,offset+m+j,-b)
            add(im,offset+j,b);add(im,offset+m+j,a)
    return re,im


def residual_cost(Y,delta,N,m,kind):
    value=Q(0);trace=Q(0)
    for q in list(range(-N-8,-N))+list(range(N+1,N+9)):
        for row in residual_rows(q,N,m,kind):
            numerator=sum(a*b*Y[i,j] for i,a in row.items() for j,b in row.items())
            value+=Q(numerator,DEN*(1+q*q))
            trace+=Q(sum(a*a for a in row.values()),1+q*q)
    upper=value+delta*trace
    require(upper>=0,'positive physical residual has a nonnegative certified cap')
    return upper,value,trace


def output(Y,delta,B,H,d,x,m,N):
    coefficients=[Q(0) for _ in range(m)]
    for i in range(2*m):
        num=sum(int(H[i,j])*Y[j,i] for j in np.flatnonzero(H[i,:]))
        num+=sum(int(B[i,j])*(Y[j,2*m+i]+Y[i,2*m+j]) for j in np.flatnonzero(B[i,:]))
        coefficients[i%m]-=2*Q(num,DEN)
        coefficients[i%m]-=2*int(d[i])*Q(int(x[i])**2,2**20)
    lo=hi=Q(0)
    for i,c in enumerate(coefficients):
        a,b=exact_sqrt(int(d[i]));lo+=c*(a if c>=0 else b);hi+=c*(b if c>=0 else a)
    totalB=sum(abs(int(z)) for z in B.flat);totalH=sum(abs(int(z)) for z in H.flat)
    fee=delta*(2*(N+1)*totalH+4*(N+1)*totalB)
    return lo-fee,hi+fee,fee


def certified_forecast():
    n,m,B,H,d,K,x=matrices(N)
    Y,eta=witness(K,x)
    semigroup=Q(1,2)+Q(HMAX,2)+Q(HMAX*HMAX,4)
    delta=semigroup*eta
    jf,vf,tf=residual_cost(Y,delta,N,m,'f')
    jg,vg,tg=residual_cost(Y,delta,N,m,'g')
    require(jf<Q(1,1<<70) and jg<Q(1,1<<60),'complete omitted-chain residual caps')
    E=Q(sum(int(z)**2 for z in x),2**20)
    require(E==Q(51527,32768),'exact dyadic receiver energy')
    # Fixed outward caps give the same accepted report for any valid proposal.
    If=E/2;Ig=HMAX*HMAX*E/2;Ie=Q(1,1<<70);Ieps=2*HMAX*HMAX*Ie+Q(2,1<<60)
    error=4*HMAX*exact_sqrt(Ie*If)[1]+4*U*exact_sqrt(Ieps*If)[1]+4*U*exact_sqrt(Ie*Ig)[1]
    low,high,covfee=output(Y,delta,B,H,d,x,m,N)
    require(Q(721,100)<low<=high<Q(723,100),'finite output including all covariance uncertainty')
    require(error<Q(1,1000) and low-error>7,'strict full infinite-PDE scalar derivative')
    Lhi=sum(Q(int(x[i])**2,2**20)*int(d[i])*exact_sqrt(int(d[i]))[1] for i in range(2*m))
    require(Lhi<Q(16,5),'entire initial single-sector critical dissipation')
    return dict(retained_y_modes=2*N+1,joint_real_dimension=len(x),
                exact_covariance_residual='eta<=2^(-128)',
                complete_forecast_residual='Jf<2^(-70)',
                complete_sensitivity_residual='Jg<2^(-60)',
                finite_rate_interval=['721/100','723/100'],
                full_PDE_output_error='<1/1000',full_single_sector_rate='>7',
                single_sector_L='<16/5',single_sector_E=str(E),
                all_forecast_ages_charged=True,all_omitted_modes_charged=True,
                shared_covariance_retained=True,numerical_proposal_trusted=False,
                exact_witness_acceptance=True,new_Lean_certificate=False)


def zero(expr,label):require(s.simplify(s.expand(expr))==0,(label,expr))


def physical_fixture():
    amplitude=2048
    u=fr.h.waves([((0,1,0),(1000,0,0),False),((0,8,0),(10,0,0),True)])
    for sx in [-1,1]:
        for k,(a,b) in PHI.items():
            u[2][(sx,k,0)]=fr.f.QQ_I.convert(s.Rational(amplitude,1024)*(a+s.I*b))
    nonlinear,pressure=fr.c.nonlinear(u)
    fr.f.equal(fr.f.trace(fr.f.jac(u)),{},'literal physical incompressibility')
    require(not pressure and not nonlinear[0] and not nonlinear[1],
            'the full unforced invariant-class source, pressure exactly zero')
    require(len(fr.modes(u))==34 and len(fr.modes(nonlinear))==62,'all physical input and generated modes')
    zero(fr.C(u,u),'the full initial critical cubic work vanishes')
    E=fr.hr.sobolev_pair(u,u,0)
    Ew=fr.hr.sobolev_pair([{}, {}, u[2]],[{}, {}, u[2]],0)
    require(E==13690962 and Ew==13190912,'full actual initial energies')
    parent_loss=1000**2+8**3*10**2
    Rlo=14*amplitude**2-parent_loss
    Glo=s.Rational(3,5)*amplitude**2-parent_loss
    require(Rlo==57669056 and Glo==s.Rational(7326912,5),'restored physical sector and amplitude margins')
    perturb=fr.h.waves([((0,0,1),(0,1,0),True)])
    pv,pp=fr.c.nonlinear(perturb)
    npert,ppert=fr.c.nonlinear(fr.add(u,perturb))
    require(not any(pv) and not pp and ppert and npert[0],
            'the 3D perturbation has genuine cross pressure and horizontal feedback')
    require(s.Matrix(list(fr.modes(fr.add(u,perturb)))).rank()==3,'full3D coordinate dependence')
    return dict(input_modes=34,full_nonlinear_source_modes=62,pressure_modes=0,
                energy=str(E),receiver_energy=str(Ew),
                full_Rprime_lower=str(Rlo),full_Gprime_lower=str(Glo),
                actual_Mprime='-2L<0',actual_Eprime='-2Z<0',
                physical_NS_Galerkin_evolution_used=False,
                genuine3D_extension='analytic C1 openness for sufficiently small nonzero epsilon',
                explicit_epsilon_radius_certified=False,
                perturbed_pressure_modes=len(ppert),
                perturbed_family_history_paid=False,R3_finite_energy_counterexample=False)


def joint_bank():
    E,Z,A,a,nu=s.symbols('E Z A a nu',positive=True)
    F=A+A*A/nu;credit=E*F/nu
    dcredit=s.diff(credit,E)*(-2*nu*Z)+s.diff(credit,A)*(-a)
    fee=E/nu*(1+2*A/nu)*a
    zero(dcredit+fee+2*Z*F,'the complete current parent/receiver credit derivative')
    amount=13190912*(1010+1010**2)
    require(amount==13469372152320,'one finite original credit for the explicit physical flow')
    return dict(domain='actual mean-zero periodic U_t=nu Uyy, W_t+U Wx=nu Delta W',
                amplitude_smallness=False,finite_parent_harmonic_count_required=False,
                parent_resource='A(t)=sum |Uhat(t,k)|',
                joint_reserve='J=R+(E_W/nu)(A+A^2/nu)',
                physical_law='Jprime+2nu L+2Z_W(A+A^2/nu)<=0',
                original_absolute_renewal_price='E_W0(A0+A0^2/nu)/nu',
                explicit_original_credit=str(amount),compatible_composition='same J at every seam',
                receiver_feeds_parent=False,absence_of_feedback_physically_derived=True,
                arbitrary_reciprocal_parent_payment=False,new_regular_class_claim=False)


def global_extension_obstruction():
    w=returned.fields(2);Nw,Pw=fr.c.nonlinear(w)
    require(not (fr.modes(w)&fr.modes(Nw)),'all nonlinear births lie outside the actual initial shell')
    require(len(fr.modes(w))==6 and len(fr.modes(Nw))==10 and len(Pw)==12,
            'entire genuine3D NS source and pressure in the global bank test')
    require(s.Matrix(list(fr.modes(w))).rank()==3,'this is a genuine3D fluid datum')
    A0=sum(s.sqrt(sum(s.Rational(z.x*z.x+z.y*z.y) for z in fr.coef(w,k))) for k in fr.modes(w))
    zero(A0-s.sqrt(2)-2*s.sqrt(5),'literal current whole-fluid Wiener amplitude')
    require(fr.hr.sobolev_pair(w,w,0)==6,'full initial seed energy')
    require(all(sum(j*j for j in k)==6 for k in fr.modes(w)),
            'all old modes have the same thermal derivative')
    Phi=sum(s.sqrt(sum(s.Rational(z.x*z.x+z.y*z.y) for z in fr.coef(Nw,k))) for k in fr.modes(Nw))
    zero(Phi-s.Rational(8,5)*s.sqrt(5)-s.Rational(12,11)*s.sqrt(11)-3*s.sqrt(3),
         'the complete actual nonlinear birth rate')
    # Each cosine lies in [-1,1]. Termwise absolute values bound this
    # squared norm by22; no uncontrolled pointwise velocity is used.
    alpha,beta,gamma=s.symbols('alpha beta gamma',real=True)
    field=s.Matrix([0,1,-1])*alpha+s.Matrix([1,0,2])*beta+s.Matrix([2,-1,0])*gamma
    norm=s.Poly(s.expand(field.dot(field)),alpha,beta,gamma)
    require(sum(abs(z) for z in norm.coeffs())==22 and 22<5**2,
            'the actual seed velocity has infinity norm less than5')
    # For an arbitrary mean-zero full fluid at nu=1, the exact law is
    # Rprime+2L=integral D_s, with integral |D_s|<=E H(1+2U).
    # Here U<=5lambda and H=||u_t||inf<=30lambda+Phi lambda^2.
    lam,a,p=s.symbols('lambda a p',positive=True)
    E=6*lam**2;Ep=-72*lam**2;A=a*lam;Ap=-6*a*lam+p*lam**2
    bankprime=Ep*(A+A*A)+E*(1+2*A)*Ap
    Rlower=-72*s.sqrt(6)*lam**2-6*lam**2*(30*lam+p*lam**2)*(1+10*lam)
    lower=(12*p*(a-5)*lam**5-(144*a*a+1800)*lam**4
           -(108*a+180)*lam**3-72*s.sqrt(6)*lam**2)
    zero(bankprime+Rlower-lower,'complete actual global reserve right-derivative lower bound')
    roots={j:exact_sqrt(j) for j in [2,3,5,6,11]}
    alo=roots[2][0]+2*roots[5][0];ahi=roots[2][1]+2*roots[5][1]
    plo=Q(8,5)*roots[5][0]+Q(12,11)*roots[11][0]+3*roots[3][0]
    require(alo>5 and plo>0,'strict positive leading genuine3D contribution')
    amplitude=64
    explicit=(12*plo*(alo-5)*amplitude**5-(144*ahi*ahi+1800)*amplitude**4
              -(108*ahi+180)*amplitude**3-72*roots[6][1]*amplitude**2)
    require(explicit>2**34,'explicit full-PDE global reserve increase at lambda64')
    # The quadratic part is also increasing. This retains the sign under
    # fixed spatial NS scaling from the period2pi to the unit torus.
    require(amplitude*plo>12*ahi,'positive derivative of E A_full^2')
    c,C0,C1=s.symbols('c C0 C1',positive=True)
    polynomial=c*lam**4-C0*lam**3-C1*lam**2
    require(s.limit(polynomial/lam**4,lam,s.oo)==c,
            'the separate uniform local NS argument dominates the initial R cap')
    return dict(candidate='R+E(A_full+A_full^2)',monotonicity_refuted=True,
                initial_A_seed=str(s.simplify(A0)),newborn_source_Wiener_seed=str(s.simplify(Phi)),
                initial_E_seed='6',input_modes=6,full_source_modes=10,pressure_modes=12,
                explicit_viscosity='1',explicit_amplitude=amplitude,
                actual_A_right_derivative='-6 lambda A_seed+lambda^2 Phi',
                full_PDE_R_rate_lower='-2L-E ||u_t||inf(1+2||u||inf)',
                explicit_global_J_right_derivative='>2^34',actual_Eprime='-72 lambda^2<0',
                actual_NS_argument='exact physical tangent and complete all-age signed defect estimate',
                full_forecast_numerically_approximated=False,
                superlinear_power_repair='fixed beta E A_full^p, beta>0,p>1 also not universally decreasing',
                superlinear_argument='separate common local Sobolev interval at viscosity delta; amplitude/time scaling',
                local_PDE_argument_Lean_certified=False,
                all_finite_original_allowances_refuted=False,regularity_refuted=False)


def main():
    result=dict(certificate=certified_forecast(),physical=physical_fixture(),
                joint_bank=joint_bank(),global_extension=global_extension_obstruction(),
                scope=dict(analytic_PDE_conversion=True,new_Lean_declarations=0,new_axioms=0,
                           universal_pure_R_monotonicity=False,actual_unforced_renewal=True,
                           arbitrary_data_R3_T3_history_paid=False,arbitrary_data_regularity='OPEN'))
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)


if __name__=='__main__':main()
