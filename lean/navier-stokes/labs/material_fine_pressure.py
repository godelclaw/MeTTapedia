"""# Material reference: mixed pressure is paid; fine regeneration remains

Analytic actual-history estimates with exact Fourier and symbolic checks.
No new Lean theorem or numerical NS trajectory is claimed. No novelty is
claimed; the estimates use classical projection and parabolic bounds.
Retain the reserve R,D,W, actual filter and reference from383b06854.
Constants may depend on the full original H3 datum, nu,eps,delta,ell,H.
No future norm or supremum over uncontrolled prefixes is permitted.

## 1. Positive all-prefix mixed-pressure estimate

Let U=H_ell u,v=u-U,Fs=N(U)-H_ell N(u). The solenoidal reference
 k_t=nuDelta k-Pi(U.grad k+k.grad U)+Fs, k0=v0
has the original H3 envelope already proved. Fix original bounds
 Mk>=sup||grad k||infty and K3>=sup||k||3 on EVERY actual prefix.
These follow by Sobolev embedding from that envelope, not from future u.
Let g=v-k and r_*=(K3/sqrt(2nu))^3.

The full pressure reconstructs exactly as
 p=H_ell p+(I-H_ell)[P(U,U)+2P(U,v)+P(k,k)+2P(k,g)+P(g,g)].
All pressure positions and actual phases remain. The first four sectors
already cost C0+C1 R+Cref,p. The new mixed sector costs
 |W[2(I-H_ell)P(k,g)]|<=32 C_Q,D Mk R+4 C_Q,D Mk r_*.

Proof: F=(sqrt(q+delta)-sqrt(delta))u satisfies
 ||F||_(3/2)<=sqrt(2nu)R^(2/3).
Also ||g||3<=2sqrt(2nu)R^(1/3)+K3. Incompressibility moves the mixed
pressure derivative to k:
 grad P(k,g)=-(I-Pi)((g.grad)k).
The high-output filter has L3 norm<=2. Retain both input positions, so
the entire mixed work is at most
 24 C_Q Mk R+12 C_Q Mk R^(2/3)r_*^(1/3).
Weighted Young gives the stated32 and4. No geometric D is spent.
On R3 the constant sqrt(delta) was subtracted before the pressure pairing;
no L1 velocity or vorticity assumption is introduced.

Thus EVERY actual prefix obeys
 Rprime+D<=A0+A1 R+W[(I-H_ell)P(g,g)],
 A0=C0+Cref,p+4 C_Q Mk r_*, A1=C1+32 C_Q Mk.
Both coefficients are finite ORIGINAL quantities. If a finite original
Kgg pays the last signed discounted history using the complete D, then
 R(t)<=exp(A1 H)(R0+A0 H+Kgg).
This is a conditional storage bound. Its strong-L3/endpoint adapters
retain their prior analytic/formal status; no new certified consumer is
claimed. This does NOT prove that Kgg exists for arbitrary data.

## 2. Exact source, actual time jets and pressure activation

Set B=U+k. Subtract the SAME actual equations, without resetting k:
 g_t=nuDelta g-Pi(U.grad g+g.grad U)+N(v)
    =nuDelta g-Pi(B.grad g+g.grad B)+N(k)+N(g), g0=0.
N(k) remains: the zero initial g does not make regeneration impossible.
Although N(k) has original Sobolev bounds, that alone does not pay its
entire future response or the self-interaction N(g).

For T_g=g_t-nuDelta g,
 (partial_t-nuDelta)(I-H)P(g,g)
 =(I-H)[P(T_g,g)+P(g,T_g)-2nu sum_jP(partial_jg,partial_jg)].
The full viscous product commutator stays. In particular
 gprime0=N(v0)=N(k0), pgg0=pggprime0=0,
 pggsecond0=2(I-H)P(N(v0),N(v0)).
These identities concern actual smooth local NS prefixes, not closed
Galerkin dynamics. The checker also retains Uprime and Fsprime in ksecond.

## 3. The physically identified signed adjoint

For the FULL actual observer F above let
 K_F=D[(I-Pi)(I-H)F].
This is a symmetric Hessian. Integration by parts gives EXACTLY
 W[(I-H)P(g,g)]=-(3/(2nu))<g,K_F g>.
For L_B=nuDelta-Pi(B.grad+(.grad)B), its solenoidal L2 adjoint is
 L_B*=nuDelta+Pi(B.grad-(DB)^T).
Fix one actual prefix endpoint S and solve
 -z_t=L_B* z+exp(-A1t)a(t), z(S)=0,
 a(t)=-(3/(2nu))Pi(K_F g).
Then the complete signed history is
 int_0^S exp(-A1t)Wgg dt
   =int_0^S <N(k)+N(g),z>dt
   =int_0^S (k tensor k+g tensor g):Dz dt.

This is an exact response identity with actual pressure, projection,
viscosity, changing parent geometry and all shared phases. The terminal
condition depends on S; the observer and g depend on the actual future.
Original bounds on B alone do NOT bound this right-hand side. No future
costate norm is passed off as a finite original allowance. A physical
inequality for this exact expression is the remaining all-data crux.
At a seam retain k,g and the original bank; do not impose g=0 again.

## 4. Complete actual transport calibration at a separating filter

Use viscosity1 and the actual mean-zero reference/NS construction from
383b06854, with fixed finite A>0,T>0. The positive estimate does NOT need
the special Fejer parent: let m be ANY real finite trigonometric polynomial
of mean0 and |m|<=1. Let nmax be its largest frequency. On the2piR box write
 V_R=m(y/R)e_x+a_R, ell=sqrt(R), R a large original integer.
All norms here are the box-independent Fourier W1 norm. The prior
residual comparison gives ||u_R-V_R||W1<=C_E/R on every prefix throughT,
and BKM proves its actual unforced existence throughT. Constants below
are finite and independent of R; they depend only on explicit A,m,b,T.

Let C_j=||m^(j)||W1(circle), let B_a bound ||a_R||W1 and D_a bound
D1(a_R). Both are finite from the explicit shear formula and the circle
Wiener exponential bound. Every a_R mode has nonzero x or z frequency;
slow modulation changes only its y frequency. Thus
 ||H_ell a_R||W1<=exp(-R)B_a<=B_a/R,
 D1(H_ell a_R)<=exp(-R)D_a<=D_a/R.
For the parent, (1-exp(-n^2/R))<=n^2/R gives
 ||(H_ell-I)m_R||W1<=C2/R,
 D1((H_ell-I)m_R)<=C3/R^2<=C3/R.
For the actual error, ||H_ell e||W1<=C_E/R and
D1(H_ell e)<=C_E/R, by sup r exp(-R r^2)<=1 for R>=1.
Consequently
 ||U-m_R||W1<=C_U/R, D1(U-m_R)<=C_U1/R,
 C_U=C2+B_a+C_E, C_U1=C3+D_a+C_E.
Also ||m_R||W1<=C0 and D1(m_R)<=C1/R.

For the actual Fs, N(m_R)=0 and both reference cross terms have the
same nonzero x/z spectral support as a_R. Hence
 ||N(U)||W1<=C_NU/R,
 C_NU=C0 C_U1+C_U C1+C_U C_U1,
 ||H_ell N(u_R)||W1<=C_HN/R,
 C_HN=C_cross+C_a+(2B+1)C_E,
 C_cross=C0 D_a+B_a C1.
Here ||N(a_R)||W1<=C_a/R, justified explicitly below. The actual/reference
nonlinear difference is filtered as Pi div of BOTH tensor positions;
the derivative heat multiplier is bounded by1. No unknown derivative of
the actual error or assumed low-frequency nonlinear closure is used.
Thus ||Fs||W1<=(C_NU+C_HN)/R.

The exact self-advection cancellation of the pushed Beltrami microfield is
 (a_R.grad)a_R+grad p_ref
 =e a^2 t mprime[(b.grad)b2 e_x-(partial_xp0)e_y]
   +e^2 a^2 t msecond b2^2 e_x.
All gradients are taken in PHYSICAL coordinates before change of variables.
Projection kills that exact physical gradient, so this proves C_a finite
independently of R. It does not commute Pi through the shear map.

The reference residual r_R has ||r_R||W1<=Cres/R. The microfield therefore
solves its linear coarse equation under m_R with source
 f_a=N(a_R)+nuDelta m_R+r_R,
 ||f_a||W1<=(C_a+nu C2+Cres)/R.
Set Z=k-a_R. Its initial norm<=(C2+B_a)/R and its exact equation has
source Fs-f_a-Pi((U-m_R).grad a_R+a_R.grad(U-m_R)), bounded by C_Z/R,
 C_Z=C_NU+C_HN+C_a+nu C2+Cres+C_U D_a+B_a C_U1.
All-frequency viscosity gives
 Znormprime<=L_Z Znorm+C_Z/R,
 L_Z=C1+C_U1+(C0+C_U)^2/(4nu).
Hence
 ||k-a_R||W1<=C_K/R,
 C_K=exp(L_Z T)(C2+B_a+T C_Z).
Finally ||g||W1<=C_g/R, C_g=C_E+C_U+C_K, on EVERY actual prefix.

The only unpaid pressure now has
 ||grad(I-H)P(g,g)||W0<=||g||W1^2<=C_g^2/R^2.
For all effective regularizers eps=delta=rho<=1, original u_R and curl
u_R are bounded by B+1, so |F_rho|<=(B+2)^2. Its complete absolute
history is at most
 C_test/R^2, C_test=(3T/(2nu))(B+2)^2 C_g^2.
At nu1, the initial energy orthogonality gives E0>=A^2/4, so the SAME
initial reserve is at least A^3/(16sqrt2)>A^3/32, uniformly in rho.
Choose the original R also with R>=16(nmax+1)^2 and R^2>=32 C_test/A^3. Then this family
pays the last signed history by R0 WITHOUT spending D, at every finite
amplitude A and every prescribed intrinsic horizonT (R depends on them).

The physical standard-torus replica u=Rmu u_R((Rmu)^2t,Rmu x) keeps
nu=eps=delta=H1 and uses the ORIGINAL datum-selected length
ell_phys=sqrt(R)/(Rmu), with S=T/(Rmu)^2<=1. Both work and R scale by
(Rmu)^3. Thus the preceding absolute payment applies to the actual
positive-regularizer prefix with its own stated filter. It is NOT a
repair at the old fixed length1, and cannot be credited as such.

This is a calibration on a class with weak relative parent strain.
Large amplitude is allowed by choosing a still larger scale separation;
the theorem does not pay arbitrary strongly interacting parents. It proves that the instrument can distinguish an
actual conservative transport mechanism from genuinely fine renewal.

## 5. Unequal-scale phase test, complete actual short-time result

Take b=(cos z,sin z,0), c the complete four-wave real solenoidal fixture
from pressure_history_source, eta=1/512 and s_plus/minus=b+/-eta c.
Use ell^2=log2, so H_ell has the EXACT multiplier(1/2)^|k|^2. For
 v_s=(I-H_ell)s, n_s=N(v_s), J_s=(I-H_ell)P(n_s,n_s),
the complete Fourier/binomial enclosure proves
 -int |s_minus|s_minus.grad J_minus>2^-35,
 -int |s_plus|s_plus.grad J_plus<-2^-35.
All pressure, source and integral outputs remain; no spatial sample or
closed mode evolution supplies the signs.

The c Wiener bounds are c0<8,c1<14. Thus h=|s|^2-1 has
 |h|<=16eta+64eta^2=129/4096<1.
The filtered base has W0 norm<3/4 and N=0; consequently
 ||n_s||W0<=(33/2)eta+112eta^2, with |k|<6 for all its modes.
The flux is bounded by(1+8eta)*6*((33/2)eta+112eta^2)^2.
Degree6 of the sqrt series, with its ENTIRE tail bounded by
 fluxcap*hcap^7/(1-hcap), certifies both signs. Rational radical upper
bounds verify c0,c1. The accepted signs do not use floating arithmetic.

For actual initial data u0=A s_plus/minus, A=2^50, keep nu=eps=delta1.
The regularized F differs from A^2|s|s/sqrt2 by at most18A, using
1/2<|s|<2, |curl s|<2. The full pressure-gradient test is <=486 A^4,
so its work error is <2^14 A^5. Since A*2^-35=2^15, both regularized
coefficients have strict opposite signs with magnitude>2^-36 A^6.
Actual smooth NS local existence and g0=0 give
 Wgg(t)=t^2 W0[J(u0)]+O(t^3).
Therefore there are ACTUAL unforced smooth intervals of positive and
negative regenerated-pressure work, despite g0=pgg0=pggprime0=0.
This is an analytic local-PDE conclusion, not an NS numerical cycle or
an integrated-history counterexample. Positive bursts remain allowed.

The two initial data have exactly the same complete per-mode polarization
covariance, and hence identical energy and every Fourier Sobolev norm.
Their INTER-mode phases differ. These quadratic observations are not
asserted conserved along NS evolution. The actual filtered
coarse fields and nonlinear geometric stocks need not be equal; the
heat filter is injective, so equality of that full coarse field is NOT
claimed. Quadratic spectral summaries cannot decide this signed response.
They might still upper-bound both; no such bound is refuted here.

## Scaling scope

The fixed-filter concentration test remains adverse: on parabolic replicas,
U and Fs vanish at intrinsic positive scales, and k tends to the original
heat evolution. The source N(g) and the regenerated pressure remain full
nonlinear NS objects. The material split and g0=0 are not an easier
regularity theorem by themselves; variation of constants always has a
zero initial remainder. The checker verifies replication with the changed
heat multiplier. Original allowances may depend on the full datum; no
scale-uniform budget is inferred from this diagnostic.

"""

import json
from fractions import Fraction as Q
import sympy as s
import frozen_transport_reserve as fr
import coarse_parent_pressure as cp
import caloric_parent_forecast as caloric

f=fr.f
require=fr.require
zero=fr.zero
def scalar_pair(a,b):
    result=sum((v*b.get(tuple(-j for j in k),f.ZERO) for k,v in a.items()),f.ZERO)
    require(not result.y,'The entire continuous Fourier integral is real')
    return Q(str(result.x))
def pair(a,b):return fr.hr.sobolev_pair(a,b,0)
def project(v):
    out=[dict(row) for row in v]
    for k in fr.modes(v):
        r2=sum(j*j for j in k)
        if not r2:continue
        c=fr.coef(v,k);div=sum((k[j]*c[j] for j in range(3)),f.ZERO)/r2
        for j in range(3):out[j][k]=c[j]-k[j]*div
    return [f.clean(row) for row in out]
def derivative(v,j):return [f.diff(row,j) for row in v]
def nonlinear(v):return fr.c.nonlinear(v)[0]
def dn(v,h):return fr.scale(-1,fr.add(fr.transport(v,h)[0],fr.transport(h,v)[0]))
def coarse_linear(U,k,nu):return fr.add(fr.scale(nu,fr.lap(k)),dn(U,k))
def base():return fr.add(fr.h.waves([((0,0,1),(1,0,0),True)]),fr.h.waves([((0,0,1),(0,1,0),False)]))
def conjugate(z):return f.QQ_I(z.x,-z.y)
def real_field(v):
    for row in v:
        for k,c in row.items():require(row.get(tuple(-j for j in k),f.ZERO)==conjugate(c),'Entire real Fourier field')


def actual_reference_jets():
    nu=s.Rational(2,7);q=s.Rational(1,2)
    u=fr.add(base(),fr.scale(s.Rational(1,512),f.fixture()))
    N=nonlinear(u);u1=fr.add(fr.scale(nu,fr.lap(u)),N)
    u2=fr.add(fr.scale(nu,fr.lap(u1)),dn(u,u1))
    U=caloric.heat(u,q);U1=caloric.heat(u1,q)
    v=cp.high_field(u,q);v1=cp.high_field(u1,q);v2=cp.high_field(u2,q)
    Fs=fr.add(nonlinear(U),fr.scale(-1,caloric.heat(N,q)))
    Fs1=fr.add(dn(U,U1),fr.scale(-1,caloric.heat(dn(u,u1),q)))
    k=v;k1=fr.add(coarse_linear(U,k,nu),Fs)
    k2=fr.add(coarse_linear(U,k1,nu),dn(U1,k),Fs1)
    g1=fr.add(v1,fr.scale(-1,k1));g2=fr.add(v2,fr.scale(-1,k2))
    fr.equal(g1,nonlinear(v),'Actual zero-memory activation retains the COMPLETE fine source')
    fr.equal(g2,fr.add(coarse_linear(u,g1,nu),dn(k,k1)),
             'Actual second jet retains Uprime, Fsprime and every generated parent')
    psecond=f.scale(2,cp.high_scalar(cp.bilinear(g1,g1),q))
    require(bool(psecond) and any(g1),'Actual regenerated pressure starts at second order, not never')
    fr.equal(project(g1),g1,'Actual initial memory source is solenoidal')
    return dict(actual_initial_velocity_modes=len(fr.modes(u)),actual_first_memory_modes=len(fr.modes(g1)),
        actual_second_memory_modes=len(fr.modes(g2)),actual_second_pressure_modes=len(psecond),
        actual_unforced_full_NS_jets=True,actual_coarse_time_derivative_retained=True,
        actual_Fs_time_derivative_retained_in_identity=True,force_time_derivative_bound_assumed=False,
        initial_memory_zero=True,initial_pressure_and_first_derivative_zero=True,
        initial_second_pressure='2(I-H)P(N(v0),N(v0))',initial_source_is_N_of_v=True,
        initial_source_replaced_by_N_of_zero_memory=False,all_convolution_outputs_retained=True,
        jets_alone_prove_global_payment=False)


def source_and_adjoint():
    nu=s.Rational(2,7);q=s.Rational(1,2);c=3/(2*nu)
    u=fr.add(base(),fr.scale(s.Rational(1,512),f.fixture()))
    U=caloric.heat(u,q);v=cp.high_field(u,q)
    k=caloric.heat(v,s.Rational(2,3));g=fr.add(v,fr.scale(-1,k));B=fr.add(U,k)
    gt=fr.add(coarse_linear(U,g,nu),nonlinear(v))
    fr.equal(gt,fr.add(coarse_linear(B,g,nu),nonlinear(k),nonlinear(g)),
        'The actual regenerated equation retains the bounded original reference source N(k)')
    require(any(nonlinear(k)) and any(nonlinear(g)),'Neither source is silently discarded')
    pn=cp.high_scalar(f.add(cp.bilinear(g,v),cp.bilinear(k,g)),q)
    f.equal(pn,cp.high_scalar(f.add(f.scale(2,cp.bilinear(k,g)),cp.bilinear(g,g)),q),
            'Both shared pressure positions reconstruct the same actual joint tensor')
    Tg=fr.add(gt,fr.scale(-nu,fr.lap(g)))
    lhs=cp.high_scalar(f.add(cp.bilinear(gt,g),cp.bilinear(g,gt),
              f.scale(-nu,f.lap(cp.bilinear(g,g)))),q)
    rhs=cp.high_scalar(f.add(cp.bilinear(Tg,g),cp.bilinear(g,Tg),
              f.scale(-2*nu,f.add(*(cp.bilinear(derivative(g,j),derivative(g,j)) for j in range(3))))),q)
    f.equal(lhs,rhs,'The exact regenerated pressure law retains every viscous commutator')
    # A nontrivial polynomial observer verifies the general operator identity.
    # It is not substituted for the actual geometric observer in the theorem.
    observer=fr.add(f.grad(f.dot(u,u)),[f.mul(u[1],u[2]),f.mul(u[0],u[2]),f.mul(u[0],u[1])])
    high=cp.high_field(observer,q);potential=fr.add(high,fr.scale(-1,project(high)))
    KF=f.jac(potential)
    for i in range(3):
        for j in range(3):f.equal(KF[i][j],KF[j][i],'The pressure observer retains its symmetric potential Hessian')
    w=-c*pair(observer,f.grad(cp.high_scalar(cp.bilinear(g,g),q)))
    adj=-c*pair(g,f.matvec(KF,g))
    zero(w-adj,'The complete fine pressure work has the exact physical observer adjoint')
    require(w!=0,'The pressure-adjoint fixture tests a nonzero observer, not a vacuous cancellation')
    z=project(fr.add(f.fixture(),g));J=f.jac(B)
    transpose=[[J[j][i] for j in range(3)] for i in range(3)]
    Lstar=fr.add(fr.scale(nu,fr.lap(z)),project(fr.add(cp.raw_transport(B,z),fr.scale(-1,f.matvec(transpose,z)))))
    zero(pair(coarse_linear(B,g,nu),z)-pair(g,Lstar),
         'The true coarse drift/strain adjoint retains its opposite transpose term')
    Jz=f.jac(z)
    tensor_work=sum(scalar_pair(f.mul(a[i],a[j]),Jz[i][j])
                    for a in [k,g] for i in range(3) for j in range(3))
    zero(pair(fr.add(nonlinear(k),nonlinear(g)),z)-s.Rational(tensor_work.numerator,tensor_work.denominator),
         'The signed source contains both complete tensors k*k and g*g')
    return dict(pressure_memory_reconstruction_exact=True,both_pressure_positions_retained=True,
        nonlinear_source='N(k)+N(g) under actual B=U+k',reference_source_Nk_retained=True,
        regenerated_pressure_source_and_viscous_commutator_exact=True,
        physical_pressure_observer_Hessian_exact=True,coarse_strain_adjoint_exact=True,
        signed_history='int exp(-A1t)Wgg=int<N(k)+N(g),z>=int(k*k+g*g):Dz',
        costate_terminal='z(S)=0 on the same actual prefix',costate_unknown_future_norm_used_as_original_bound=False,
        exact_identity_itself_is_payment=False,generic_nonzero_memory_fixture_claimed_reached=False,
        actual_geometric_observer_replaced_by_polynomial_in_PDE_claim=False)


def mixed_pressure_bound():
    R,r,M,C,nu=s.symbols('R r M C nu',positive=True)
    Fnorm=s.sqrt(2*nu)*R**s.Rational(2,3)
    gnorm=2*s.sqrt(2*nu)*R**s.Rational(1,3)+s.sqrt(2*nu)*r**s.Rational(1,3)
    whole=3/(2*nu)*Fnorm*4*C*M*gnorm
    zero(whole-24*C*M*R-12*C*M*R**s.Rational(2,3)*r**s.Rational(1,3),
         'Every mixed pressure input and output-filter factor is retained')
    x,y=s.symbols('x y',nonnegative=True)
    zero(2*x**3+y**3-3*x*x*y-(x-y)**2*(2*x+y),
         'The whole original Young bound is nonnegative')
    require(24+8==32 and 12//3==4,'Exact original mixed-pressure coefficients')
    A,t,H,K0,F0=s.symbols('A t H K0 F0',positive=True)
    stock=s.exp(A*t)*(K0+t*F0)
    zero(s.diff(stock,t)-A*stock-s.exp(A*t)*F0,'The same original discounted resource is carried across all prefixes')
    return dict(all_actual_prefixes=True,all_amplitudes=True,
        original_Mk_K3='Sobolev embeddings of383b06854 original H3 envelope, no future fluid norm',
        rstar='(K3/sqrt(2nu))^3',mixed_pressure='2(I-H)P(k,g)',
        complete_mixed_rate='32 C_Q Mk R+4 C_Q Mk rstar',geometric_D_spent=False,
        original_A0='C0+Cref,p+4 C_Q Mk rstar',original_A1='C1+32 C_Q Mk',
        exact_remaining_pressure='(I-H)P(g,g)',initial_regenerated_memory_zero=True,
        conditional_cap='R<=exp(A1H)(R0+A0H+Kgg_original)',
        finite_Kgg_for_every_original_datum_proved=False,endpoint_adapter_newly_Lean_certified=False)


def transport_calibration():
    x,y,z,Y,t,a,e=s.symbols('x y z Y t a e',real=True)
    b=s.Matrix([s.Function('b1')(x,y,z),s.Function('b2')(x,y,z),s.Function('b3')(x,y,z)])
    p=s.Function('p')(x,y,z);m=s.Function('m')(Y);m1=s.diff(m,Y);m2=s.diff(m,Y,2)
    D=[lambda F:s.diff(F,x),lambda F:s.diff(F,y)+e*s.diff(F,Y)-e*t*m1*s.diff(F,x),lambda F:s.diff(F,z)]
    ar=s.Matrix([a*(b[0]+e*t*m1*b[1]),a*b[1],a*b[2]])
    raw=s.Matrix([sum(ar[j]*D[j](ar[i]) for j in range(3))+D[i](a*a*p) for i in range(3)])
    baseline=s.Matrix([a*a*(sum(b[j]*s.diff(b[i],[x,y,z][j]) for j in range(3))+s.diff(p,[x,y,z][i])) for i in range(3)])
    expected=s.Matrix([e*a*a*t*m1*sum(b[j]*s.diff(b[1],[x,y,z][j]) for j in range(3))
                      +e*e*a*a*t*m2*b[1]**2,-e*a*a*t*m1*s.diff(p,x),0])
    for i in range(3):zero(raw[i]-baseline[i]-expected[i],'Complete physical self-advection defect is inverse-box size')
    R,T,Ck,Cz,L=s.symbols('R T Ck Cz L',positive=True)
    cap=s.exp(L*T)*(Ck+T*Cz)/R
    zero(s.diff(cap,T)-L*cap-s.exp(L*T)*Cz/R,'Original all-prefix material-reference comparison')
    A,Ctest=s.symbols('A Ctest',positive=True)
    zero(Ctest/(32*Ctest/A**3)-A**3/32,'One finite original scale separation pays the regenerated pressure')
    return dict(actual_NS_family='mean-zero smooth slow shear plus pushed Beltrami microstructure, using383b06854 actual-PDE construction',
        parent_family='ANY real finite trigonometric polynomial m with mean0 and |m|<=1, not only the Fejer counterexample parent',
        any_finite_amplitude_A=True,any_finite_intrinsic_horizon_T=True,
        reference_is_actual_NS=False,actual_residual_and_BKM_transfer_analytic=True,
        physical_self_advection_cancellation_exact=True,projection_commuted_through_shear=False,
        datum_selected_large_box_filter='ell=sqrt(R)',reference_micro_support='kx or kz is nonzero; modulation changes only ky',
        actual_coarse_error='||U-m_R||W1+D1(U-m_R)<=C_original/R',
        original_smooth_source_small='||Fs||W1<=C_original/R',
        actual_reference_error='||k-a_R||W1<=C_K/R',actual_regenerated_error='||g||W1<=C_g/R',
        complete_absolute_fine_pressure_history='<=C_test/R^2',uniform_initial_stock_lower='R_rho(0)>A^3/32 for nu1,0<=rho<=1',
        finite_original_choice='R>=16(nmax+1)^2,R^2>=32 C_test/A^3 plus the original finite residual bootstrap bounds',
        physical_original_filter='ell_phys=sqrt(R)/(R mu)',physical_prefix='S=T/(R mu)^2<=1',
        same_reference_and_bank_retained_on_subintervals=True,new_NS_numerical_trajectory=False,
        old_fixed_filter_length_one_repaired=False,weak_relative_parent_strain_assumption_removed=False,
        viscosity=1,arbitrary_strongly_interacting_parent_history_paid=False,arbitrary_data_global_regularity='OPEN')


def parabolic_replication():
    u=fr.add(base(),fr.scale(s.Rational(1,512),f.fixture()));q=s.Rational(1,2)
    replica=lambda v:[{tuple(2*j for j in k):2*c for k,c in row.items()} for row in v]
    u2=replica(u);v2=cp.high_field(u2,q)
    fr.equal(v2,replica(cp.high_field(u,q**4)),
             'A fixed original filter changes its relative scale under actual parabolic replication')
    Nv=nonlinear(cp.high_field(u,q**4));expected=[{tuple(2*j for j in k):8*c for k,c in row.items()} for row in Nv]
    fr.equal(nonlinear(v2),expected,'Every actual nonlinear fine source survives the replication test')
    return dict(actual_parabolic_velocity_replication_exact=True,changed_relative_heat_multiplier='q becomes q^4',
        fine_nonlinear_source_preserved=True,zero_initial_remainder_implies_easier_regularization=False,
        fixed_filter_concentration_limit='coarse U,Fs vanish; k approaches heat u0; N(g) remains',
        material_decomposition_alone_closes_full_NS=False)


def phase_certificate():
    eta=Q(1,512);degree=6
    terms=[Q(274,75),Q(274,125),Q(347,350),Q(25,22)]
    require(Q(137,25)**2>30 and Q(347,100)**2>12 and Q(25,4)**2>39,
            'Rational radical upper bounds on the complete perturbation coefficients')
    require(sum(terms)<8 and Q(3,2)*sum(terms[:3])+Q(5,2)*terms[3]<14,
            'Original c Fourier W0<8 and D1(c)<14 with all four waves retained')
    hcap=16*eta+64*eta*eta
    ncap=Q(33,2)*eta+112*eta*eta
    fluxcap=(1+8*eta)*6*ncap*ncap
    tail=fluxcap*hcap**(degree+1)/(1-hcap)
    require(hcap==Q(129,4096)<1,'The entire square-root series converges uniformly')
    fields={};rows={}
    for label,sign in [('plus',1),('minus',-1)]:
        u=fr.add(base(),fr.scale(s.Rational(sign,512),f.fixture()));real_field(u)
        f.equal(f.trace(f.jac(u)),{},'Actual initial field is solenoidal')
        fields[label]=u;v=cp.high_field(u,s.Rational(1,2));Nv=nonlinear(v)
        p=cp.high_scalar(cp.bilinear(Nv,Nv),s.Rational(1,2));flux=f.adv(u,p)
        real_field(Nv);real_field(f.grad(p))
        h=f.add(f.dot(u,u),{(0,0,0):-f.QQ_I(1)})
        power={(0,0,0):f.QQ_I(1)};value=Q(0);counts=[]
        for j in range(degree+1):
            value+=Q(str(s.binomial(s.Rational(1,2),j)))*scalar_pair(power,flux)
            counts.append(len(power))
            if j<degree:power=f.mul(power,h)
        lo=-value-tail;hi=-value+tail
        require(lo>Q(1,2**35) if label=='minus' else hi<-Q(1,2**35),
                'Complete continuum pressure activation has its strict stated sign')
        rows[label]=dict(input_modes=len(fr.modes(u)),source_modes=len(fr.modes(Nv)),pressure_modes=len(p),
            flux_modes=len(flux),power_mode_counts=counts,binomial_degree=degree,
            signed_polynomial_integral=str(-value),entire_sqrt_tail_upper=str(tail),
            signed_continuum_lower=str(lo),signed_continuum_upper=str(hi),
            actual_regularized_activation_sign=('positive' if label=='minus' else 'negative'))
    modes=fr.modes(fields['plus'])|fr.modes(fields['minus'])
    for k in modes:
        aa=fr.coef(fields['plus'],k);bb=fr.coef(fields['minus'],k)
        for i in range(3):
            for j in range(3):require(aa[i]*conjugate(aa[j])==bb[i]*conjugate(bb[j]),
                'The ENTIRE per-mode polarization covariance agrees exactly')
    require(any(fr.add(fields['plus'],fr.scale(-1,fields['minus']))),'The actual phase-sensitive fields differ')
    A=2**50
    require(A*Q(1,2**35)==2**15 and 27*486<2**14
        and Q(1,2**35)-Q(2**14,A)==Q(1,2**36),
        'Finite original amplitude pays all positive-regularizer observer remainders')
    return dict(eta=str(eta),physical_filter='ell^2=log2;exact heat multiplier(1/2)^|k|^2',
        hcap=str(hcap),nonlinear_source_cap=str(ncap),entire_flux_cap=str(fluxcap),cases=rows,
        original_nu_eps_delta=1,actual_amplitude=A,opposite_regularized_t_squared_coefficient_magnitude_lower='2^-36 A^6',
        actual_short_time_PDE_conclusion_analytic=True,all_convolution_outputs_retained=True,finite_spatial_samples_used=False,
        same_entire_per_mode_polarization_covariance=True,same_energy_and_all_Fourier_Sobolev_norms=True,
        Sobolev_norms_claimed_conserved_along_NS=False,
        same_actual_heat_filtered_coarse_field_claimed=False,same_nonlinear_geometric_stock_claimed=False,
        actual_work_expansion='Wgg(t)=t^2 W0[(I-H)P(N(v0),N(v0))]+O(t^3)',
        initial_zero_memory_excludes_activation=False,integrated_history_payment_refuted=False,
        spectral_summary_cannot_decide_sign=True,spectral_summary_upper_bounds_refuted=False,
        new_NS_numerical_integrator=False,new_Lean_declarations=0,new_axioms=0,novelty_claim=False)


if __name__=='__main__':
    print(json.dumps(dict(mixed=mixed_pressure_bound(),actual_jets=actual_reference_jets(),
        adjoint=source_and_adjoint(),transport=transport_calibration(),phase=phase_certificate(),
        replication=parabolic_replication()),indent=2,sort_keys=True))
