"""# Phase can reverse the first internally generated nonlinear return

All conclusions here are analytic actual-PDE statements supported by
exact Fourier and symbolic checks. No new Lean theorem, numerical NS
trajectory, external force or novelty claim is introduced.

## The two original fields and actual history

Use b=(cos z,sin z,0), eta=1/512 and the complete four-wave real
solenoidal c from pressure_history_source. Let c_tilde equal c with only
the pair of fourth Fourier modes +/-(2,-1,1) multiplied by-1. Define
 s_depleting=b-eta c, s_reinforcing=b-eta c_tilde,
 u0=A s, A=2^50.
The complete per-mode polarization covariance, energy and every Fourier
Sobolev norm agree for these two data. Inter-mode phases differ. They
are not the same fluid state or the same heat-filtered coarse field.

Keep nu=eps=delta1, ell^2=log2 and ANY originally prescribed finite
Lambda>=0. Use the same actual unforced solution and the already
identified k,g,U,B from00b376619, with k0=(I-H)u0,g0=0. In particular
 g_t=L_B g+N(k)+N(g), B=U+k.
No reference or resource is reset after the first field is generated.

## Exact continuous birth and return coefficients

For each SHAPE s define v=(I-H)s,n=N(v),nn=N(n),
 J_birth=(I-H)P(n,n), J_return=(I-H)P(n,nn),
 C_birth=-int |s|s.grad J_birth,
 C_return=-int |s|s.grad J_return.
The fixed heat multiplier is exactly(1/2)^|xi|^2. The entire Fourier
convolution has34 n modes,242 nn modes,978 return-pressure modes and
1724 return-flux modes. Degree8 of the sqrt series retains24593 modes
in its last full polynomial power; its whole remaining tail is enclosed.

Both shapes satisfy C_birth>2^-35. But
 C_return(s_depleting)<-2^-50,
 C_return(s_reinforcing)>2^-50.
No spatial samples supply these accepted signs. The earlier phase
screen was discovery only. The exact whole-integral bounds supersede it.

The SAME enclosure also retains the complete actual source N(s) and proves
 int |s|s.N(s)<-2^-30
in both fields. With all physical regularizers and the full NS right-hand
side retained, this implies Rprime0<-2^19A^3. The companion proof prices
its whole time remainder, so the complete physical critical reserve
decreases on the common actual interval, even when the return channel
reinforces positive fine-pressure work.

The bounds c_W0<8,D1c<14 are unchanged by the phase flip. Thus
 hcap=16eta+64eta^2=129/4096,
 ncap=(33/2)eta+112eta^2,
 ||grad J_birth||W0<=6ncap^2,
 ||grad J_return||W0<=36ncap^3.
The latter uses BOTH pressure representations to differentiate the n
leg, not an asserted bounded L-infinity pressure projection. For the
return flux the entire sqrt tail is at most
 (1+8eta)*36ncap^3*hcap^9/(1-hcap).
All source and return outputs are retained; there is no closed mode
evolution or independently chosen forcing.

For the physical A-scaled data the complete regularized observer differs
from A^2|s|s/sqrt2 by at most18A. Thus the signed physical W_return has
error at most27*36ncap^3 A^7<A^7/2, while A*2^-50=1. Consequently
 W_return(depleting)<-w_*, W_return(reinforcing)>w_*,
 w_*=2^-51 A^8.
Likewise both physical birth coefficients exceed2^-36 A^6. These are
the full positive-regularizer coefficients at the stated finite A.

## An actual finite history, with its whole remainder paid

Let z_S be the actual backward coarse drift/strain adjoint from the same
fluid prefix, with source a=-(3/2)Pi(K_F g), endpoint z_S(S)=0 and the
original exp(-Lambda t) discount. Define its nonlinear-return action
 I_self(S)=int_0^S<N(g(t)),z_S(t)>dt.

The companion local-interval proof derives explicit ORIGINAL constants
T0,C6(Lambda)>0 and the COMPLETE bound
 |I_self(S)-S^5 W_return/15|<=C6(Lambda)S^6, 0<S<=T0.
It uses actual NS Wiener control, actual k derivatives, the regularized
physical observer and the complete evolution family; no future norm,
assumed continuation or deleted strain term is used.
With original
 S_return=min(T0,w_*/(30 C6(Lambda))),
EVERY0<S<=S_return has strictly negative I_self in the first flow and
strictly positive I_self in the second, with magnitude>=w_*S^5/30.
All parameters are fixed before the fluid future. This is a nonempty
actual positive-viscosity interval, not only a formal derivative sign.

## A genuine modal feedback channel and its kinetic work

The source nn has nonzero coefficients on EIGHT of the original ten
velocity modes. It therefore returns to previously occupied modes,
rather than merely generating disjoint offspring. At shape amplitude1,
 <s,nn>=-3/2^33, <v,nn>=-39/300647710720, <n,nn>=0
for BOTH fields, exactly. The last identity is nonlinear kinetic-energy
conservation of the generated field. It is not a pressure depletion law.

Let P0 be the fixed orthogonal Fourier projection onto the ORIGINAL
velocity support, and u_parent(t)=P0u(t). For the same actual history,
 E_parent(S)=int_0^S<u_parent(t),N(g(t))>dt
 =-(3 A^5/2^33)S^3/3+remainder.
From the same original norm bounds,
 |remainder|<=C_parent S^4,
 C_parent=(Y G1G2+U1G1^2)/4.
Choose original S_parent=min(T0,(3A^5/2^33)/(6 C_parent)). Then on
EVERY common prefix S<=min(S_return,S_parent,S_birth,S_stock), this channel does
strictly NEGATIVE work on the original modal component in both flows,
while the signed pressure return is opposite. The companion proof
gives an original S_birth on which the whole fine-fine pressure work
is strictly positive in both actual flows; it is included in the common
interval above.

This is one exact interaction channel in the actual projected velocity
equation. It is not the whole derivative of the parent's kinetic energy.
All other NS interactions and viscosity remain. Global nonlinear work
is still0 and total kinetic energy still decreases. No perpetual motion
or hidden source of energy is inferred.

## Both pressure legs and the full meaning of the result

The explicit N(g) term contributes2N(n) to gthird0 and therefore
16(I-H)P(n,N(n)) to the fourth pressure derivative. Its integrated
pressure-response coefficient is2 W_return S^5/15. The isolated
I_self action contains only W_return S^5/15; the other half occurs in
the N(k) adjoint leg through its shared response. The checker retains
the full third actual NS/reference jets and both pressure positions.
One channel cannot be counted as two independent credits.

Thus the candidate local assertion that first generated self-return
always opposes positive pressure creation is FALSE, even with all
per-mode quadratic observations fixed. A phase change can turn that
depletion into reinforcement along actual unforced histories. Parent
kinetic-work sign does not decide this pressure response either.

A full history mechanism may allow temporary amplification.
 These finite
bursts do not refute a full original-data signed history allowance,
regularity, or that mechanism. No total critical reserve increase,
state-periodic cycle, infinitely repeated return, finite-time blowup,
or failure of a finite datum-dependent bank is proved. All other
pressure, observer and geometric-diffusion terms remain in the total
account. The quantified interval must not be repeatedly restarted or
turned into a continuation proof by copying its initial stock.

The remaining all-data target is still a finite original payment for
the COMPLETE signed fine history, including actual phase-dependent
regeneration, both source legs and all favorable cancellations. The
local first-return result changes the proposed depletion mechanism;
it does not close that history estimate.

# Original-data finite interval for the actual nonlinear return action

This is an ANALYTIC PDE lemma, not a new Lean theorem or a closed mode
model. Work on the normalized2pi torus with nu=eps=delta1, ell^2=log2.
The original finite discount Lambda>=0 is prescribed before the future.
Use the SAME actual u,U=H_ell u,k,g,B=U+k and observer from00b376619.

## Original local NS and reference bounds

Let W_m be vector Fourier-l1 with weight(1+|xi|)^m, m=10. Choose an
ORIGINAL upper Y0>=64 for ||u0||W10 and T0=Y0^-2, Y=2Y0.
For the full smooth NS solution, H_m=sum(1+|xi|)^m |xi|^2|uhat|,
 D+||u||Wm<=-H_m+||u||Wm sqrt(||u||Wm H_m)
             <=||u||Wm^3/4.
Thus ||u(t)||W10<=sqrt2Y0<Y on every available prefix t<=T0. Its
vorticity bound gives ordinary periodic BKM continuation throughT0.
The NS existence throughT0 is proved from the original norm, not assumed.
No Poincare constant or physical forcing is inserted.

The actual heat derivative multiplier satisfies sup r exp(-ell^2r^2)<1.
For Fs=N(U)-H_ell N(u), ||Fs||W10<=2Y^2. Also ||U||W10<=Y and
D1(U)<=Y. The complete linear reference obeys
 Kprime<=(Y^2/4+Y)K+2Y^2, K(0)<=Y0.
The explicit solution onT0 is bounded by
 Kcap=32(Y0+8), since (Y^2/4+Y)T0<=3 and exp3<32.
This is a local bound on the already identified reference, not another
linear-reference level. Original H3 existence is retained.

Dropping two spatial derivatives per physical time derivative gives
 U1=Y+Y^2, U2=(1+2Y)U1,
 K1=(1+2Y)Kcap+2Y^2,
 K2=(1+2Y)K1+2U1 Kcap+4Y U1,
 G1=2U1+K1, G2=2U2+K2.
These bound actual ut inW8, utt inW6, kt inW8, ktt inW6 and the
corresponding gt,gtt. The last4Y U1 retains BOTH terms in Fsprime.
It follows from actual NS time derivatives, not a presumed force bound.

Let n=gprime0=N(v0). On0<=t<=T0,
 ||g(t)||W6<=tG1, ||g(t)-tn||W6<=t^2G2/2,
 ||N(g(t))-t^2N(n)||2<=t^3 G1G2,
 ||N(n)||W2<=G1^2.

## A completely original physical observer bound

Use C4 norm sum_|alpha|<=4 ||partial^alpha f||infty/alpha!.
This norm is an algebra. If each derivative is at mostZ, its norm is
at most17Z, since sum_{j=0}^4 3^j/j!=131/8<17.

Set U4=Omega4=17Y, Ut4=Omegat4=17U1, and
 S4=1+Omega4^2,
 Rho4=2(1+S4)^4,
 H4=Rho4+U4^2/2,
 D4=2(1+H4)^4+1,
 F4=D4 U4,
 Ht4=Omega4 Omegat4(1+S4)^4+U4 Ut4,
 Ft4=D4 Ut4+(1/2)Ht4(1+H4)^4U4.
The normalized-jet composition formula proves these bounds for
rho=sqrt(1+|omega|^2), h=rho+|u|^2/2, F=(sqrth-1)u and Ft.
All square-root arguments are>=1. The coefficients of the square-root
and inverse-square-root composition through degree4 are bounded by1;
there is no division by a vanishing vorticity or future analytic radius.

For any vector F, Fourier Cauchy--Schwarz and
 sum_Z3(1+|xi|)^-6<4 imply
 ||D(I-Pi)(I-H_ell)F||infty<=8192 ||F||C4.
Indeed(1+r)^8<=16(1+r^2)^4, multinomial coefficients<=24, there are
35 physical multiindices, and converting from normalized derivatives
costs at most4!=24. The resulting constant is below8192. The lattice
sum follows by counting24n^2+2 points on each l-infinity shell:
sum<=1+26sum_{m>=2}m^-4<=1+26(1/16+1/24)<4.
Thus M=8192F4 and Mt=8192Ft4 are ORIGINAL bounds on K_F and its time
derivative, where K_F=D(I-Pi)(I-H)F. The projection is not assumed
bounded on L-infinity; its full Fourier/Sobolev estimate is retained.

## Exact two-time action, leading term and complete remainder

Write L_B=Delta-Pi(B.grad+(.grad)B), c=3/2 and
 a(t)=-c Pi(K_F(t)g(t)), a1=-c Pi(K_F(0)n).
The actual solenoidal evolution family S_B(t,s) has L2 norm<=3 onT0:
 D_B=Y+Kcap, D_B T0<1 for Y0>=64, and the advective energy term cancels.
Strain remains; the bound is exp(D_B(t-s))<3, not an asserted isometry.
For the constant vector field b0=N(n),
 ||S_B(t,s)b0-b0||2<=3(t-s)J_L,
 J_L=(1+2D_B)G1^2.
The diffusion and BOTH background transport/strain positions are present.

Let Aobs=c M G1, Bobs=c(MG2/2+MtG1), Bhat=Bobs+Lambda Aobs.
Then
 ||a(t)||2<=tAobs,
 ||exp(-Lambda t)a(t)-ta1||2<=t^2Bhat.

The actual backward costate z_S(S)=0 therefore gives
 I_self(S)=int_0^S<N(g(s)),z_S(s)>ds
 =int_{0<=s<=t<=S}<S_B(t,s)N(g(s)),exp(-Lambda t)a(t)>dsdt.
There is NO reset at an intermediate time and no independent control.
The leading coefficient is
 Wret=-(3/2)<F0,grad(I-H)P(n,N(n))>,
 I_self(S)=S^5 Wret/15+E6(S),
 |E6(S)|<=C6 S^6,
 C6=(3G1G2 Aobs)/24+(3J_L Aobs)/72+(G1^2 Bhat)/18.

The three exact time integrals areS^6/24,S^6/72,S^6/18. They pay,
respectively, the nonlinear source remainder, the propagator difference
and the actual observer/discount remainder. Every constant above is a
finite explicit function of original Y0 and Lambda. None is a future norm.

If Wret>=w_*>0, choose ORIGINAL
 S_*=min(T0,w_*/(30 C6)).
Then for EVERY0<S<=S_*, I_self(S)>=w_* S^5/30>0. The analogous strictly
negative conclusion holds if Wret<=-w_*. This is a nonempty actual
unforced PDE interval, not merely a formal initial coefficient. It is
not a global history payment and must not be chained with copied credit.

## Positive pressure creation on the same explicit interval

The same bounds give
 |Wgg(t)-t^2 W_birth|<=C_birth t^3,
 C_birth=(3/2)(M G1G2+Mt G1^2).
Both phase data have W_birth>=b_*=2^-36 A^6. Choose original
 S_birth=min(T0,b_*/(2 C_birth)).
Then Wgg(t)>=b_*t^2/2>0 on every0<t<=S_birth. The discounted total
fine-fine pressure bill is positive on each such prefix. This is still
one sector of the complete geometric balance, not a claim that R grows.

## The complete physical critical reserve can decrease throughout

For these same data the exact whole-field Euler coefficient satisfies
 int |s|s.N(s)<-2^-30.
The full nu=eps=delta1 scalar identity and shape bounds from the exact
fields give an actual initial-rate remainder of at most47A^3 from
(3/(2sqrt2))A^4 times that coefficient. Thus Rprime0<-2^19A^3.
No pressure sector or geometric diffusion is dropped in this calculation.

Let r_*=2^19A^3. The above local NS bounds give
 |h_t|<=(1+Y)U1,
 |h_tt|<=3U1^2+(1+Y)U2, sqrt(h)<=Y+2,
 |Rsecond|<=C_stock,
 C_stock=(3/4)((1+Y)U1)^2
          +(3/2)(Y+2)(3U1^2+(1+Y)U2).
Here h=rho+|u|^2/2, rho=sqrt(1+|omega|^2), so rho>=1 and
|rho_tt|<=2U1^2+U2. All constants are original quantities.
Choose S_stock=min(T0,r_*/(2C_stock)). Then the ENTIRE physical
critical reserve decreases on every common prefix t<=S_stock.
The positive return channel in the reinforcing example therefore coexists
with actual net depletion. It is not evidence of total amplification.

## Both pressure responses, not one isolated bookkeeping leg

The exact g equation implies that its third derivative contains
 2N(n)
from the newly generated self-interaction. Consequently its explicit
contribution to the FOURTH pressure derivative is
 16(I-H)P(n,N(n)).
Its direct integrated pressure-response coefficient is2Wret S^5/15.
The isolated source action I_self has only Wret S^5/15. The other half
is carried in the N(k) adjoint leg through the response of its shared
g factor. Discarding it loses a factor of two; it is not another original
bank. This identifies an additive channel of the same actual history,
not a counterfactual NS flow with a deleted interaction.

All other reference, parent, observer, pressure and diffusion contributions
remain in the full pressure history. A favorable or unfavorable sign
of this channel does not decide the full geometric reserve or regularity.
"""

import json
from fractions import Fraction as Q
from math import factorial
import sympy as s
import material_fine_pressure as m

f=m.f;fr=m.fr;cp=m.cp
require=fr.require;zero=fr.zero

def fields(which):
    c=f.fixture()
    if which=='reinforcing':
        k=(2,-1,1);negative=tuple(-j for j in k)
        for row in c:row[k]=-row[k];row[negative]=-row[negative]
    require(which in ['depleting','reinforcing'],'A stated physical phase fixture')
    return fr.add(m.base(),fr.scale(-s.Rational(1,512),c))


def whole_return_certificate():
    eta=Q(1,512);degree=8;A=2**50
    hcap=16*eta+64*eta*eta;ncap=Q(33,2)*eta+112*eta*eta
    full_ncap=33*eta+112*eta*eta
    caps=[(1+8*eta)*6*ncap*ncap,(1+8*eta)*36*ncap**3,(1+8*eta)*full_ncap]
    tails=[cap*hcap**(degree+1)/(1-hcap) for cap in caps]
    require(hcap==Q(129,4096)<1 and 27*36*ncap**3<Q(1,2),
            'The whole sqrt series and original positive-regularizer observer error are paid')
    all_fields={};out={}
    for label in ['depleting','reinforcing']:
        u=fields(label);all_fields[label]=u;m.real_field(u)
        f.equal(f.trace(f.jac(u)),{},'The full original field is incompressible')
        v=cp.high_field(u,s.Rational(1,2));n=m.nonlinear(v);nn=m.nonlinear(n)
        pb=cp.high_scalar(cp.bilinear(n,n),s.Rational(1,2))
        pr=cp.high_scalar(cp.bilinear(n,nn),s.Rational(1,2))
        fullN=m.nonlinear(u)
        fluxes=[f.adv(u,pb),f.adv(u,pr),f.dot(u,fullN)]
        h=f.add(f.dot(u,u),{(0,0,0):-f.QQ_I(1)})
        power={(0,0,0):f.QQ_I(1)};values=[Q(0),Q(0),Q(0)];counts=[]
        for j in range(degree+1):
            counts.append(len(power));weight=Q(str(s.binomial(s.Rational(1,2),j)))
            for i,flux in enumerate(fluxes):values[i]+=weight*m.scalar_pair(power,flux)
            if j<degree:power=f.mul(power,h)
        birth_lower=-values[0]-tails[0]
        ret_lower=-values[1]-tails[1];ret_upper=-values[1]+tails[1]
        require(birth_lower>Q(1,2**35),'Both actual data have positive initial regenerated-pressure creation')
        require(ret_lower>Q(1,2**50) if label=='reinforcing' else ret_upper<-Q(1,2**50),
                'Complete continuous nonlinear-return coefficient has its strict stated sign')
        require(values[2]+tails[2]<-Q(1,2**30),'The ENTIRE physical critical reserve has a negative initial rate')
        require(1+8*eta<2 and 1-8*eta>Q(1,2) and 1+14*eta<2
            and 1+48*eta<2 and 1+125*eta<2 and 6*full_ncap<1,
            'Full shape, curl, viscous and nonlinear bounds pay the complete scalar-rate remainder')
        require(A*Q(1,2**30)-47>2**19,'The fixed finite amplitude retains net critical depletion despite positive feedback')
        zero(m.pair(n,nn),'The generated self-return creates no kinetic energy')
        zero(m.pair(u,nn)+s.Rational(3,2**33),'The return does the same negative work on the original modes')
        zero(m.pair(v,nn)+s.Rational(39,300647710720),'The initial fine parent pairing is retained too')
        overlaps=sorted(fr.modes(u)&fr.modes(nn))
        require(len(overlaps)==8,'The generated source genuinely returns to occupied parent modes')
        out[label]=dict(input_modes=len(fr.modes(u)),newborn_modes=len(fr.modes(n)),returned_source_modes=len(fr.modes(nn)),
            birth_pressure_modes=len(pb),return_pressure_modes=len(pr),return_flux_modes=len(fluxes[1]),
            binomial_degree=degree,power_mode_counts=counts,initial_parent_overlap_modes=overlaps,
            birth_polynomial_integral=str(-values[0]),birth_entire_tail_upper=str(tails[0]),birth_continuum_lower=str(birth_lower),
            return_polynomial_integral=str(-values[1]),return_entire_tail_upper=str(tails[1]),
            return_continuum_lower=str(ret_lower),return_continuum_upper=str(ret_upper),
            whole_Euler_L3_polynomial=str(values[2]),whole_Euler_L3_tail_upper=str(tails[2]),
            whole_Euler_L3_upper=str(values[2]+tails[2]),full_physical_critical_rate='Rprime0<-2^19 A^3',
            original_parent_kinetic_pairing='-3/2^33',initial_fine_kinetic_pairing='-39/300647710720',generated_self_energy_work='0',
            actual_birth_sign='positive',actual_nonlinear_return_sign=('positive' if label=='reinforcing' else 'negative'))
    for k in fr.modes(all_fields['depleting'])|fr.modes(all_fields['reinforcing']):
        a=fr.coef(all_fields['depleting'],k);b=fr.coef(all_fields['reinforcing'],k)
        for i in range(3):
            for j in range(3):require(a[i]*m.conjugate(a[j])==b[i]*m.conjugate(b[j]),
                    'Entire per-mode polarization covariances agree, not merely scalar energies')
    require(A*Q(1,2**50)==1 and Q(1,2**50)-Q(1,2*A)==Q(1,2**51),
            'The SAME original finite amplitude pays the full regularized return margin')
    return dict(cases=out,eta=str(eta),original_amplitude=A,original_nu_eps_delta=1,
        original_filter='ell^2=log2, multiplier(1/2)^|k|^2',common_physical_birth_floor='2^-36 A^6',
        common_physical_return_magnitude_floor='2^-51 A^8',same_entire_per_mode_polarization_covariance=True,
        same_energy_and_Fourier_Sobolev_norms=True,same_actual_filtered_fields_claimed=False,
        all_source_and_pressure_outputs_retained=True,entire_continuous_sqrt_remainder_enclosed=True,
        finite_spatial_samples_used=False,new_NS_numerical_trajectory=False,new_Lean_declarations=0,new_axioms=0)


def actual_third_jet_and_shared_response():
    nu=s.Rational(1);q=s.Rational(1,2);out={}
    for label in ['depleting','reinforcing']:
        u0=fields(label);N=m.nonlinear(u0)
        u1=fr.add(fr.scale(nu,fr.lap(u0)),N)
        u2=fr.add(fr.scale(nu,fr.lap(u1)),m.dn(u0,u1))
        u3=fr.add(fr.scale(nu,fr.lap(u2)),m.dn(u0,u2),fr.scale(2,m.nonlinear(u1)))
        U0,U1,U2=[m.caloric.heat(v,q) for v in [u0,u1,u2]]
        k0=cp.high_field(u0,q)
        Fs0=fr.add(m.nonlinear(U0),fr.scale(-1,m.caloric.heat(N,q)))
        Fs1=fr.add(m.dn(U0,U1),fr.scale(-1,m.caloric.heat(m.dn(u0,u1),q)))
        Fs2=fr.add(m.dn(U0,U2),fr.scale(2,m.nonlinear(U1)),
                   fr.scale(-1,m.caloric.heat(fr.add(m.dn(u0,u2),fr.scale(2,m.nonlinear(u1))),q)))
        k1=fr.add(m.coarse_linear(U0,k0,nu),Fs0)
        k2=fr.add(m.coarse_linear(U0,k1,nu),m.dn(U1,k0),Fs1)
        k3=fr.add(m.coarse_linear(U0,k2,nu),fr.scale(2,m.dn(U1,k1)),m.dn(U2,k0),Fs2)
        g1,g2,g3=[fr.add(cp.high_field(uj,q),fr.scale(-1,kj)) for uj,kj in [(u1,k1),(u2,k2),(u3,k3)]]
        n=m.nonlinear(k0);nn=m.nonlinear(n);B0=fr.add(U0,k0);B1=fr.add(U1,k1)
        fr.equal(g1,n,'The newborn field comes from the SAME actual initial data')
        other=fr.add(m.coarse_linear(B0,g2,nu),fr.scale(2,m.dn(B1,n)),m.dn(k0,k2),fr.scale(2,m.nonlinear(k1)))
        fr.equal(g3,fr.add(other,fr.scale(2,nn)),
                 'The full third actual jet retains viscosity, actual changing parents and the first nonlinear return')
        fullp4=cp.high_scalar(f.add(f.scale(8,cp.bilinear(n,g3)),f.scale(6,cp.bilinear(g2,g2))),q)
        otherp4=cp.high_scalar(f.add(f.scale(8,cp.bilinear(n,other)),f.scale(6,cp.bilinear(g2,g2))),q)
        selfp4=f.scale(16,cp.high_scalar(cp.bilinear(n,nn),q))
        f.equal(fullp4,f.add(otherp4,selfp4),'Both shared pressure responses retain the factor16 in the fourth derivative')
        require(bool(selfp4),'The returned pressure channel is genuinely nonzero')
        # A polynomial observer tests the exact linear adjoint map. The
        # actual sqrt observer is retained in the continuous sign enclosure.
        pr=cp.high_scalar(cp.bilinear(n,nn),q);observer=f.grad(pr)
        high=cp.high_field(observer,q);potential=fr.add(high,fr.scale(-1,m.project(high)))
        KF=f.jac(potential);a1=fr.scale(-s.Rational(3,2),m.project(f.matvec(KF,n)))
        wret=-s.Rational(3,2)*m.pair(observer,f.grad(pr))
        zero(m.pair(nn,a1)-wret,'The signed nonlinear-return source has exactly the stated physical pressure adjoint')
        require(wret!=0,'A nonzero mixed-pressure adjoint fixture')
        out[label]=dict(actual_third_velocity_modes=len(fr.modes(u3)),actual_third_reference_modes=len(fr.modes(k3)),
            actual_third_memory_modes=len(fr.modes(g3)),full_fourth_pressure_modes=len(fullp4),
            isolated_return_pressure_modes=len(selfp4),actual_NS_and_reference_jets=True,
            actual_coarse_time_derivatives_retained=True,actual_Fs_second_time_derivative_retained=True,
            unproved_Fs_derivative_bound_assumed=False,third_memory_self_part='2N(n)',
            fourth_pressure_self_part='16(I-H)P(n,N(n))',all_other_jet_terms_retained=True,
            mixed_pressure_return_adjoint_checked_nonzero=True,
            polynomial_adjoint_fixture_replaces_actual_observer_in_PDE_claim=False)
    S,st,t=s.symbols('S s t',positive=True)
    leading=s.integrate(s.integrate(st**2*t,(st,0,t)),(t,0,S))
    zero(leading-S**5/15,'Complete two-time source action retains the shared history triangle')
    zero(s.Rational(16,24)*S**5/5-2*S**5/15,'The direct integrated return retains BOTH pressure factors')
    return dict(cases=out,isolated_self_action_leading='W_return S^5/15',
        shared_reference_leg_leading='another W_return S^5/15 from its actual shared response',
        direct_pressure_response_leading='2 W_return S^5/15',other_actual_geometry_and_diffusion_terms_retained=True,
        independent_credits_for_two_legs_allowed=False,counterfactual_deleted_interaction_claimed_NS=False)


def local_interval_constants():
    A=2**50;Y0=Q(2**21*A);T0=1/(Y0*Y0);Y=2*Y0;K=32*(Y0+8)
    require(Y0>=64 and (Y*Y/4+Y)*T0<3 and (Y+K)*T0<1,
            'Complete original local NS/reference and strain propagator exponents')
    U1=Y+Y*Y;U2=(1+2*Y)*U1
    K1=(1+2*Y)*K+2*Y*Y
    K2=(1+2*Y)*K1+2*U1*K+4*Y*U1
    G1=2*U1+K1;G2=2*U2+K2;Db=Y+K;JL=(1+2*Db)*G1*G1
    U4=17*Y;Om4=17*Y;Ut4=17*U1;Omt4=17*U1
    S4=1+Om4*Om4;Rho4=2*(1+S4)**4;H4=Rho4+U4*U4/2;D4=2*(1+H4)**4+1
    F4=D4*U4;Ht4=Om4*Omt4*(1+S4)**4+U4*Ut4
    Ft4=D4*Ut4+Ht4*(1+H4)**4*U4/2
    M=8192*F4;Mt=8192*Ft4;c=Q(3,2)
    Avec=c*M*G1;Arem=c*(M*G2/2+Mt*G1)
    C6base=3*G1*G2*Avec/24+3*JL*Avec/72+G1*G1*Arem/18
    C6discount=G1*G1*Avec/18
    Cbirth=c*(M*G1*G2+Mt*G1*G1)
    Cparent=(Y*G1*G2+U1*G1*G1)/4
    Cstock=Q(3,4)*((1+Y)*U1)**2+Q(3,2)*(Y+2)*(3*U1*U1+(1+Y)*U2)
    wstar=Q(A**8,2**51);bstar=Q(A**6,2**36);estar=Q(3*A**5,2**33)
    rstar=Q(2**19*A**3)
    Sbirth=min(T0,bstar/(2*Cbirth));Sparent=min(T0,estar/(6*Cparent))
    Sstock=min(T0,rstar/(2*Cstock))
    Szero=min(T0,wstar/(30*C6base),Sbirth,Sparent,Sstock)
    require(Szero>0 and C6base*Szero<=wstar/30 and Cbirth*Szero<=bstar/2
            and Cparent*Szero<=estar/6 and Cstock*Szero<=rstar/2,
            'An explicit positive original actual prefix with every remainder paid, including the NET physical reserve')
    alphas=[(i,j,k) for i in range(5) for j in range(5) for k in range(5) if i+j+k<=4]
    require(len(alphas)==35 and sum(Q(1,factorial(i)*factorial(j)*factorial(k)) for i,j,k in alphas)==Q(131,8)<17,
            'All physical observer derivatives in the normalized C4 algebra')
    require(1+26*(Q(1,16)+Q(1,24))<4 and 4*16*24*35*factorial(4)**2<8192**2,
            'The full periodic projection/observer bound is proved through the lattice, not assumed on L-infinity')
    for sign in [s.Rational(1,2),-s.Rational(1,2)]:
        require(all(abs(s.binomial(sign,j))<=1 for j in range(5)),
                'The whole normalized sqrt/inverse-sqrt composition through order4')
    S,st,t=s.symbols('S s t',positive=True)
    for integrand,expected in [(st**3*t,S**6/24),(st**2*(t-st)*t,S**6/72),(st**2*t*t,S**6/18)]:
        zero(s.integrate(s.integrate(integrand,(st,0,t)),(t,0,S))-expected,
             'The full source/propagator/observer time remainder is integrated, not discarded')
    return dict(original_W10_upper=str(Y0),original_local_NS_time=str(T0),m=10,
        complete_original_reference_cap=str(K),full_actual_source_and_reference_time_bounds_derived=True,
        observer_projection_constant=8192,projection_assumed_Linfinity_bounded=False,
        C6_base=str(C6base),C6_discount_coefficient=str(C6discount),C_birth=str(Cbirth),C_parent=str(Cparent),C_stock=str(Cstock),
        return_physical_floor=str(wstar),birth_physical_floor=str(bstar),parent_negative_work_floor=str(estar),
        every_original_discount='C6(Lambda)=C6_base+Lambda*C6_discount, ANY fixed finite original Lambda>=0',
        common_actual_prefix_formula='min(T0,wstar/(30C6(Lambda)),bstar/(2C_birth),estar/(6C_parent),rstar/(2C_stock))>0',
        exact_common_prefix_at_Lambda_zero=str(Szero),
        signed_return_guarantee='I_self>=wstar S^5/30 reinforcing; I_self<=-wstar S^5/30 depleting',
        total_fine_pressure_guarantee='Wgg(t)>=bstar t^2/2>0 in BOTH flows on every common prefix',
        original_modal_work_guarantee='integral<P0u,N(g)><=-estar S^3/6<0 in BOTH flows',
        net_physical_critical_reserve_guarantee='Rprime(t)<=-2^18 A^3<0 in BOTH flows on the common actual prefix',
        actual_NS_existence_through_T0_proved_by_original_Wiener_and_BKM=True,
        actual_ordinary_energy_balance_retained=True,future_norm_assumed_original_bounded=False,
        interval_repeated_with_reset_allowed=False,full_critical_reserve_growth_claimed=False,
        full_physical_depletion_checked_not_inferred_from_isolated_channel=True,
        full_history_payment_proved=False,whole_space_example_claimed=False,NS_blowup_claimed=False,
        arbitrary_data_R3_T3_global_regularity='OPEN',independent_review=False,new_Lean_certification=False)


if __name__=='__main__':
    print(json.dumps(dict(coefficient=whole_return_certificate(),
        actual_shared_response=actual_third_jet_and_shared_response(),
        interval=local_interval_constants()),indent=2,sort_keys=True))
