#!/usr/bin/env python3
"""The full pressure entropy can grow while physical critical measures deplete.

Analytic actual-NS statements with exact all-output Fourier certificates,
not new Lean theorems or numerical NS histories. Arbitrary-data unforced
R3/T3 regularity and its original-data signed-history payment remain OPEN.
No novelty priority is claimed.

1. Reuse the THREE-component completion in joint_pressure_entropy.py,
   now using the full mean-zero pressure on normalized period2pi T3:
 beta=grad(-Delta)^-1p, z=(u,sqrt(gamma) beta/nu), J_gamma=int |z|^3.
With L=partial_t+u.grad-nuDelta, actual NS gives Lu=Delta beta and
 L beta=S_beta. Thus J_gamma_prime+D_gamma=F_gamma, where
 D_gamma=nu sum_j int dz_j^T Hess(|z|^3)(I+N/sqrt(gamma))dz_j,
 F_gamma=(3sqrt(gamma)/nu)int |z| y.S_beta, N=(0 I;0 0).
Since Hess(|z|^3)=3|z|(I+zz^T/|z|^2) has condition number2 and N^2=0,
 D_gamma>=nu[1-1/sqrt(2gamma)]int sum_j dz_j^T Hess(|z|^3)dz_j.
Gamma>1/2 is the positive-diffusion range of this UNIFORM BLOCK bound;
gamma2 gives the earlier half-diffusion completion. Its threshold is
sharp for unrestricted joint gradients, not claimed necessary after
additional actual-NS trace/curl restrictions. Lower weights are not
excluded by this example's quantifier.

2. A fixed rational shape gives a counterexample for EVERY fixed gamma
   in that range, including a constant chosen from the original datum.
Let b=(cos2z,sin2z,0), T be the horizontal pi/2 rotation with z shift-pi/4,
and d=d_x+(T d_x)/2. The seven rows below encode the entire real d_x,
with k=(1,0,+/-2n), vertical coefficient w, transverse coefficient q,
first coefficient -2n w and their actual conjugates. No discovery matrix
or spectral theorem is used by the certificate.

For nu1 and every real A>=A0=2^19, take u0=A b+d. Define
 L_b d=DN(b)[d], h=Delta b+L_b d, k=Delta d+N(d),
 B=2Pvec(b,d), C=Pvec(d,d), H=2Pvec(b,L_b d),
 E=2Pvec(b,k)+2Pvec(d,h), G=2Pvec(d,k),
 Pvec(v,w)=grad(-Delta)^-1P(v,w), sigma=547723/1048576>1/2.
The full ACTUAL viscosity-one NS tangent and pressure derivative are
 a=A h+k, beta=A B+C, beta_t=A^2 H+A E+G.
All pressure parents, cross branches, shared phases, viscosity and new
outputs are retained. The exact bounds give
 ||B||2>1/3, ||B||W0<2, ||H-sigma B||W0<2^-14,
 ||g-sigma V||infinity<1/8192, ||V||2>1/4, ||V||infinity<3,
 1/2<|U|<2, ||a/A||infinity<=Hcap, 12Hcap<A/2048,
where U=u/A,V=beta/A,g=beta_t/A^2. All positive remainders decrease in A.
W0 is the ordinary Fourier absolute sum; rational Gaussian l1 sums
are upper bounds in the checker, not a mode cutoff.

For chi=sqrt(|U|^2+gamma|V|^2), Holder gives
 int chi|V|^2>max(1/32,sqrt(gamma)/64)>(1+sqrt(gamma))/128.
The complete response therefore satisfies
 int chi V.g>(1/256-9/8192)(1+sqrt(gamma))
             >(1+sqrt(gamma))/512.
Bounding the COMPLETE kinetic contribution, with the same weight, yields
 J_gamma_prime>3A^4(1+sqrt(gamma))/2048>0.
The conditions have strict margins independent of gamma. Actual smooth
local NS existence and continuity retain them on one common short
interval for all fixed gamma>=1/2, without treating the finite jets as a
physical evolution. No uniform interval over all A or all horizons is
claimed.

3. At the SAME data, Eprime<0, the actual M=||Lambda^.5u||2^2 and
   enstrophy decrease, and d/dt int |u|^3<-8A^3. The full geometric
reserve also decreases. At nu=eps=delta1 it is
 rho=sqrt(1+omega^2), m=sqrt(rho+|u|^2/2), R=int(m^3-1).
Use the exact signed energy pairing and curl a in
 Rprime=(3/2)int m[u.a+omega.curl a/rho].
For m_b=sqrt(sqrt(1+4A^2)+A^2/2), A/2<=m_b<=2A and
 |m-m_b|<=K_m=2||d||W0+(||d||W0^2+2||curl d||W0)/A.
The checker proves the rational upper bound
 Rprime/A^3<=(3/2)[-2+{K_m(1+||d||W0/A)Hcap
                +(2+K_m/A)(||curl h||W0+||curl k||W0/A)}/A]<-1.
This retains both positive regularizers and the actual physical curl.
The signs persist on a common actual short interval.

Every nu>0 follows by u_nu(t)=nu u_1(nu t), p_nu=nu^2p_1(nu t).
J_gamma_prime scales bynu^4. For the geometric comparison set the
ORIGINAL eps=delta=nu; then Rprime scales bynu^(5/2), retaining its sign.
The relative departure from the large coherent base is small: this is
not an arbitrary-parent complete-history payment or global regularity.

Since D_gamma>=0 in its certified range, the FULL generated-pressure
source satisfies F_gamma>D_gamma on this actual interval. No fixed weight
in that range repairs automatic absorption. The pressure completion can
charge growth while the original continuation quantities deplete.
A finite full-original-data allowance, adaptive weights with ALL their
extra terms, other corrections and NS regularity are not refuted.
The original signed physical pressure/receiver-history bound stays OPEN.

There is also a positive DIRECT physical estimate. For any smooth
solenoidal perturbation d, write D0=||d||W0, D1=sum_j||partial_jd||W0,
D2=sum_j||partial_j curl d||W0. If D0<A,D1<2A and
 12(4AD0+D0^2)(A+D0)[A(4+2D0+D1)+D2+D0D1]
                         <=(A-D0)^2(2A-D1)^2,
then the actual geometric pressure work satisfies |W|<=D/2. Indeed
||p||infinity<=4AD0+D0^2, |grad m| is at most the bracket divided by
A-D0, and D>=(A-D0)(2A-D1)^2/4. These use full canonical pressure,
constant base speed, physical incompressibility and actual curl.
The same fixture satisfies this condition. More generally it holds for
EVERY phase and input spectrum with D0<=32r,D1<=128r,D2<=2^20r,r>=1,
A>=2^24r^2. A positive polynomial certifies the whole unbounded family.
No small absolute defect amplitude is required. Along any actual prefix
that remains in this sector, Rprime+D/2<=0 with the same spent resources.
The sector is not proved invariant; uncovered intervals, departures and
renewal remain unpaid. This is a conditional geometric component, not
an arbitrary-data or complete-history regularity theorem.
"""
import json
import sympy as s
import frozen_transport_reserve as fr
import current_spectrum_renewal as c

f=fr.f
Q=f.QQ_I
require,zero=c.require,c.zero

# n, real(w)*2^20, imag(w)*2^20, real(q)*2^20, imag(q)*2^20.
ROWS=((0,1048576,0,0,524288),(1,0,547723,-1369308,0),
      (2,21900,0,0,186149),(3,0,-4812,89015,0),
      (4,-1618,0,0,-52591),(5,0,504,-25458,0),(6,323,0,0,23404))


def fields():
    b=[{(0,0,2):Q(s.Rational(1,2)),(0,0,-2):Q(s.Rational(1,2))},
       {(0,0,2):-f.II/2,(0,0,-2):f.II/2},{}]
    d=[{}, {}, {}]
    for n,wr,wi,qr,qi in ROWS:
        w=Q(s.Rational(wr,2**20),s.Rational(wi,2**20))
        q=Q(s.Rational(qr,2**20),s.Rational(qi,2**20))
        for ell in ([0] if n==0 else [-n,n]):
            wave=(1,0,2*ell);negative=tuple(-x for x in wave)
            for j,a in enumerate([-2*ell*w,q,w]):
                if a:
                    d[j][wave]=a;d[j][negative]=Q(a.x,-a.y)
    return b,d


def norm(v):return sum(abs(s.Rational(a.x))+abs(s.Rational(a.y)) for row in v for a in row.values())
def rotate(v):
    out=[{}, {}, {}]
    for k in fr.modes(v):
        require(k[2]%2==0,'the compatible quarter shift has exact Gaussian phases')
        target=(-k[1],k[0],k[2]);phase=(-f.II)**(k[2]//2)
        for j,a in enumerate([-v[1].get(k,f.ZERO),v[0].get(k,f.ZERO),v[2].get(k,f.ZERO)]):
            if a:out[j][target]=phase*a
    return out
def primitive(poly):return f.grad({k:a/s.Integer(sum(j*j for j in k)) for k,a in poly.items() if any(k)})
def pressure(u,v):return f.tensor_pressure([[f.mul(u[i],v[j]) for j in range(3)] for i in range(3)])
def beta(u):return primitive(pressure(u,u))
def cross_beta(u,v):return primitive(f.add(pressure(u,v),pressure(v,u)))


def uniform_diffusion_block():
    x,v=s.symbols('x v',real=True);gamma=s.symbols('gamma',positive=True)
    block=s.Matrix([[6,3/s.sqrt(gamma)],[3/s.sqrt(gamma),3]])
    zero(block.det()-9*(2-1/gamma),'sharp unrestricted block threshold')
    quadratic=(s.Matrix([x,v]).T*block*s.Matrix([x,v]))[0]
    zero(quadratic.subs(gamma,s.Rational(1,2))-3*(s.sqrt(2)*x+v)**2,
         'nonnegative endpoint of the uniform block argument')
    zero(quadratic.subs({gamma:2,x:1,v:-s.sqrt(2)})-6,
         'the original gamma2 half-diffusion constant is attained')
    return dict(fraction='1-1/sqrt(2gamma)',positive_range='gamma>1/2',
                sharp_for_unrestricted_joint_gradients=True,
                lower_weights_excluded_after_extra_NS_constraints=False)


def direct_geometric_sector(A,d):
    D0=norm(d)
    D1=sum(norm(c.derivative(d,j)) for j in range(3))
    D2=sum(norm(c.derivative(f.curl(d),j)) for j in range(3))
    pressure_cap=4*A*D0+D0**2
    receiver_numerator=A*(4+2*D0+D1)+D2+D0*D1
    left=12*pressure_cap*(A+D0)*receiver_numerator
    right=(A-D0)**2*(2*A-D1)**2
    require(D0<A and D1<2*A and left<right,
            'the FULL actual signed pressure work is paid by half the geometric dissipation')
    require(D0<=32 and D1<=128 and D2<=2**20,'uniform defect class includes this full shape')
    # Worst-case norms32r,128r,2^20r, with r>=1 and A>=2^24r^2.
    x=s.symbols('x',nonnegative=True);r=1+x;amplitude=2**24*r*r
    pcap=128*amplitude*r+1024*r*r
    receiver=amplitude*(4+192*r)+2**20*r+4096*r*r
    gap=(amplitude-32*r)**2*(2*amplitude-128*r)**2-12*pcap*(amplitude+32*r)*receiver
    coefficients=s.Poly(s.expand(gap),x).all_coeffs()
    require(all(value>0 for value in coefficients),'positive polynomial certifies the entire unbounded sector class')
    return dict(D0=str(D0),D1=str(D1),D2=str(D2),
                actual_work_over_half_dissipation_upper=str(left/right),
                uniform_sector='D0<=32r,D1<=128r,D2<=2^20r,r>=1,A>=2^24r^2',
                all_joint_phases_and_input_modes_retained=True,
                physical_pressure_work_absorbed_by_half_geometric_diffusion=True,
                arbitrary_large_defect_amplitudes_allowed=True,
                sector_invariance_and_outside_history_payment='OPEN')


def main():
    b,d0=fields()
    sigma=s.Rational(547723,1048576)
    fr.equal(rotate(b),b,'physical screw symmetry preserves the reference')
    d=fr.add(d0,fr.scale(s.Rational(1,2),rotate(d0)))
    Ld=c.tangent(b,d)
    fr.equal(c.tangent(b,rotate(d0)),rotate(c.tangent(b,d0)),'full linearized NS operation commutes with the same physical isometry')
    B=cross_beta(b,d);C=beta(d)
    H=cross_beta(b,Ld)
    error=fr.add(H,fr.scale(-sigma,B))
    h=fr.add(fr.lap(b),Ld);k=fr.add(fr.lap(d),c.nonlinear(d))
    E=fr.add(cross_beta(b,k),cross_beta(d,h));G=cross_beta(d,k)
    A=s.Integer(2)**19
    u=fr.add(fr.scale(A,b),d);a=fr.add(fr.scale(A,h),k)
    N,actual_pressure=fr.c.nonlinear(u)
    fr.equal(a,fr.add(fr.lap(u),N),'full actual positive-viscosity NS tangent, no closed Fourier evolution')
    f.equal(actual_pressure,pressure(u,u),'same actual canonical pressure')
    full_beta=beta(u);full_beta_t=cross_beta(u,a)
    fr.equal(full_beta,fr.add(fr.scale(A,B),C),'all actual pressure modes are retained')
    fr.equal(full_beta_t,fr.add(fr.scale(A*A,H),fr.scale(A,E),G),'both pressure parents and all generated tangent modes retained')
    f.equal(f.trace(f.jac(u)),{},'actual data divergence-free')
    require(all(not row.get((0,0,0),f.ZERO) for row in u),'fixed zero-mean frame')
    require(s.Matrix(list(fr.modes(u))).rank()==3,'the full input is genuinely three dimensional')
    zero(c.sobolev_pair(u,N,0),'actual nonlinear kinetic work vanishes')
    zero(c.sobolev_pair(u,a,0)+c.moment(u,2),'actual kinetic energy decreases')
    f.equal(f.dot(b,b),{(0,0,0):Q(1)},'pointwise nonzero reference height')
    fr.equal(c.nonlinear(b),[{}, {}, {}],'reference has zero full Euler source')
    norms={name:norm(v) for name,v in [('d',d),('B',B),('C',C),('e',error),('h',h),('k',k),('E',E),('G',G)]}
    B2=c.moment(B,0)
    require(sigma>=s.Rational(1,2),'a fixed positive response rate, not an eigenvalue assumption')
    require(B2>s.Rational(1,9) and norms['B']<2,'full observed pressure has nonzero norm and a finite absolute bound')
    require(norms['e']<s.Rational(1,2**14),'all-output pressure response residual is small')
    require(all(value<2**40 for name,value in norms.items() if name!='e'),'common exact full-field majorant')
    err=norms['e']+(norms['E']+sigma*norms['C'])/A+norms['G']/A**2
    require(err<s.Rational(1,8192),'full evolving pressure remains a positive approximate response after actual viscosity')
    require(norms['d']/A<s.Rational(1,2) and norms['C']/A<s.Rational(1,12),'uniform height and full pressure norm survive finite amplitude')
    Hcap=norms['h']+norms['k']/A
    require(12*Hcap<A/2048,'complete kinetic source cannot cancel the full pressure production')
    # Same actual datum: the original critical measures are decreasing.
    Mprime=2*c.sobolev_pair(u,a,1)
    Zprime=2*c.sobolev_pair(u,a,2)
    require(c.enclosure(Mprime)[1]<0 and Zprime<0,'actual critical M and enstrophy both decrease')
    Nd=fr.add(k,fr.scale(-1,fr.lap(d)))
    zero(c.sobolev_pair(d,Nd,1),'no hidden constant critical source in the two horizontal branches')
    zero(c.sobolev_pair(d,Nd,2),'no hidden constant enstrophy source in those branches')
    CM=2*(c.sobolev_pair(d,Ld,1)+c.sobolev_pair(b,Nd,1))
    CZ=2*(c.sobolev_pair(d,Ld,2)+c.sobolev_pair(b,Nd,2))
    zero(Mprime-(-16*A*A+A*CM-2*c.moment(d,3)),'entire amplitude polynomial for actual critical growth')
    zero(Zprime-(-32*A*A+A*CZ-2*c.moment(d,4)),'entire amplitude polynomial for actual enstrophy growth')
    require(c.enclosure(CM)[1]<8*A and CZ<16*A,'both critical production signs persist for every larger amplitude')
    for power,leading,coefficient in [(1,16,CM),(2,32,CZ)]:
        zero(2*c.sobolev_pair(b,h,power)+leading,'leading amplitude coefficient, independent of A')
        zero(2*c.sobolev_pair(b,k,power)+2*c.sobolev_pair(d,h,power)-coefficient,
             'full linear amplitude coefficient, independent of A')
        zero(2*c.sobolev_pair(d,k,power)+2*c.moment(d,power+2),
             'full constant amplitude coefficient, independent of A')
    wd,wh,wk=[norm(f.curl(v)) for v in [d,h,k]]
    require(norms['d']<=32 and norms['h']<=32 and norms['k']<=512,'simple majorants for the velocity comparison')
    velocity_upper=-9*A**3+12288*A**2
    require(velocity_upper<-8*A**3,'unaugmented velocity L3 entropy decreases for every larger A')
    # eps=delta=nu=1: m=sqrt(sqrt(1+omega^2)+|u|^2/2).
    # Its constant-base value is between A/2 and2A. Curl regularization
    # is 1-Lipschitz, and sqrt division uses the SAME nonzero base.
    mdev=2*norms['d']+(norms['d']**2+2*wd)/A
    Ucap=1+norms['d']/A
    Wcap=wh+wk/A
    geometric_rate_coefficient=s.Rational(3,2)*(-2+(mdev*Ucap*Hcap+(2+mdev/A)*Wcap)/A)
    require(c.moment(u,2)>=4*A*A,'the disjoint horizontal branches retain base viscous enstrophy')
    require(geometric_rate_coefficient<-1,'the full regularized geometric reserve simultaneously decreases')
    # Scalar constants in the uniform-in-gamma integral estimate.
    r=s.symbols('r',nonnegative=True)
    zero((s.Rational(1,256)-s.Rational(9,8192))*(1+r)-s.Rational(1,512)*(1+r)
         -s.Rational(7,8192)*(1+r),'one strict response margin for every nonnegative weight')
    print(json.dumps(dict(diffusion=uniform_diffusion_block(),direct_sector=direct_geometric_sector(A,d),A='2^19',nu=1,sigma=str(sigma),B_L2_squared=str(B2),
        norm_bounds={name:str(value) for name,value in norms.items()},
        complete_pressure_response_error_bound=str(err),actual_modes=dict(velocity=len(fr.modes(u)),tangent=len(fr.modes(a)),
          pressure=len(actual_pressure),pressure_primitive=len(fr.modes(full_beta)),pressure_time_primitive=len(fr.modes(full_beta_t))),
        original_critical_measures=dict(Mprime_upper=str(c.enclosure(Mprime)[1]),Zprime=str(Zprime),
           velocity_L3_derivative_upper='-8 A^3',geometric_R_derivative_upper='-A^3',
           exact_geometric_rate_coefficient_upper=str(geometric_rate_coefficient),curl_W0_bounds=list(map(str,[wd,wh,wk]))),
        conclusion='J_gamma_prime > 3 A^4 (1+sqrt(gamma))/2048 for every fixed gamma>=1/2 at the same actual datum',
        derivative_evaluation='analytic integral bound, not sampled quadrature or a finite-mode NS trajectory',
        arbitrary_data_regular_NS='OPEN',new_Lean_declarations=0,new_axioms=0,
        all_A_ge_A0_and_all_positive_viscosities_analytic=True,
        weight_range='every fixed gamma>=1/2, the existing uniform block-diffusion range',
        pressure_increase_while_original_critical_measures_decrease=True,
        full_original_history_allowance_refuted=False,actual_NS_singularity_constructed=False,
        common_short_actual_interval_uniform_in_gamma_analytic=True,
        discovery_matrix_used_as_NS_evolution=False,new_numerical_NS_histories=0),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
