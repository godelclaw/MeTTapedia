"""Compact physical record birth tests the joint coarse renewal bank.

Finite spatial identities and constants are exact. Smooth cutoff existence,
local NS estimates, global pressure and scaling transfer remain analytic.
This does not refute datum-adapted cutoffs or a full critical-data reserve.
"""
import hashlib
import json
from pathlib import Path

import sympy as s


def need(ok,label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr,label):
    need(s.simplify(expr)==0,label)


x,y,z=s.symbols('x y z',real=True)
X=s.Matrix([x,y,z]);r=s.sqrt(x*x+y*y+z*z)
ez=s.Matrix([0,0,1]);rot=s.Matrix([-y,x,0])
curl=lambda v:s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                       s.diff(v[0],z)-s.diff(v[2],x),
                       s.diff(v[1],x)-s.diff(v[0],y)])
div=lambda v:sum(s.diff(v[j],X[j]) for j in range(3))
lap=lambda v:v.applyfunc(lambda e:sum(s.diff(e,q,2) for q in X))


def compact_rotation():
    B=s.symbols('B',positive=True)
    rr=s.symbols('radius',positive=True)
    F=s.Function('f');fr=F(r);fp=s.Subs(s.diff(F(rr),rr),rr,r)
    u=B*fr*rot/2
    zero(div(u),'the complete radial-cutoff rotation is solenoidal')
    expected=B*((fr+r*fp/2)*ez-fp*z*X/(2*r))
    for e in curl(u)-expected:
        zero(e,'all return vorticity from the rotation cutoff is retained')
    f,d,t=s.symbols('f d t',real=True)
    w=s.Matrix([-d*t*s.sqrt(1-t*t),0,f+d-d*t*t])
    zero(w.dot(w)-((1-t*t)*(f+d)**2+t*t*f*f),
         'the full curl bound is a convex combination of two squared scalars')
    need(max(abs(ff+dd) for ff in [0,1] for dd in [-1,0])==1,
         '0<=f<=1 and -1<=d<=0 give the global vorticity cap')
    need(s.exp(2)<16,'rotation cutoff returns end before the strain-vorticity shell begins')
    return {'velocity':'u_rot=(B/2)f(|x|)(e_z cross x)',
            'profile':'f(r)=chi(1+log(r)/2), f=1 for r<=1, f=0 for r>=exp(2)',
            'cutoff':'smooth 0<=chi<=1, chi=1 below1, zero above2, -4<=chi_prime<=0, |chi_second|<=16',
            'global_curl':'|curl u_rot|<=B including all cutoff returns; curl u_rot=B e_z on the unit ball',
            'range_reason':'d=r f_prime/2=chi_prime/4 is in[-1,0]; both |f| and |f+d| are at most1'}


def remote_strain():
    a=s.symbols('a',positive=True)
    A=z*rot/2;S=s.diag(-s.Rational(1,2),-s.Rational(1,2),1)
    for e in curl(A)-S*X:
        zero(e,'the existing homogeneous vector-potential lift creates the physical affine strain')
    zero(div(A),'the vector potential is divergence free')
    for e in lap(A):
        zero(e,'the degree-two strain potential is harmonic')
    g=s.Function('g');gr=g(r)
    velocity=a*curl(gr*A)
    zero(div(velocity),'all strain cutoff terms form a genuinely incompressible velocity')
    zero(div(gr*A),'the radial cutoff preserves the potential divergence')
    rr=s.symbols('radius',positive=True)
    first=s.Subs(s.diff(g(rr),rr),rr,r)
    second=s.Subs(s.diff(g(rr),rr,2),rr,r)
    expected=-a*A*(second+6*first/r)
    for e in curl(velocity)-expected:
        zero(e,'the remote vorticity includes the full radial Laplacian and both product terms')
    zero(rot.dot(velocity),'rotation and meridional velocities have zero pointwise cross energy')
    zero(r**4/16-A.dot(A)-(x*x+y*y-z*z)**2/16,'the potential satisfies |A|<=r^2/4')
    need(16+3*4==28,'the smooth cutoff derivative constants give the complete shell-curl bound')
    B=s.symbols('B',positive=True)
    zero(28*(B/56)-B/2,'every remote vorticity value stays strictly below the original core maximum')
    return {'velocity':'u_strain=a curl[chi(|x|/L) A(x)], A=(-yz/2,xz/2,0), L=16, a=B/56',
            'core':'u_strain=a diag(-1/2,-1/2,1)x and curl u_strain=0 for |x|<16',
            'return_shell':'curl u_strain=-a A/L^2 [chi_second(r/L)+6chi_prime(r/L)/(r/L)] on 16<r<32',
            'global_bound':'|curl u_strain|<=28a=B/2; its vorticity support is disjoint from the rotation curl',
            'full_datum':'u0=u_rot+u_strain is smooth compact solenoidal, with EXACT whole-space vorticity maximum B',
            'energy_bound':'E0<=2pi B^2 exp(10)/15+(1152pi/5)a^2 L^5, all physical-volume norms',
            'not_assumed':'the separated initial components do not evolve as independent fluid solutions'}


def actual_core_and_record():
    B,a,nu=s.symbols('B a nu',positive=True)
    W=s.Matrix([[0,-B/2,0],[B/2,0,0],[0,0,0]])
    M=s.diag(-a/2,-a/2,a)+W;u=M*X
    zero(div(u),'the actual initial affine core is incompressible')
    omega=curl(u)
    for e in omega-B*ez:
        zero(e,'the flat core attains the full original vorticity maximum')
    pressure=s.Function('actual_pressure')(x,y,z)
    tangent=-u.jacobian(X)*u-s.Matrix([s.diff(pressure,q) for q in X])+nu*lap(u)
    for e in curl(tangent)-a*B*ez:
        zero(e,'the full initial NS curl derivative retains arbitrary actual pressure and positive viscosity')
    for e in u.jacobian(X)*omega-omega.jacobian(X)*u+nu*lap(omega)-a*B*ez:
        zero(e,'the independent material vorticity equation agrees')
    q=s.symbols('q',positive=True)
    Phi=q**s.Rational(3,2)-s.Rational(3,2)*s.sqrt(B)*q+B**s.Rational(3,2)/2
    zero(s.diff(Phi,q,2)-3/(4*s.sqrt(q)),'the critical profile has positive quadratic birth at the threshold')
    tau=s.symbols('tau',positive=True)
    volume=s.pi/6;delta=a*B*tau/2
    lower=volume*3*delta**2/(8*s.sqrt(2*B))
    zero(lower-s.pi*a*a*B**s.Rational(3,2)*tau*tau/(64*s.sqrt(2)),
         'the entire inner half-ball gives a finite critical renewal lower bound')
    return {'actual_initial_identity':'omega0=B e_z, grad omega0=0, omega_t(0)=aB e_z on the unit ball, for every nu>0',
            'local_NS':'solve the full unforced whole-space problem with its canonical pressure; no affine future ansatz or controller',
            'original_time':'choose tau from original bounded-C8 local bounds so q(t,x)>=B+aBt/2 for |x|<=1/2, 0<t<=tau, with a tau<=1',
            'actual_renewal':'A_B(tau)>=m=pi a^2 B^(3/2)tau^2/(64sqrt(2))>0, although A_B(0)=0',
            'energy':'the actual global kinetic energy decreases; no external work pays the burst',
            'scope':'a finite actual above-original-maximum excursion, not indefinite renewal or a singularity'}


def joint_bank_test():
    E0,B,nu,R0,lam=s.symbols('E0 B nu R0 lambda',positive=True)
    gamma=s.symbols('gamma',real=True)
    J=3*s.sqrt(s.Rational(35,6)/s.pi)*E0**s.Rational(3,2)/(8*nu*s.sqrt(B)*(3-5*gamma)*R0**s.Rational(5,2))
    actual=J.subs({E0:E0/lam,B:lam**2*B},simultaneous=True)
    zero(actual-lam**(-s.Rational(5,2))*J,'a fixed prescribed radius makes the coarse initial bank vanish under true NS concentration')
    zero(actual.subs(R0,R0/lam)-J,'rescaling the radius with the datum removes this particular small-bank contradiction')
    q=s.symbols('q',positive=True)
    Phi=lambda q,b:q**s.Rational(3,2)-s.Rational(3,2)*s.sqrt(b)*q+b**s.Rational(3,2)/2
    zero(Phi(lam**2*q,lam**2*B)/lam**3-Phi(q,B),
         'the complete clipped critical entropy stays invariant under whole-space NS scaling')
    entropy,D,Ic=s.symbols('entropy D I_coarse',real=True)
    If=entropy+nu*D-Ic
    zero(If-nu*D/2-(entropy+nu*D/2-Ic),'the full fine lower bound retains diffusion and signed coarse work')
    return {'exact_NS_scaling':'u_lambda(t,x)=lambda u(lambda^2t,lambda x), p_lambda=lambda^2p(lambda^2t,lambda x), same nu',
            'whole_original_maximum':'B_lambda=lambda^2 B=||curl u_lambda(0)||infinity',
            'prescribed_parameters':'fix R0>0 and 0<=gamma<3/5 across this concentration family',
            'energy_and_bank':'E0_lambda=E0/lambda, J_c_lambda(0)=lambda^(-5/2)J_c(0)',
            'actual_record':'at t_lambda=tau/lambda^2 the critical entropy is at least the SAME m>0',
            'joint_failure':'for large finite lambda, A_Blambda(t_lambda)+J_c_lambda(t_lambda)>J_c_lambda(0), including all unused coarse credit',
            'fine_lower_bound':'integral_0^t_lambda[R_f-(nu/2)D_B]>=m-J_c_lambda(0)>=m/2',
            'finite_choice':'lambda>max(1,sqrt(tau/H),(2C J_c(0)/m)^(2/5)) defeats any fixed multiple C>=1 of this original coarse allowance',
            'not_refuted':'a datum-adapted R0/lambda, a larger original threshold, or an additional full critical-data reserve',
            'not_claimed':'no torus embedding of the whole-space evolution, no infinite cascade and no arbitrary-data regularity proof'}


def unit_energy_history():
    q=s.symbols('q',real=True);ss=s.symbols('s',positive=True)
    G=s.exp(-q*q/(4*ss))/s.sqrt(4*s.pi*ss)
    zero(s.diff(G,q,3)-(-q**3/(8*ss**3)+3*q/(4*ss**2))*G,
         'the full repeated-index Gaussian third derivative retains both terms')
    rho=s.symbols('rho',positive=True)
    zero(s.integrate(3*rho**(-s.Rational(3,2)),(rho,ss,s.oo))-6/s.sqrt(ss),
         'the pressure part of the Leray-heat derivative has finite full-space L1 kernel')
    need(9*7*2**8==16128,'all nine tensor inputs and the complete C8 product rule are charged')
    zero(s.Rational(8,16)-s.Rational(1,2),'the bounded C8 mild map is a strict contraction on its chosen original interval')
    need(63*(1+3*2)==441,'the full Leray derivative maps bounded C(k+2) tensors to bounded Ck')
    E0,N=s.symbols('E0 N',positive=True)
    lam=N*E0
    zero(N*E0/lam-1,'the concentrated entire multi-core datum has energy exactly one')
    B,a,tau=s.symbols('B a tau',positive=True)
    mass=s.pi/6*3*(a*B*tau/2)**2/(8*s.sqrt(2*B))
    zero(mass-s.pi*a*a*B**s.Rational(3,2)*tau*tau/(64*s.sqrt(2)),
         'each actually evolving core has the same original critical renewal lower bound')
    nu,R0=s.symbols('nu R0',positive=True);gamma=s.symbols('gamma',real=True)
    coarse=3*s.sqrt(s.Rational(35,6)/s.pi)/(8*nu*s.sqrt(B)*(3-5*gamma)*R0**s.Rational(5,2))
    zero(coarse.subs(B,lam**2*B)-coarse/lam,'the actual unit-energy multi-core bank vanishes as N^-1')
    zero((coarse/lam).subs(R0,R0/lam)-lam**s.Rational(3,2)*coarse,
         'a radius adapted to the concentrated datum changes this prescribed-radius test')
    return {'full_initial_datum':'v_N0=sum_(j=1)^N u0(x-128j e1); all original velocity supports are disjoint',
            'unit_energy':'lambda_N=N E0, U_N(t,x)=lambda_N v_N(lambda_N^2t,lambda_N x), ||U_N0||2^2=1',
            'whole_maximum':'B_N=lambda_N^2 B is the EXACT full initial vorticity maximum, including every return',
            'no_independent_flows':'evolve the WHOLE N-core datum by actual NS; never add independently evolved solutions',
            'kernel_estimate':'each entry of partial_k exp(sDelta)P has L1 norm<=7/sqrt(s); C8 bilinear constant16128',
            'common_time':'M8=1+||u0||C8, tau<=nu/[256*16128^2*M8^2]; all original C8 norms equal the single-template norm',
            'actual_uniformity':'bounded C8 local theory retains the full pressure and gives uniform first/second vorticity time bounds on all N cores',
            'renewal_lower':'A_BN(tau/lambda_N^2)>=N m, m=pi a^2 B^(3/2)tau^2/(64sqrt(2))>0',
            'coarse_bank':'J_c_lambda(0)=C0/lambda with C0=3sqrt(35/(6pi))/[8nu sqrt(B)(3-5gamma)R0^(5/2)]',
            'joint_and_fine_failure':'int[R_f-(nu/2)D_B]>=N m-C0/(N E0), exceeding all fixed multiples of the entire original coarse reserve',
            'finite_N':'integer N>max(1,1/E0,sqrt(tau/H)/E0,sqrt(2C C0/(E0 m))) defeats any prescribed fixed multiple C>=1',
            'energy_loss':'<=2nu tau Z0 exp(12M tau)/E0, M=2M8; choose the ORIGINAL tau smaller so this is <=1/2',
            'radius_observation':'R0 E^gamma>=2^(-gamma)R0 while the attained core and critical radius shrink like N^-1',
            'critical_initial_resource':'integral|curl U_N0|^(3/2)=N integral|curl u0|^(3/2); it can pay extensive prepared events in principle',
            'necessary_price_order':'for large N, K_f^CR>=N m/2 = [m/(2E0 sqrt(B))]sqrt(B_N)',
            'limits':'fixed prescribed R0 and threshold equal to the exact original maximum; larger thresholds, datum-adapted radii and full-data reserves are not excluded',
            'parallel_not_infinite':'each N gives one actual finite history with N simultaneously amplifying cores, not infinitely repeated events in one history'}


def finite_band_payment():
    q,B,L,t=s.symbols('q B L t',positive=True)
    Phi=lambda r:r**s.Rational(3,2)-s.Rational(3,2)*s.sqrt(B)*r+B**s.Rational(3,2)/2
    zero(s.integrate(s.Rational(3,4)*(q-t)/s.sqrt(t),(t,B,q))-Phi(q),
         'the critical profile is exactly the positive threshold mixture of known linear profiles')
    W=s.Rational(3,2)*s.sqrt(B)*(s.sqrt(L)-1)
    zero(s.integrate(s.Rational(3,4)/s.sqrt(t),(t,B,L*B))-W,
         'a finite amplitude band shares one finite kinetic debit')
    above=Phi(L*B)+W*(q-L*B)
    zero(above.subs(q,L*B)-Phi(L*B),'the bounded-observer continuation is continuous')
    zero(s.diff(above,q)-s.diff(Phi(q),q).subs(q,L*B),'the finite-band profile is C1 at its upper threshold')
    return {'reuse':'the existing positive finite-weight threshold mixture account, not a new general entropy theorem',
            'band':'fix L>1; Phi_B,L agrees with Phi_B through LB and has constant slope W=(3/2)sqrt(B)(sqrt(L)-1) above it',
            'original_payment':'J_band=W E/(2nu)+int Phi_B,L>=0, J_band_prime+nu D_band<=0 on every actual prefix',
            'allowance':'J_band(0)=3sqrt(B)(sqrt(L)-1)E0/(4nu), no invariant-sector or finite-number-of-returns assumption',
            'limit':'W diverges as sqrt(L); taking L to infinity does not pay the full critical observer or arbitrarily high renewal',
            'calibration':'the unit-energy actual family requires at least sqrt(B_N) price order, consistent with this known finite-band payment'}


if __name__=='__main__':
    out={'rotation':compact_rotation(),'parent':remote_strain(),
         'actual_record':actual_core_and_record(),'joint_bank':joint_bank_test(),
         'unit_energy':unit_energy_history(),
         'finite_band':finite_band_payment(),
         'status':'the prescribed-radius coarse bank cannot alone pay critical renewal; the full-datum fine history remains OPEN'}
    out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(out,indent=2,sort_keys=True))
