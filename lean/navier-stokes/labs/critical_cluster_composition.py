"""Actual critical bursts, translated clusters and their original references.

Finite Fourier, localization-symbol and scalar constants are exact.
The whole-space PDE seed and cluster comparison are analytic, not Lean
certificates. The arbitrary-data full-datum NS payment remains open.
"""
import json
import sympy as s
from parent_history_packet import conv, mean, reference_jets
from cyclic_pressure_history import velocity_time_jets
from critical_pair_flux import inner
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale
from current_spectrum_renewal import enclosure, require, zero


def seed():
    a = scale(-1, [
        harmonic((0,0,1)),
        f.add(harmonic((3,0,0)),harmonic((0,0,1))),
        f.add(harmonic((0,4,0),'cos'),f.scale(-1,harmonic((3,4,0),'cos')))])
    w = scale(s.Rational(1,2),conv(conv(a,a),a))
    potential=[f.green(z) for z in f.curl(a)]
    eqv(f.curl(potential),a,'finite periodic vector potential reconstructs the full initial field')
    zero(mean(f.dot(a,a))-s.Rational(5,2),'complete initial normalized energy')
    rows=[]
    for nu in [s.Rational(0),s.Rational(1,7),s.Rational(1)]:
        U,pressure=velocity_time_jets(a,nu,2)
        H,V=reference_jets(a,nu,2)
        eqv(add(U[1],scale(-1,V[1])),[{}, {}, {}],'the actual original relative field has zero first derivative')
        eqv(add(U[2],scale(-1,V[2])),scale(2,w),
             'complete canonical NS/Oseen second derivative,independent of viscosity')
        eqv(conv(add(U[1],scale(-1,H[1])),a),scale(-2,w),
             'the complete original source derivative retains the same generated field')
        rows.append(dict(nu=str(nu),pressure_modes=[len(z) for z in pressure]))
    Nw=scale(-1,conv(w,w))
    c=inner(w,Nw,1)
    lo,hi=enclosure(c)
    require(lo>s.Rational(1,10),'strict positive seed production from exact rational radical enclosures')
    zero(inner(scale(-1,w),scale(-1,conv(scale(-1,w),scale(-1,w))),1)+c,
         'phase reversal changes the critical cubic sign')
    return dict(datum='a=(-sin z,-sin3x-sin z,-cos4y+cos(3x+4y))',
        generated='W=B(B(a,a),a)/2,e(t)=t^2 W+O_H3(t^3)',
        modes_W=[len(q) for q in w],modes_NW=[len(q) for q in Nw],
        critical_production=str(c),rational_interval=[str(lo),str(hi)],
        safe_lower='Nc(W)>1/10',critical_dissipation=str(inner(w,w,3)),
        source_negative_order=str(inner(w,w,-1)),
        canonical_fixtures=rows,
        scope='exact periodic coefficient;whole-space localization and actual PDE interval require the separate analytic argument')


def localization():
    x,y,z=s.symbols('x y z',real=True)
    R=s.symbols('R',positive=True)
    coords=[x,y,z]
    chi=s.exp(-(x*x+y*y+z*z)/R**2)
    A=s.Matrix([s.Function('A'+str(j))(x,y,z) for j in range(3)])
    curl=lambda v:s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                            s.diff(v[0],z)-s.diff(v[2],x),
                            s.diff(v[1],x)-s.diff(v[0],y)])
    cross=s.Matrix([s.diff(chi,q) for q in coords]).cross(A)
    for v in curl(chi*A)-chi*curl(A)-cross:
        zero(v,'complete localized vector-potential product rule')
    zero(sum(s.diff(curl(chi*A)[j],q) for j,q in enumerate(coords)),
         'whole-space initial datum is exactly divergence free')
    I9=(s.sqrt(s.pi/9))**3
    zero(I9-s.pi**s.Rational(3,2)/27,'positive ninth Gaussian envelope moment')
    k=s.Matrix(s.symbols('k0:3',real=True))
    kk=k.dot(k)
    P=s.eye(3)-k*k.T/kk
    require(P.shape==(3,3),'full projection matrix')
    for value in list(P*P-P)+list(P*k):
        zero(value,'actual Leray projection and contraction subspace')
    return dict(initial='a_R=curl[exp(-|x|^2/R^2) A],curl A=a;real solenoidal Schwartz datum',
        static_limit='W_R=B(B(a_R,a_R),a_R)/2=chi_R^3 W+error;error_A_s=O(R^-1),error_Hs=O(R^1/2)',
        critical_limit='R^-3 Nc(W_R)->I9 Nc(W)>0,I9=pi^(3/2)/27',
        zero_frequency='B=P div has an OUTPUT derivative:zero-carrier packets are O(R^-1);P is only bounded there,not differentiated',
        nonzero_frequency='off zero,||P(k+eta)-P(k)||op<=4|eta|/|k| for|eta|<=|k|/2;Lambda is Lipschitz',
        trust='curl and scalar/projection identities exact;Gaussian Fourier multiplier remainder and oscillatory averaging analytic')


def physical_seed():
    A,nu,c,D,delta=s.symbols('A nu c D delta',positive=True)
    birth=c*A**2*delta**7/14
    visc=nu*A*D**2*delta**5/20
    threshold=7*D**2/(5*c*delta**2)
    zero((birth-visc-c*A**2*delta**7/28).subs(A,nu*threshold),
         'finite original amplitude leaves half the complete signed surplus after quarter viscosity')
    q,tau=s.symbols('Q tau',positive=True)
    zero((q*tau**2/2-2*c*tau**6).subs(q,4*c*delta**4)-2*c*tau**2*(delta**4-tau**4),
         'the complete correlated source prepays twice the finite intrinsic birth')
    return dict(actual_interval='fix a finite R with Nc(W_R)>0;uniform local Hm control for0<=mu<=1 gives e_mu(tau)=tau^2 W_R+O_H3(tau^3)',
        original_choices='choose delta from fixed a_R Sobolev norms,c_R=Nc(W_R)>0,CD;then A/nu>=max(1,7CD^2/(5c_Rdelta^2))',
        physical='u0=Aa_R,S=delta/A;int_0^S Nc(e)-(nu/4)int_0^S Dc>=c_R A^2 delta^7/28>0',
        source='A_mem=-2A^2 tau W_R+O_H^-1/2(A^2tau^2),tau=At;choose delta so FA^2>=A^4 Q_R tau^2 and Nc(e)<=FA^2/(2nu)',
        original_payment='B_c0_seed(S)>=2 int_0^S Nc;hence sup_(s<=S) critical_surplus(s)<=B_c0_seed(S)/2',
        limitation='one actual finite local seed,not a failure of the full source or B_c0 payment;positive-viscosity PDE transfer analytic')


def cluster_bootstrap():
    b,S,eps,clock=s.symbols('b S eps clock',positive=True)
    cap=2*S*eps*s.exp(clock)
    zero(s.exp(clock)*(S*eps+b*S*cap**2)-cap/2
         -4*b*S**3*eps**2*s.exp(3*clock),'complete nonlinear bootstrap contribution')
    zero((4*b*S**2*eps*s.exp(2*clock)).subs(eps,1/(4*b*S**2*s.exp(2*clock)))-1,
         'residual threshold closes the unrestricted nonlinear error')
    return dict(actual_NS_residual='Ru=sum_(i!=j)B(u_i,u_j),never set to zero at finite separation',
        actual_Oseen_residual='Rv=sum_(i!=j)B(h_i,V_j);h_total=sum h_i is exact original heat',
        error='yprime<=a(t)y+b y^2+eps,y0=0;clock=int a from the known finite seed prefixes',
        acceptance='4bS^2 eps exp(2clock)<1 gives y<=2S eps exp(clock);choose separation to make this arbitrarily small',
        endpoint='the bounded full Hm error supplies continuation to the common S;existence at S is not assumed',
        quantifiers='each fixed FINITE number of copies has a finite separation chosen from the known proved seed prefix;no uniform infinite-copy theorem')


def joint_reference_and_observer():
    return dict(state='actual u_total and V_total approach their finite translated sums in C([0,S];Hm),m>=3;same original total datum,nu,h',
        product_decay='translated H^(m+1) profiles have mixed products tending to zero uniformly on the compact time interval',
        fractional='mixed fractional inner products tend to zero by L2 translation orthogonality;they are not zero at finite separation',
        cubic='mixed Nc terms vanish through product decay or translated L2 orthogonality with the full Leray projection retained',
        conclusion='Ccrit_total(s)->n C_seed(s) uniformly and E_total(0)->n E_seed;pick separation so Ccrit_total(S)>=n c_seed/2 and E_total>=n E_seed/2',
        original_price='on the matched interval,4E_total/nu int U_Vtotal M_Vtotal->n B_c0_seed(S);uniform surplus convergence and the seed factor2 preserve the ONE original allowance for ALL constructed subprefixes',
        trust='analytic strong-prefix comparison and nonlocal observer limits;not a labeled or Galerkin composition')


def normalization():
    whole=dict(energy=2-3,critical_energy=2+1-3,
               Nc_integrated=3+2-3-2,Dc_integrated=2+3-3-2,
               original_clock=(-1)+(1+2-2))
    require(whole==dict(energy=-1,critical_energy=0,Nc_integrated=0,Dc_integrated=0,original_clock=0),
            'all full-reference whole-space NS scaling degrees')
    n,E,S,H=s.symbols('n E S H',positive=True)
    upper=4*S/(n*n*E*E)
    zero(upper.subs(n,2*s.sqrt(S/H)/E)-H,'finite copy threshold puts the normalized actual prefix in prescribed horizon')
    return dict(operation='lambda=E_total(0),U_n(t,x)=lambda u_total(lambda^2 t,lambda x);apply SAME scaling to original h,V',
        result='||U_n(0)||2^2=1;S_n=S/lambda^2<=4S/(n^2 E_seed^2);critical surplus>=n c_seed/2',
        physical='fixed nu,H;arbitrarily large ordinary intrinsic critical surplus on actual unforced R3 prefixes,without an auxiliary cutoff',
        excluded='no finite B(E0,nu,H) can price this functional uniformly;full-datum B_c0,Rcrit and regularity are NOT refuted',
        retained='full initial critical/Sobolev resources grow with n;each member is a DIFFERENT smooth datum and has only finitely many copies',
        scope='no single-datum infinite renewal,no claim on fixed-torus unit-energy data;parallel copies do NOT give an additive BKM lower bound;the full R3/T3 goal remains open',
        degrees=whole)


def main():
    print(json.dumps(dict(seed=seed(),localization=localization(),physical_seed=physical_seed(),
        cluster=cluster_bootstrap(),joint_state=joint_reference_and_observer(),normalization=normalization(),
        status='OPEN:full-datum arbitrary-data unforced R3/T3 regularity;whole-space critical cluster construction analytic,not new Lean'),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
