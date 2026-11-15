"""Critical physical-vorticity potentials and two actual NS countertests.

Finite algebra is exact. Positive kernels, mollifier/spectral bounds,
analytic remainders and PDE interval transfers remain analytic. Neither
countertest refutes a full original-data history allowance or regularity.
"""
import hashlib
import json
from pathlib import Path

import sympy as s

import mixed_parent_action as f


origin = (0,0,0)
dot = lambda a,b:f.add(*(f.times(x,y) for x,y in zip(a,b)))
mean = lambda a:s.simplify(a.get(origin,0))
kernel = lambda a:{k:v/s.sqrt(1+sum(j*j for j in k)) for k,v in a.items()}
coef = lambda a,j:f.clean({k:s.expand(v).coeff(eps,j) for k,v in a.items()})
eps = s.symbols('epsilon',real=True)


def physical_ledger():
    nu,c,Ds,Dv,Dir,Ns,Nv = s.symbols('nu c Ds Dv Dir Ns Nv',real=True)
    scalar_rate = Ns-2*nu*(Ds+Dir)
    vector_rate = Nv-2*nu*Dv
    contrast_rate = scalar_rate-c*vector_rate
    f.zero(contrast_rate+2*nu*(Ds+Dir-c*Dv)-(Ns-c*Nv),
           'every physical scalar/vector, magnitude/direction and nonlinear term stays')
    f.zero(contrast_rate+c*vector_rate-scalar_rate,
           'the immediate heat-payment repair returns the complete scalar critical source')
    cdot,Qv=s.symbols('cprime Qv',real=True)
    f.zero((contrast_rate-cdot*Qv)+(cdot*Qv+c*vector_rate)-scalar_rate,
           'an adaptive coefficient retains its exact changing-stock cost')
    k=s.symbols('frequency',nonnegative=True)
    f.zero((1+k*k)/s.sqrt(1+k*k)-s.sqrt(1+k*k),
           'the scalar potential plus its magnitude dissipation is the half-order Sobolev norm')
    Z,Mcap=s.symbols('Z Mcap',positive=True)
    f.zero((Mcap/nu)*(-2*nu*Z)+2*Mcap*Z,
           'the known mean-magnitude source has its own original kinetic payment')
    return {'operator':'K=(1-Delta)^(-1/2), positive heat-mixture kernel; physical viscosity remains nu Delta',
            'candidate':'F_c=<|omega|,K|omega|>-c<omega,Komega>, 0<=c<=1',
            'nonnegative':'F_c>= (1-c)<|omega|,K|omega|> >= (1-c)<omega,Komega> by the positive pair kernel',
            'full_rate':'F_c_prime+2nu(Ds+Dir-cDv)=Ns-cNv',
            'heat_repair':'c<omega,Komega> pays every positive heat variation; in NS its nonlinear source Nv remains',
            'adaptive_coefficient':'F_c(t)_prime has the additional -cprime*Qv; approaching c=1 loses the fixed coercivity factor',
            'already_paid_mean_source':'M=mean|omega|<=M0+E0/(2nu)=Mcap; integral|2M mean(alpha*q)|<=Mcap*E0/nu',
            'unpaid_source':'Ns_nonzero=2<K(q-mean q),-u.gradq+alpha*q>; the mean part is funded before testing this remainder',
            'named_continuation_input':'one original bound on integral[Ns-nu(Ds+Dir)] pays Ds; Q_scalar+Ds=|| |omega| ||H^(1/2)^2, hence L2_t L3_x vorticity and the existing order-one consumers',
            'scope':'the physical vorticity, no probe-direction or independent-angular-noise substitute'}


def smooth_gap_bounds():
    # A smooth even probability mollifier supported in [-1,1] can be
    # obtained by smoothing a normalized tent supported in [-1/2,1/2].
    # Its derivative has L1 norm <=4. The resulting Fourier multiplier
    # obeys |m(t)|<=min(1,4/|t|) and m(t)>=1-t^2/2.
    f.need((s.Rational(7,8)*s.Rational(127,128))**2>s.Rational(1,2),
           'the complete low odd Fourier modes retain a positive lower bound')
    f.need(s.Rational(726,49)<15, 'pi<22/7 and sqrt2<3/2 give the safe logarithmic constant')
    f.need(s.Rational(8,9)*(s.Rational(5,8)+512)<512,
           'all low and high even Fourier modes give the uniform scalar dissipation cap')
    c = s.symbols('c',positive=True)
    f.zero(c*s.Rational(2,15)*(7680/c)-1024,
           'the explicit finite gap defeats every fixed positive correction coefficient')
    f.zero(2*(1024-512)-1024, 'the actual positive-viscosity rate has a strict margin')
    for N in [4,8,32,128]:
        odd=sum(s.Rational(1,k) for k in range(1,N+1) if k%2)
        all_modes=sum(s.Rational(1,k) for k in range(1,N+1))
        f.need(odd>=all_modes/2,'odd harmonic comparison, independently checked finite cases')
    return {'actual_data':'omega0=A(a_delta(y)-a_delta(y-pi))e3; smooth disjoint opposite bands, zero mean',
            'exact_fluid':'u0=(periodic mean-zero primitive of -omega0_z,0,0); u(t)=exp(nu t Delta)u0, p=0',
            'full_spectrum':'f_hat(k)=2cos(k*delta)m(delta*k/4)/(pi*i*k) for odd k; q_hat(k)=-2sin(k*delta)m(delta*k/4)/(pi*k) for nonzero even k',
            'uniform_cap':'Ds<=512 A^2; initial full Kato direction loss is zero',
            'log_lower':'Dv>=(2A^2/15)log(1/(2delta))',
            'finite_choice':'delta=exp(-7680/c)/2, any fixed 0<c<=1',
            'actual_rate':'F_c_prime(0)>=1024 nu A^2>0, then on a nonempty actual interval',
            'all_time_heat_payment':'integral positive_part(F_c_prime)<=c<omega0,Komega0>; no reset',
            'not_claimed':'not a Fourier truncation, finite-difference simulation, above-original-record event or a failure of datum-dependent allowances'}


def scalar_NS_production():
    U=f.vadd(f.harmonic((0,0,1),(1,0,0),True),
             f.harmonic((0,0,1),(0,1,0)))
    v1=f.vadd(f.harmonic((1,0,0),(0,-1,0),True),
              f.harmonic((1,0,1),(1,0,-1)))
    v2=f.vadd(f.harmonic((2,0,0),(0,1,0),True),
              f.harmonic((2,0,1),(1,0,-2)))
    v=f.vadd(f.vscale(s.sqrt(17),v1),v2)
    v3=f.harmonic((0,1,0),(1,0,0),True)
    V=f.vadd(U,f.vscale(eps,v),f.vscale(eps**3,v3))
    f.physical(V)
    N,p=f.source(V)
    omega=f.curl(V)
    nw=f.curl(N)
    f.exact(nw,f.Lie(V,omega),'the full canonical pressure is removed by curl, not omitted')
    f.need(bool(p) and any(k[1] for component in N for k in component),
           'the actual rank-three field retains pressure and generated y-dependent feedback')
    W=f.curl(U);Z=f.curl(v)
    f.exact(W,U,'the base field has constant unit vorticity magnitude')
    f.need(dot(W,W)=={origin:s.Integer(1)},'the scalar square-root expansion has a nonvanishing base')
    a=dot(W,Z)
    n1=[coef(a,1) for a in nw]
    n2=[coef(a,2) for a in nw]
    f.need(all(not coef(a,0) for a in nw),'the actual base nonlinear source vanishes')
    d1=dot(W,n1)
    d2=f.add(dot(W,n2),dot(Z,n1),f.scale(-1,f.times(a,d1)))
    f.zero(mean(d1),'complete first-order scalar production cancels')
    f.zero(mean(d2),'the already-paid mean-magnitude source cancels at second order')
    C=s.simplify(2*(mean(d2)+mean(f.times(kernel(a),d1))))
    f.zero(C-(17*s.sqrt(6)-10)/24,
           'the entire actual scalar critical production has a positive second-order coefficient')
    Komega=[kernel(a) for a in omega]
    Nv=s.expand(2*mean(dot(Komega,nw)))
    f.zero(Nv.coeff(eps,0),'the full vector critical base source vanishes')
    f.zero(Nv.coeff(eps,1),'the full vector critical first source vanishes')
    Cv=s.simplify(Nv.coeff(eps,2))
    f.zero(Cv+s.sqrt(2)/2-4*s.sqrt(5)/5,
           'the vector correction retains its exact full second-order source')
    f.need(Cv>0 and C-Cv>s.Rational(1,8),
           'every coefficient in the fixed interval has a strict critical-source margin')
    nu=s.symbols('nu',positive=True)
    lap=[f.clean({k:-sum(j*j for j in k)*a for k,a in row.items()}) for row in V]
    ut=f.vadd(f.vscale(nu,lap),N)
    f.exact(f.curl(ut),f.vadd(f.vscale(nu,[f.clean({k:-sum(j*j for j in k)*a for k,a in row.items()}) for row in omega]),nw),
            'positive viscosity and every generated curl term are retained')
    return {'actual_rank_three_datum':'u0=A[U+epsilon(sqrt(17)*(cos(x+z),-sin x,-cos(x+z))+(cos(2x+z),sin(2x),-2cos(2x+z)))+epsilon^3(sin y,0,0)]',
            'nonlinear_source_modes':len(set().union(*N)),
            'canonical_pressure_modes':len(p),
            'exact_coefficient':str(C),
            'scalar_nonlinear_rate':'A^3[((17sqrt(6)-10)/24)epsilon^2+O(epsilon^3)]',
            'mean_magnitude_source':'zero through order epsilon^2; paid separately at every later time',
            'vector_nonlinear_rate_coefficient':str(Cv),
            'uniform_c_margin':'Cs-cCv>=Cs-Cv>1/8 for 0<=c<=1, including the mean-subtracted critical source',
            'not_assumed':'no pressure freeze, nonlinear Fourier truncation, fixed geometry or arbitrary auxiliary control'}


def fixed_remainder_and_amplitude():
    r=s.Rational(1,128);e=s.Rational(1,2**32)
    d=22*r+r**3
    f.need(1-2*d-d*d>s.Rational(4,9), 'the complex vorticity square-root has a fixed nonzero gap')
    f.need(1+16*r+r**3<s.Rational(5,4),'full velocity circle bound')
    f.need(1+22*r+r**3<s.Rational(5,4),'full velocity-gradient and vorticity circle bounds')
    f.need(1+40*r+r**3<s.Rational(3,2),'full vorticity-gradient circle bound')
    source_bound=2*s.Rational(5,4)*(s.Rational(5,4)*s.Rational(55,16)*s.Rational(3,2))
    vector_bound=2*s.Rational(5,4)*s.Rational(55,16)
    f.need(source_bound+vector_bound<32,
           'both full and mean-subtracted critical sources retain the vector correction on the complex circle')
    remainder=32*(e/r)**3/(1-e/r)
    f.need(remainder<e*e/16,'all higher physical modes fit the fixed scalar-source margin')
    f.zero(s.Rational(9,4)*(1+s.Rational(5,3))-6,'the real initial scalar diffusion cost is bounded')
    f.zero(512/s.Integer(16)-12-20,'large finite amplitude beats the full positive viscosity cost')
    return {'epsilon':'2^-32', 'amplitude':'A>=512nu/epsilon^2=2^73 nu',
            'full_and_unpaid_critical_source_lower':'Ns-cNv and Ns_nonzero-cNv >= A^3 epsilon^2/16 for every 0<=c<=1',
            'full_scalar_diffusion_upper':'6 A^2',
            'actual_family_rate':'F_c_prime(0)>=20nu A^2>0 simultaneously for every 0<=c<=1; actual local NS interval by continuity',
            'certification':'finite constants exact; complex expectation and analytic PDE passage not Lean-certified',
            'scope':'genuine rank-three actual data at finite amplitude; no arbitrary-horizon growth or singularity claim'}


if __name__=='__main__':
    out={'ledger':physical_ledger(),'heat_counter':smooth_gap_bounds(),
         'scalar_NS':scalar_NS_production(),'fixed_parameters':fixed_remainder_and_amplitude(),
         'status':'no F_c is universally nonincreasing; original-data renewal allowances and arbitrary-data regularity remain open'}
    out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(out,indent=2,sort_keys=True))
