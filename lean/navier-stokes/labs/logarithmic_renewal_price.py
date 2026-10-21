#!/usr/bin/env python3
"""A logarithmic physical-renewal candidate and exact calibration checks.

RS is unproved for arbitrary unforced Navier--Stokes histories. The scalar
consumer and complete triangular-history calibration are analytic in README.md.
Optional Kida--Pelz archives supply sampled Galerkin evidence only.
"""
import argparse
import hashlib
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import sympy as s

from current_spectrum_renewal import require, zero
from current_spectrum_renewal import lap, moment, nonlinear
from cyclic_pressure_history import seed, velocity_time_jets
from caloric_tangent_projection import normalize
from heat_curl_transfer import phase
from solenoidal_geometric_cost import add, f, pm, scale


def logarithmic_reserve():
    E,Z,Z0,nu,C,D2=s.symbols('E Z Z0 nu C D2',positive=True)
    g=s.symbols('g',real=True)
    ell=1+s.log(Z/Z0)
    alpha=C*Z0/nu**4
    active=alpha*E+s.log(ell)
    rate=s.diff(active,E)*(-2*nu*Z)+s.diff(active,Z)*(2*g-2*nu*D2)
    physical_defect=g-nu*D2/2-C*Z0*Z*Z*ell/nu**3
    zero(rate+nu*D2/(Z*ell)-2*physical_defect/(Z*ell),
         'the complete active reserve law retains stretching,viscosity and original energy expenditure')
    zero(s.diff(alpha*E,E)*(-2*nu*Z)+2*C*Z0*Z/nu**3,
         'below original enstrophy the same original energy bank still decreases')
    B=s.symbols('B',nonnegative=True)
    cap=s.exp(s.exp(B)-1)
    zero(s.log(1+s.log(cap))-B,'the Osgood inversion gives the exact finite amplification ceiling')
    r=s.symbols('r',positive=True)
    zero(s.diff(s.log(1+s.log(r)),r)-1/(r*(1+s.log(r))),
         'the logarithmic amplification price has the exact active derivative')
    require(s.limit(s.log(1+s.log(r)),r,s.oo)==s.oo,
            'unbounded enstrophy would consume unbounded amplification price')
    zero(s.limit((1+s.log(r))/r,r,s.oo),
         'the proposed physical slowdown demands genuine depletion relative to cubic production')
    return {'candidate_RS':'g<=nu D2/2+(C_R Z0/nu^3)Z^2[1+log(Z/Z0)] whenever Z>=Z0; UNPROVED for general actual NS',
            'fixed_constant':'C_R=64 S6_D^6,S6_D>=1 a fixed domain L6 Sobolev constant,chosen before u0 or the future',
            'nonnegative_reserve':'J_RS=(C_R Z0/nu^4)E+log[1+log(max(1,Z/Z0))]>=0',
            'active_physical_identity':'J_RSprime+nu D2/[Z(1+log(Z/Z0))]=2 defect_RS/[Z(1+log(Z/Z0))]',
            'full_original_payment_if_RS':'J_RS<=C_R E0Z0/nu^4 on every actual prefix;original Z0 and energy expenditure never reset',
            'finite_consumer_if_RS':'Z<=Z0 exp[exp(C_R E0Z0/nu^4)-1],then existing H1 continuation on both domains',
            'scope':'exact scalar identities;clipping chain rule and physical implication analytic;RS itself not certified or proved'}


def cubic_calibration():
    S,Z,nu,x=s.symbols('S6 Z nu x',positive=True)
    a=S**s.Rational(3,2)*Z**s.Rational(3,4)/s.sqrt(2)
    h=3*a/(2*nu)
    upper=27*a**4/(32*nu**3)
    zero(upper-a*x**3+nu*x**4/2
         -nu*(x-h)**2*(3*x*x+2*h*x+h*h)/6,
         'the full cubic-production Young bound has a nonnegative exact factorization')
    zero(upper-s.Rational(27,128)*S**6*Z**3/nu**3,
         'the strain and vorticity Sobolev isometries give the stated baseline constant')
    require(64>s.Rational(27,128),'the fixed candidate rate covers the original baseline')
    r=s.symbols('r',positive=True)
    zero(s.diff(r-1-s.log(r),r)-(r-1)/r,
         'the usual cubic estimate does not itself imply the proposed renewed-history loss')
    # log(2)>=2/3 follows by integrating the nonnegative derivative of
    # log(x)-2(x-1)/(x+1) from1to2. Thus RS already holds up to r=2048.
    x=s.symbols('x',positive=True)
    zero(s.diff(s.log(x)-2*(x-1)/(x+1),x)-(x-1)**2/(x*(x+1)**2),
         'the rational logarithm lower bound has a nonnegative exact derivative')
    require(s.Rational(27,128)*2048<64*(1+11*s.Rational(2,3)),
            'the standard cubic estimate alone covers the entire amplification range1to2048')
    zero(s.diff(r/(1+s.log(r)),r)-s.log(r)/(1+s.log(r))**2,
         'the calibration threshold is monotone on the active amplification range')
    return {'accepted_standard_bound':'|g|<=S6_D^(3/2)Z^(3/4)D2^(3/4)/sqrt(2)',
            'standard_complete_price':'g<=nu D2/2+(27/128)S6_D^6 Z^3/nu^3',
            'baseline':'at Z=Z0,the fixed RS constant has a universal margin',
            'already_paid_without_new_physics':'RS follows from the standard cubic bound for EVERY current field with1<=Z/Z0<=2048;the archived4.21-fold growth does not test the new claim',
            'missing_physics':'for amplified Z,the fraction(1+log r)/r must come from actual NS history and geometry;the usual norm estimate does not supply it'}


def strain(u):
    B=f.jac(u)
    return [[f.scale(Q(1,2),f.add(B[i][j],B[j][i])) for j in range(3)] for i in range(3)]


def mean(poly):
    return s.Rational(pm.mean(poly))


def stretching_record(u,label):
    jets,p=velocity_time_jets(u,Q(1),2)
    w,wt=f.curl(u),f.curl(jets[1])
    S,St=strain(u),strain(jets[1])
    actual=mean(f.add(f.dot(wt,f.matvec(S,w)),f.dot(w,f.matvec(St,w)),f.dot(w,f.matvec(S,wt))))
    stretching=mean(f.dot(w,f.matvec(S,w)))
    quartic=mean(f.dot(f.matvec(S,w),f.matvec(S,w)))
    pressure=mean(f.dot(w,f.matvec(f.hess(p[0]),w)))
    diffusion=s.Integer(0)
    for j in range(3):
        dw=[f.diff(row,j) for row in w]
        dS=[[f.diff(row,j) for row in r] for r in S]
        diffusion+=mean(f.add(f.dot(dw,f.matvec(S,dw)),f.scale(2,f.dot(dw,f.matvec(dS,w)))))
    zero(actual-quartic+pressure+2*diffusion,
         'the full stretching evolution retains canonical pressure and both viscous terms')
    D2=moment(u,4);T=moment(u,6)
    Dsource=mean(f.dot(lap(u),lap(nonlinear(u))))
    Dactual=2*mean(f.dot(lap(u),lap(jets[1])))
    zero(Dactual+2*T-2*Dsource,'the full changing viscous cost retains all nonlinear parents')
    Z=moment(u,2);Zprime=2*mean(f.dot(w,wt))
    zero(Zprime-2*stretching+2*D2,'the complete actual enstrophy law')
    return dict(label=label,g=str(stretching),gprime=str(actual),quartic=str(quartic),
                pressure=str(pressure),diffusion_cross=str(diffusion),Z=str(Z),Zprime=str(Zprime),
                D2=str(D2),D2prime=str(Dactual),T=str(T),Dsource=str(Dsource),
                pressure_modes=[len(v) for v in p])


def physical_stretching_evolution():
    U=normalize(seed(Q(1)))
    rows=[stretching_record(U,'cyclic'),stretching_record(phase(-1),'phase_minus'),
          stretching_record(phase(1),'phase_plus'),
          stretching_record(add(U,scale(Q(1,4),nonlinear(U))),'cyclic_generated_plus'),
          stretching_record(add(U,scale(Q(-1,4),nonlinear(U))),'cyclic_generated_minus')]
    row=rows[3]
    A=s.Integer(64)
    Z,D2,g=[s.Rational(row[k])*A**power for k,power in (('Z',2),('D2',2),('g',3))]
    gp=(s.Rational(row['quartic'])-s.Rational(row['pressure']))*A**4-2*s.Rational(row['diffusion_cross'])*A**3
    zp=2*g-2*D2
    dp=-2*s.Rational(row['T'])*A**2+2*s.Rational(row['Dsource'])*A**3
    efficiency_numerator=gp-s.Rational(3,4)*g*(zp/Z+dp/D2)
    require(g>0 and zp>0 and efficiency_numerator>0,
            'one actual finite-amplitude history increases both enstrophy and normalized stretching efficiency')
    zero(gp-s.Integer(12222464),'complete pressure and viscosity remain in the growing-stretching example')
    zero(efficiency_numerator-s.Rational(174325760,17),'the complete normalized-efficiency derivative has an exact positive numerator')
    Z0,nu,C,Zs,Ds=s.symbols('Z0 nu C Z D',positive=True)
    gs,Qs,Ps,Rs,Ts,Bs=s.symbols('g Q P R T B',real=True)
    ell=1+s.log(Zs/Z0)
    defect=gs-nu*Ds/2-C*Z0*Zs**2*ell/nu**3
    derivative=s.diff(defect,gs)*(Qs-Ps-2*nu*Rs)+s.diff(defect,Ds)*(-2*nu*Ts+2*Bs)+s.diff(defect,Zs)*(2*gs-2*nu*Ds)
    expected=Qs-Ps-2*nu*Rs+nu**2*Ts-nu*Bs-2*C*Z0*Zs*(3+2*s.log(Zs/Z0))*(gs-nu*Ds)/nu**3
    zero(derivative-expected,'the complete proposed-price defect evolution retains signed pressure,diffusion and source covariance')
    return {'full_law':'gprime=Q-P-2nu R,Q=integral|S omega|^2,P=integral omega.Hess(p)omega,R=sum_j integral[(partial_jomega).S(partial_jomega)+2(partial_jomega).(partial_jS)omega]',
            'dissipation_law':'D2prime=-2nu T+2B,T=||grad Delta u||2^2,B=<Delta u,Delta N(u)>',
            'price_defect_law':'defect_RSprime=Q-P-2nuR+nu^2T-nuB-2C_R Z0Z(3+2log(Z/Z0))(g-nuD2)/nu^3',
            'complete_fixtures':rows,
            'actual_efficiency_growth':{'datum':'u0=64nu[U+N(U)/4],U=(sin y,sin z,sin x)',
                'normalized_Z_at_nu1':str(Z),'normalized_D2_at_nu1':str(D2),'g_at_nu1':str(g),
                'gprime_at_nu1':str(gp),'Zprime_at_nu1':str(zp),
                'efficiency_derivative_numerator_at_nu1':str(efficiency_numerator),
                'observer':'g/(Z^(3/4)D2^(3/4));its derivative has the displayed positive numerator divided by Z^(3/4)D2^(3/4)'},
            'decision':'automatic monotone efficiency depletion is false on an actual unforced3D short interval;RS still pays this baseline state and is neither refuted nor proved',
            'scope':'all finite Fourier outputs and pressure jets exact;actual PDE intervals and full evolving identities analytic,not new Lean certification'}


def physical_equation_filters():
    E,Z,Z0,nu,C,D2,lam=s.symbols('E Z Z0 nu C D2 lambda',positive=True)
    g,ef,zf=s.symbols('g kinetic_force_work vorticity_force_work',real=True)
    ell=1+s.log(Z/Z0)
    alpha=C*Z0/nu**4
    defect=g-nu*D2/2-C*Z0*Z**2*ell/nu**3
    forced_rate=alpha*(-2*nu*Z+2*ef)+(2*g-2*nu*D2+2*zf)/(Z*ell)
    zero(forced_rate+nu*D2/(Z*ell)-2*defect/(Z*ell)-2*alpha*ef-2*zf/(Z*ell),
         'energy-neutral forcing can still supply the exact nonzero vorticity bill')
    transformed=defect.subs({Z0:lam*Z0,Z:lam*Z,D2:lam**3*D2,g:lam**3*g},simultaneous=True)
    zero(s.expand_log(transformed,force=True)-lam**3*defect,
         'whole-space NS dilation leaves the exact proposed physical price at the correct scale')
    doubled=defect.subs({Z0:16*Z0,Z:16*Z,D2:64*D2,g:64*g},simultaneous=True)
    zero(doubled-64*defect+(4096-64)*C*Z0*Z**2*ell/nu**3,
         'fixed-torus doubling keeps full NS and makes the norm price looser,not a strict reduction')
    return {'forced_active_reserve_residual':'2(C_R Z0/nu^4)<u,f>+2<omega,curl f>/[Z(1+log(Z/Z0))];zero kinetic work does not erase vorticity forcing',
            'Tao_filter':'an altered nonlinearity tildeN adds these same residuals with f=tildeN-N;energy conservation and the kinematic curl identity do not remove them',
            'whole_space_dilation':'u_lambda=lambda u(lambda x,lambda^2t):E scales lambda^-1,Z and Z0 scale lambda,D2 and g scale lambda^3;RS is scale covariant',
            'torus_doubling':'u_2=2u(2x,4t):E scales4,Z and Z0 scale16,D2 and g scale64,the original-data price scales4096;the full NS dynamics are retained',
            'decision':'neither the norm ledger nor dilation proves RS;no independently chosen control is substituted for the actual fluid'}


def complete_mixing_calibration():
    d,p,q=s.symbols('d p q',real=True)
    gradient=s.Matrix([[0,d,0],[0,0,0],[p,q,0]])
    omega=s.Matrix([q,-p,-d])
    zero(omega.dot(gradient*omega)+d*p*q,
         'the full triangular fluid has actual vortex stretching -v_y w_x w_y')
    zero(p*p+q*q-2*p*q-(p-q)**2,'the favorable signed product has the exact Young bound')
    zero(p*p+q*q+2*p*q-(p+q)**2,'the opposite orientation has the same absolute estimate')
    z,y,nu=s.symbols('z y nu',nonnegative=True)
    # A=nu(1+z),C=2+y in the large-parent branch.
    margin=s.expand((2+y)*(1+z)**4/4-(1+z)/2)
    require(all(c>=0 for c in s.Poly(margin,z,y).coeffs()),
            'all amplitudes A>=nu,C>=2 have the required complete-history price')
    zero(margin-(1+z)*((2+y)*(1+z)**3-2)/4,
         'the large-parent branch is a uniform original-data bound,not a fitted future coefficient')
    return {'actual_class':'u=(a exp(-nu t)sin y,0,w(t,x,y)),w_t+a exp(-nu t)sin y w_x=nu Delta w,arbitrary smooth periodic w0',
            'complete_physical_bound':'|g|<=|a|Z/2,D2>=Z,Z0>=a^2/2 throughout the actual full history',
            'small_parent':'|a|<=nu implies g<=nu D2/2',
            'large_parent':'|a|>=nu and C_R>=2 imply g<=(C_R Z0/nu^3)Z^2[1+log(Z/Z0)] on Z>=Z0',
            'decision':'RS and its nonnegative reserve pay the ENTIRE actual history at every finite amplitude;the old unbounded amplification examples are covered',
            'limitation':'this is the already regular triangular class;its parent decays autonomously,so mutually amplifying parents and arbitrary 3D data remain open'}


def phi(r):
    return math.log1p(math.log(max(1.0,r)))


def analyze_history(path):
    data=Path(path).read_bytes()
    rows=[json.loads(line) for line in data.splitlines() if line.strip()]
    header=rows[0];config=header['configuration']
    nu=float(config['viscosity'])
    require(math.isfinite(nu) and nu>0,'the archive viscosity must be positive')
    require(rows[-1].get('stop_reason') is not None,'the archive has no terminal result')
    # The public solver stores PHYSICAL half-energies on the2pi cube.
    conversion=2/(2*math.pi)**3
    E0,Z0=0.75,8.25
    require(abs(conversion*header['initial_K_Y_D'][0]-E0)<1e-11
            and abs(conversion*header['initial_K_Y_D'][1]-Z0)<1e-10,
            'the original Kida--Pelz datum or half-energy normalization differs')
    samples=[(0.0,E0,Z0)]
    for row in rows[1:]:
        t=float(row['time']);E,Z=[conversion*float(v) for v in row['energy']]
        require(all(math.isfinite(v) for v in (t,E,Z)) and E>0 and Z>=0,
                'invalid archived norm sample')
        require(t>samples[-1][0] and E<samples[-1][1],
                'sampled times must advance and sampled kinetic energy must decrease')
        samples.append((t,E,Z))
    intervals=[]
    for i,(t0,Ei,Zi) in enumerate(samples):
        for j,(t1,Ej,Zj) in enumerate(samples[i+1:],i+1):
            increase=phi(Zj/Z0)-phi(Zi/Z0)
            if increase>0:
                required=nu**4*increase/(Z0*(Ei-Ej))
                intervals.append((required,i,j,t0,t1))
    peak=max(intervals,default=(0.0,0,0,0.0,0.0))
    prefixes=[row for row in intervals if row[1]==0]
    prefix=max(prefixes,default=(0.0,0,0,0.0,0.0))
    return {'grid':int(config['n']),'viscosity':nu,'samples':len(samples),
            'terminal_time':samples[-1][0],'terminal_reason':rows[-1]['stop_reason'],
            'original_normalized_E':E0,'original_normalized_Z':Z0,
            'sampled_max_amplification':max(Z/Z0 for t,E,Z in samples),
            'largest_required_C_from_sampled_increments':peak[0],
            'increment_time_pair':[peak[3],peak[4]],
            'largest_required_C_from_original_prefixes':prefix[0],
            'relative_to_candidate_lower_bound64':peak[0]/64,
            'archive_sha256':hashlib.sha256(data).hexdigest(),
            'scope':'necessary sampled reserve-expenditure check for completed Galerkin data;no pointwise g or D2 reconstructed,no continuum or PDE certificate,no fitted proof constant'}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--history',action='append',default=[],help='completed Kida--Pelz history JSONL;may be repeated')
    args=parser.parse_args()
    output={'logarithmic_candidate':logarithmic_reserve(),'cubic_calibration':cubic_calibration(),
            'physical_stretching_evolution':physical_stretching_evolution(),
            'physical_equation_filters':physical_equation_filters(),
            'complete_mixing_history':complete_mixing_calibration(),
            'status':'RS unproved for arbitrary actual unforced3D histories;only the complete triangular calibration is paid;global R3/T3 goal OPEN'}
    if args.history:
        output['numerical_archives']=[analyze_history(path) for path in args.history]
    print(json.dumps(output,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
