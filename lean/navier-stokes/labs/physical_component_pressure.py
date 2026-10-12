#!/usr/bin/env python3
"""Moving geometric observations have a carried physical NS cost.

Actual original coupled histories have positive individual pressure and
projected component work while their summed first pressure is negative.
Complete component separation loses uniform transverse viscous control
on explicit global unforced triangular flows. Partial separation retains
that control and a finite original frame-motion budget pays the complete
observer rotation. Selecting a compatible frame with an original price
for its joint pressure history remains open. Physical transfers and the
conditional continuation estimate are analytic, not new Lean certificates.
"""
import argparse
import json
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import sympy as sym
import physical_output_return_payment as incoming

f,j,p,heat,rc,base,c=(incoming.f,incoming.j,incoming.p,incoming.heat,
                     incoming.rc,incoming.base,incoming.c)
add,scale,require=incoming.add,incoming.scale,incoming.require
ROOT=Path(__file__).resolve().parent
INPUT_PIN='7c0f0cee8e101f18e76da1197533cd0c6ef0339f5587132fbe227d4ec01711a8'


def inputs():
    path=ROOT/'physical_output_return_payment_results.json'
    require(c.digest(path)==INPUT_PIN,
            'CSP1: the complete original output-return price is retained')
    row=json.loads(path.read_text())
    require(c.digest(ROOT/'physical_output_return_payment.py')==row['source_sha256'],
            'CSP1: the physical consumer keeps its exact source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'CSP1: every incoming physical source and receipt remains pinned')
    incoming.inputs()
    return row


def cubes(w):return [f.mul(f.mul(z,z),z) for z in w]
def derivative(w,z):return 4*heat.vector_pair(cubes(w),z)
def stock(w):return sum((heat.scalar_pair(f.mul(z,z),f.mul(z,z)) for z in w),f.ZERO)
def diffusion(w):return -derivative(w,[f.lap(z) for z in w])


def complete_operators(w,K):
    N=rc.bilinear(w,w);eta=base.intrinsic(w,K);out=add(N,scale(-1,eta))
    for z in (w,N,eta,out):incoming.incoming.physical(z)
    pr=base.old.pressure(w);g=cubes(w)
    legs=[-4*heat.scalar_pair(g[i],f.diff(pr,i)) for i in range(3)]
    P=sum(legs,f.ZERO);full=base.pressure(w)
    require(not(derivative(w,N)-P),
            'CSP2: complete transport cancels only against the same solenoidal drift')
    for i in range(3):
        require(not heat.scalar_pair(g[i],f.adv(w,w[i])),
                'CSP2: every component transport integral vanishes without inventing independent fluids')
        test=12*heat.scalar_pair(pr,f.mul(f.mul(w[i],w[i]),f.diff(w[i],i)))
        require(not(legs[i]-test),'CSP2: all signed component pressure legs retain the full pressure')
    projected=derivative(w,eta);returned=derivative(w,out)
    require(not(projected+returned-P),
            'CSP2: every planar and coarse output reconstructs the complete component work')
    require(not((full-P)-(j.fourth_derivative(w,N)-derivative(w,N))),
            'CSP2: the joint component contrast retains its complete nonlinear defect')
    return dict(pressure=P,legs=legs,full_pressure=full,projected=projected,
                output_return=returned,contrast_pressure=full-P)


def universal_geometry():
    x=sym.Matrix(sym.symbols('x0:3',real=True));z=sym.Matrix(sym.symbols('z0:3',real=True))
    alpha=sym.symbols('alpha',real=True);F=x.dot(x)**2;S=sum(t**4 for t in x)
    C=2*sum(x[i]**2*x[k]**2 for i in range(3) for k in range(i+1,3))
    require(sym.expand(F-S-C)==0,'CSP3: component separation keeps every joint cross term')
    require(sym.expand(S-F/3-sum((x[i]**2-x[k]**2)**2 for i in range(3) for k in range(i+1,3))/3)==0,
            'CSP3: complete component subtraction still has one-third fourth-moment coercivity')
    require(sym.simplify(sym.hessian(F-alpha*C,x)-((1-alpha)*sym.hessian(F,x)+alpha*sym.hessian(S,x)))==sym.zeros(3),
            'CSP3: the complete viscous Hessian is a convex combination for zero<=alpha<=one')
    xx=x.dot(x);zz=z.dot(z)
    require(sym.expand((z.T*sym.hessian(F,x)*z)[0]-4*xx*zz-8*x.dot(z)**2)==0,
            'CSP3: the full metric retains transverse angular gradients')
    require(sym.expand((z.T*sym.hessian(S,x)*z)[0]-12*sum(x[i]**2*z[i]**2 for i in range(3)))==0,
            'CSP3: the separated metric retains its precise component slots')
    normal=sym.symbols('n0:3',real=True);poly=sym.Poly(sum(x[i]*normal[i] for i in range(3))**4,*normal)
    mean=0
    for powers,value in poly.terms():
        if any(t%2 for t in powers):moment=0
        elif max(powers)==4:moment=sym.Rational(1,5)
        else:moment=sym.Rational(1,15)
        mean+=value*moment
    require(sym.expand(3*mean-sym.Rational(3,5)*F)==0,
            'CSP4: uniform component-frame averaging reconstructs three fifths of the original moment')
    return dict(contrast='C=F-S=2 sum_(i<j) integral v_i^2 v_j^2',
        norm='F/3<=S<=F; F-alpha C>=(1-2alpha/3)F for 0<=alpha<=1',
        full_heat_defect='DC[v;nu Lap v]=-D_full+D_sep',
        retained_diffusion='D_alpha=(1-alpha)D_full+alpha D_sep >=(1-alpha)D_full for 0<=alpha<1',
        complete_pressure='P_alpha=(1-alpha)P_full+alpha P_sep, with every parent and output tangent still present',
        uniform_observer_frame_average='average_frame S_frame=3F/5; its derivative, pressure and diffusion are likewise scaled by3/5',
        frame_scope='Average component observations of the SAME field and source. No arbitrary spatial rotation of the periodic lattice is claimed.',
        analytic_premise='Uniform unit-sphere fourth moments: mean n_i^4=1/5,mean n_i^2 n_j^2=1/15. Haar-frame transfer is analytic.')


def frame_control():
    x=sym.Matrix(sym.symbols('x0:3',real=True));M=sym.Matrix(3,3,sym.symbols('m0:9',real=True))
    require(sym.expand(x.dot(x)**3-sum(t**6 for t in x)
        -3*sum(x[i]**4*x[k]**2 for i in range(3) for k in range(3) if i!=k)
        -6*x[0]**2*x[1]**2*x[2]**2)==0,
        'CSP9: component cubic receivers have their full fourth-moment frame-cost bound')
    frobenius=sum(t*t for t in M)
    defect=sum((M[i,k]*x[l]-M[i,l]*x[k])**2
               for i in range(3) for k in range(3) for l in range(k+1,3))
    require(sym.expand(frobenius*x.dot(x)-(M*x).dot(M*x)-defect)==0,
        'CSP9: every angular frame slot retains its nonnegative Cauchy defect')
    gamma,a,omega,rate,F,surplus=sym.symbols('gamma alpha omega rate F surplus',nonnegative=True)
    W=gamma*F+surplus;k=4*a*rate/gamma
    require(sym.expand(omega*(4*a*rate*F-k*W)+omega*k*surplus)==0,
        'CSP9: one carried frame discount pays all admissible angular motion without new credit')
    receiver,price,eps=sym.symbols('receiver price eps',nonnegative=True)
    maximum=sym.Rational(7,8)*price/eps
    charge=sym.Rational(7**7,8**8)*price**8/eps**7
    require(sym.expand(sym.diff(price*receiver**7-eps*receiver**8,receiver)
        -receiver**6*(7*price-8*eps*receiver))==0,
        'CSP9: the full-fluid gradient-energy price retains its complete Young derivative')
    require(sym.simplify(price*maximum**7-eps*maximum**8-charge)==0,
        'CSP9: the unique nonnegative Young maximum gives the original continuation coefficient')
    return dict(actual_observer='For the full actual unforced fluid u, take R(t) in SO3 and c=R(t)u,alpha fixed0<=alpha<1; F_alpha=(1-alpha)F(u)+alpha sum_i integral c_i^4.',
        actual_identification='c_t=R u_t+A c, A=R_prime R_transpose skew. Advection is by u and pressure force is R grad p[u]; c is an observation, not a reconstructed autonomous fluid.',
        complete_balance='F_alpha_prime+D_alpha=P_alpha+4alpha sum_i integral c_i^3(Ac)_i; P_alpha retains full p[u] and all interacting components.',
        norm_and_diffusion='gamma=1-2alpha/3; F_alpha>=gamma F(u),D_alpha=(1-alpha)D_full+alpha D_sep(c)>=(1-alpha)D_full.',
        motion_price='Absolute frame work<=4alpha||A||_F F(u). One original total-variation cap L0 bounds integral||A||_F; this is an explicit control constraint, not an established NS geometric bound.',
        carried_reserve='k_frame=4alpha||A||_F/gamma,omega_frame=exp(-integral k_frame),Z=omega_frame F_alpha; Z_prime+omega_frame D_alpha<=omega_frame P_alpha.',
        original_weight='omega_frame>=exp(-4alpha L0/gamma); original capital F_alpha(0),no later refresh of frame variation or pressure allowance.',
        open_physical_bridge='Find ONE causal compatible frame history with original finite L0 and B>=0,theta<1 that pays EVERY prefix integral omega_frame P_alpha<=B+theta integral omega_frame D_alpha. That claim is OPEN even for all coupled amplitudes.',
        conditional_continuation='The stated prefix payment gives F(u)<=M=exp(4alpha L0/gamma)(F_alpha(0)+B)/gamma. For G=||grad u||2^2 and H2=||Lap u||2^2, full NS and fixed-domain gradient interpolation give G_prime+nu H2<=Cstar nu^-7 F(u)^2 G, Cstar=7^7 Cg^8/2^16. Therefore every prefix has G(T)<=G(0)exp(Cstar nu^-7 M^2 T). Integration by parts, spatial interpolation, Gronwall and exact Lean norm alignment remain analytic,not new Lean certification.',
        scope='The balance applies to smooth integrable actual periodic or whole-space solutions with justified integration by parts. Auxiliary frame control changes the observer,not the fluid equation or forcing. Existing departure banks are not silently transplanted to this distinct full-fluid consumer.')


def actual_frame_fixtures():
    R=[[Q(3,5),Q(4,5),0],[-Q(4,5),Q(3,5),0],[0,0,1]]
    rotate=lambda w:[f.add(*(f.scale(R[i][k],w[k]) for k in range(3))) for i in range(3)]
    w=base.old.original(6,1,1);nu=Q(2,7);ut=base.old.rhs(w,nu);observed=rotate(w)
    require(not f.add(f.dot(observed,observed),f.scale(-1,f.dot(w,w))),
            'CSP10: changing the observed orthonormal frame preserves the actual pointwise norm')
    alpha=Q(1,2);pr=base.old.pressure(w);observed_pressure=-4*heat.vector_pair(cubes(observed),rotate(f.grad(pr)))
    P=(1-alpha)*base.pressure(w)+alpha*observed_pressure
    D=nu*((1-alpha)*j.diffusion(w)+alpha*diffusion(observed));rows=[]
    for speed in (Q(1,3),-Q(1,3)):
        extra=[f.scale(speed,observed[1]),f.scale(-speed,observed[0]),{}]
        measured=add(rotate(ut),extra);frame_work=alpha*derivative(observed,extra)
        rate=(1-alpha)*j.fourth_derivative(w,ut)+alpha*derivative(observed,measured)
        require(not(rate+D-P-frame_work),
            'CSP10: the actual full NS tangent and its observer rotation retain complete pressure and diffusion')
        rows.append(dict(angular_speed=str(speed),frame_work=str(j.real(frame_work)),
            full_observed_moment_rate=str(j.real(rate)),actual_pressure_work=str(j.real(P)),actual_diffusion=str(j.real(D))))
    require(j.real(alpha*derivative(observed,[f.scale(Q(1,3),observed[1]),f.scale(-Q(1,3),observed[0]),{}]))!=0,
            'CSP10: frame control can alter the observer while the same physical fluid tangent stays fixed')
    return dict(exact_original_full_fluid_fixtures=rows,alpha='1/2',
        actual_identification='Same actual original full coupled datum and same unforced NS tangent in both rows. Only observed frame speed changes; no fluid force is introduced. Analytic local NS evolution and R(t)=exp(tA)R0 identify the test.',
        scope='Observed c need not be solenoidal and is not assigned its own NS pressure; full physical p[u],drift u and viscosity are retained.')


def original_family():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    data=add(scale(A,base.old.original(1,0,0)),scale(B,base.old.original(0,1,0)),
             scale(C,base.old.original(0,0,1)))
    v=base.fine(base.original_jets(data,nu)[3],1);row=complete_operators(v,1)
    factor=A**6*B**6*C**6
    expected=[factor*(453265*A*A+544935*B*B+24186*C*C)/Q(16090775027712),
        -factor*(1530624*A*A+1575455*B*B+2159885*C*C)/Q(11493410734080),
        factor*(6868565*A*A-205754*B*B+7156000*C*C)/Q(160907750277120)]
    require(all(not(x-y) for x,y in zip(row['legs'],expected)),
            'CSP5: complete original NS derivatives retain all three signed pressure legs')
    expected_projected=factor*(1410829*A*A-10783674*B*B-24188030*C*C)/Q(160907750277120)
    expected_sum=-factor*(3342507*A*A+5604258*B*B+7613510*C*C)/Q(53635916759040)
    require(not(row['pressure']-expected_sum) and not(row['projected']-expected_projected),
            'CSP5: negative total pressure and sign-changing projected work remain distinct')
    expected_change=factor*(-3502843*A*A+6317254*B*B+3210334*C*C)/Q(160907750277120)
    require(not(row['contrast_pressure']-expected_change),
            'CSP5: the geometric component correction can either improve or weaken the original pressure sign')
    show=lambda value:str(sym.factor(ring.to_sympy(ring.convert(value))))
    independent=[]
    for amps,nu0 in [((1,1,1),Q(1,500)),((6,1,1),Q(1,5000)),((1,3,2),Q(2,7)),((1,1,3),Q(2,7))]:
        datum=base.old.original(*amps);derivatives,_=heat.se.sp.cy.velocity_time_jets(datum,nu0,3)
        r3=p.departure(add(scale(Q(1,factorial(3)),derivatives[3]),scale(nu0**3/Q(6),datum)))
        vv=base.fine(r3,1);current=complete_operators(vv,1);a,b,d=map(Q,amps);fac=a**6*b**6*d**6
        want=[fac*(453265*a*a+544935*b*b+24186*d*d)/16090775027712,
            -fac*(1530624*a*a+1575455*b*b+2159885*d*d)/11493410734080,
            fac*(6868565*a*a-205754*b*b+7156000*d*d)/160907750277120]
        require([j.real(x) for x in current['legs']]==want,
                'CSP6: independent complete original NS recurrences verify each pressure leg')
        require(j.real(current['projected'])==fac*(1410829*a*a-10783674*b*b-24188030*d*d)/160907750277120,
                'CSP6: independent actual derivatives retain every projected component output')
        D=j.real(j.diffusion(vv));Ds=j.real(diffusion(vv));require(D>0 and Ds>0,'CSP6: the actual leading diffusion is retained')
        if amps==(6,1,1):require(j.real(current['projected'])>0 and j.real(current['legs'][0])>0,
            'CSP6: the actual same-original high-amplitude branch has positive work')
        independent.append(dict(amplitudes=list(amps),nu=str(nu0),pressure_legs=[str(x) for x in want],
            projected_component_work=str(j.real(current['projected'])),full_diffusion_per_nu=str(D),separated_diffusion_per_nu=str(Ds)))
    return dict(cutoff=1,return_degree=15,pressure_legs=[show(x) for x in expected],
        total_component_pressure=show(expected_sum),projected_component_work=show(expected_projected),
        contrast_pressure=show(expected_change),independent_complete_NS_derivatives=independent,
        actual_identification='v(t)=t^3 v3+O(t^4) on one original local interval. Leg1 is positive and summed component pressure negative for all finite ABC nonzero,nu>0. Projected work is positive at A=6,B=C=1. Local PDE remainder identification is analytic.',
        no_restarts='No later sign or full-history payment follows. Fine pressure p[v] is a physically retained self-source, not identified with total fluid pressure p[u].')


def cosine(k):return {tuple(k):f.QQ_I.one/2,tuple(-z for z in k):f.QQ_I.one/2}


def actual_triangular_comparisons():
    rows=[]
    for K,m in ((0,2),(1,2),(1,4),(1,8),(2,4),(2,8)):
        ell=2*K+1;w=[cosine((0,ell,0)),f.scale(Q(1,m),cosine((0,0,m*m))),{}]
        incoming.incoming.physical(w)
        rc.equal_vectors(base.fine(p.departure(w),K),w,
                         'CSP7: comparisons retain every high physical velocity component')
        require(not base.old.pressure(w),'CSP7: the complete triangular pressure vanishes')
        rc.equal_vectors(rc.bilinear(w,w),[f.scale(-1,f.adv(w,w[0])),{},{}],
            'CSP7: the full unforced nonlinearity is the actual parent advection, not a discarded force')
        D=j.real(j.diffusion(w));Ds=j.real(diffusion(w))
        require(Ds==Q(3,2)*(ell*ell+1) and D-Ds==m*m+Q(ell*ell,m*m),
                'CSP7: the exact complete viscous metric retains transverse angular cost')
        require(j.real(stock(w))>=j.real(j.fourth(w))/3,'CSP7: norm coercivity survives even as diffusion coercivity fails')
        rows.append(dict(cutoff=K,m=m,ell=ell,full_diffusion_per_nu=str(D),
            component_diffusion_per_nu=str(Ds),diffusion_ratio=str(Ds/D)))
    return dict(exact_comparisons=rows,
        general_formula='w_m=(cos(ell y),m^-1 cos(m^2 z),0),ell=2K+1,m^2>K; D_sep=3nu(ell^2+1)/2,D_full=D_sep+nu(m^2+ell^2/m^2)',
        conclusion='For every fixed K, D_sep/D_full tends to zero. No positive uniform full-diffusion fraction survives complete alpha1 component subtraction.',
        actual_unforced_class='u=(U(y,z,t),V(z,t),0),p=0; V_t=nu V_zz,U_t+V U_y=nu(U_yy+U_zz). V is explicit decaying heat; smooth periodic linear parabolic evolution constructs U globally. Identification and global existence are analytic.',
        scope='Full-velocity comparisons, not claimed reached original-heat departures or later coupled-family seams. Positive viscosity and full parent advection remain.')


def actual_scaling():
    return dict(original_datum='kappa(6cos y+cos z,0,cos x),nu>0 fixed,K1,H>0 prescribed',
        exact_scaling='u_kappa(t)=kappa U_(nu/kappa)(kappa t); original heat, Pi,R,Q_K and full sources scale together',
        original_uniform_interval='High Sobolev local estimates give one small interval s<=s0 uniform for0<=mu<=1,including Euler. Smooth cosine data and complete NS time-jet bounds give uniform remainders.',
        actual_positive_work='At fixed sufficiently small s>0, J_sep=kappa^5[j15 s^15+O(s^16)]>0 and leg1 is likewise positive; j15>0 at ratios6,1,1.',
        actual_diffusion='D_full=nu kappa^4[d12 s^12+O(s^13)],d12>0. Thus J_sep/D_full is unbounded as kappa tends to infinity at t=s/kappa<=H; the same is true of positive leg1.',
        failed_assertion='A universal instantaneous fractional full-diffusion price with zero original allowance for separated projected work or each pressure leg fails on actual original coupled histories.',
        scope='Local PDE uniformity and actual scaling are analytic. This is not a counterexample to finite full-datum integrated allowances, complete joint pressure payment or NS regularity. No auxiliary force or restarted state is introduced.')


def main(args):
    row=inputs();geometry=universal_geometry();comparisons=actual_triangular_comparisons()
    control=frame_control();frames=actual_frame_fixtures()
    print('Complete component geometry, pressure sources and actual viscous comparison checked',flush=True)
    original=original_family();dependencies=dict(row['dependencies_sha256'])
    for name in ('physical_output_return_payment.py','physical_output_return_payment_results.json'):
        dependencies[name]=c.digest(ROOT/name)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),universal_geometry=geometry,
        actual_original_family=original,actual_unforced_diffusion_comparisons=comparisons,
        actual_original_scaling=actual_scaling(),
        physically_identified_frame_control=control,actual_original_frame_fixtures=frames,
        complete_component_norm_coercivity=True,uniform_full_diffusion_retained_at_alpha1=False,
        independent_component_pressure_depletion=False,complete_component_history_paid=False,
        complete_signed_pressure_history_paid=False,complete_independent_family_paid=False,
        arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    target=Path(__file__).with_name('physical_component_pressure_results.json');payload=json.dumps(result,indent=2)+chr(10)
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'CSP8: fresh complete replay matches every receipt byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        actual_diffusion_comparisons=len(comparisons['exact_comparisons']),independent_complete_NS_derivatives=4,
        complete_signed_pressure_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
