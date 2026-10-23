#!/usr/bin/env python3
"""Fixed-weight and upper-envelope caloric stocks need a history allowance.

On the normalized period2pi torus, put
 u_A=A(sin y,0,sin x-sin(x+y)), viscosity nu>0.
These are actual unforced triangular NS data. Their smooth solution has
 U_t=nu Uyy, W_t+U Wx=nu Delta W and canonical pressure zero.
The entire caloric forecast agrees with the actual triangular evolution:
its heated vertical coefficient never advects a z-independent receiver.
The full nonlinear source is vertical, so the relative sensitivity source
B_(H_sN)f vanishes at every auxiliary age, z=0 and Rcprime=-2nu L.
This all-age structural argument is analytic, not inferred from jets.

Write M=||Lambda^(1/2)u||_2^2, L=||Lambda^(3/2)u||_2^2. Exact Fourier
calculation gives
 E=3A^2/2, Z=2A^2, M=(1+sqrt2/2)A^2,
 L=(1+sqrt2)A^2, C_u=(sqrt2-1)A^3/2,
 Mprime=-2nu L+C_u and Eprime=-4nu A^2<0.
For ANY fixed a>=0,b>0 choose A=32nu(a+b)/b. Then
 (a Rc+b M)prime=A^2 nu(a+b)(14sqrt2-18)>A^2 nu(a+b)>0.
Thus every positive weight on M fails, even though these flows are
classically regular and Rc by itself pays their entire history.
For a=b=nu=1, A64 gives a strict rate greater than2^13.

The separate all-mode certificate caloric_reserve_growth proves Rcprime>250
on genuinely3D data at viscosity1. Together they exclude all nonzero fixed
nonnegative combinations a Rc+b M as universal decreasing stocks on the
periodic state class. The b=0 edge reuses that certificate's unchanged helpers and
is replayed by the derivative/value consumer below. Amplitude/time rescaling u_nu(t)=nu u_1(nu t)
gives Rc_nu(nu u)=nu^2 Rc_1(u) and rates scaled by nu^3.
Parabolic spatial rescaling transfers strict signs to a unit-period torus.

The additional value observation certifies Rc-M>350 at that same genuine3D
counterexample, while retaining Rcprime>250. Hence max(Rc,M) selects the
strictly growing Rc branch and also fails to be universally decreasing.
The conclusion also covers a current-state correction that vanishes
throughout the region Rc>M. The extra C_a(f,f) observation has full-PDE
error4U sqrt(Jf If)+2U Jf and remaining-age cost U_T E_f(T). It is
integrated with the same exact degree22 polynomial quadrature, complete
residual comparison and outward arithmetic. No branch is selected from a
finite-head value or from the derivative sign alone.

No finite original-data allowance is excluded. In the triangular class,
Rc(t)+2nu integral L=Rc0 and proper coercivity M<=Phi(Rc), where
Phi(R)=2R+S_D^6 R^2/nu^2. Consequently
 a Rc(t)+b M(t)+2a nu integral L
 <=a Rc0+b M0+b[Phi(Rc0)-M0].
The final allowance is nonnegative and finite from the original datum;
it is not reset at a new time interval. This is a consumer of the existing
class payment, not an arbitrary-parent regularity theorem.

The continuum class identification, strict-sign continuity under small
smooth genuinely3D perturbations, and proper-coercivity application are
analytic. The checker certifies finite Fourier identities and parameter
algebra; no new Lean declaration, axiom, NS numerical trajectory or
finite-energy whole-space counterexample is asserted. Datum-dependent
weights, nonlinear geometric accounts and finite-K prices remain open.
"""
import argparse
from fractions import Fraction as Q
import time
import json
import numpy as np
from scipy.integrate import DOP853
import caloric_reserve_growth as g
import sympy as s
import frozen_transport_reserve as fr
import caloric_parent_forecast as caloric


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(expr,label):require(s.simplify(s.expand(expr))==0,label)


def datum():
    return fr.h.waves([((0,1,0),(1,0,0),False),((1,0,0),(0,0,1),False),
                       ((1,1,0),(0,0,-1),False)])


def physical():
    u=datum();N,P=fr.c.nonlinear(u)
    require(not u[1] and not N[0] and not N[1] and not P,
            'Complete triangular nonlinear source and canonical pressure')
    for k in fr.modes(u):
        require(k[2]==0,'Receiver is independent of the vertical coordinate')
        require(sum((k[j]*fr.coef(u,k)[j] for j in range(3)),fr.f.ZERO)==fr.f.ZERO,
                'Exact full divergence-free datum')
    for k in u[0]:require(k[0]==k[2]==0,'The horizontal parent depends only on y')
    E=s.simplify(fr.hr.sobolev_pair(u,u,0));Z=s.simplify(fr.hr.sobolev_pair(u,u,2))
    M=s.simplify(fr.hr.sobolev_pair(u,u));L=s.simplify(fr.hr.sobolev_pair(u,u,3))
    C=s.simplify(2*fr.hr.sobolev_pair(u,N))
    zero(E-s.Rational(3,2),'Exact initial energy');zero(Z-2,'Exact gradient energy')
    zero(M-1-s.sqrt(2)/2,'Exact critical moment');zero(L-1-s.sqrt(2),'Exact viscous critical cost')
    zero(C-(s.sqrt(2)-1)/2,'The phase gives positive actual critical cubic work')
    zero(fr.hr.sobolev_pair(u,N,0),'Nonlinear kinetic work is zero')
    # Finite consistency checks support the structural all-age argument above.
    nu=s.Rational(2,7);a,f,pp=caloric.forecast_jets(u,nu,3)
    actual,ap=fr.velocity_time_jets(u,nu,3);n=caloric.heat_jets(N,nu,2)
    for j in range(4):
        fr.equal(actual[j],f[j],'Actual triangular and caloric age jets coincide')
        require(not f[j][1] and all(k[2]==0 for k in fr.modes(f[j])),
                'The projected forecast retains the complete invariant class')
        for i in range(3):
            action,pressure=fr.transport(n[i],f[j])
            fr.equal(action,[{},{},{}],'Full heated nonlinear source annihilates the receiver')
            require(not pressure,'No dropped pressure in the annihilator identity')
    require(all(not p for p in pp+ap),'No pressure output at the checked full ages')
    return dict(input_modes=len(fr.modes(u)),complete_nonlinear_modes=len(fr.modes(N)),
                canonical_pressure_modes=len(P),E=str(E),Z=str(Z),M=str(M),L=str(L),C=str(C),
                actual_forecast_jets_checked=4,nonlinear_receiver_actions_checked=12,
                all_age_Rc_law_analytic='Rcprime+2nu L=0',
                actual_kinetic_energy_rate='-4nu A^2',actual_critical_rate='-2nu L+C',
                no_external_force=True,finite_closed_NS_evolution=False)


def weights():
    a=s.symbols('a',nonnegative=True);b,nu=s.symbols('b nu',positive=True)
    A=s.symbols('A',positive=True);L0=1+s.sqrt(2);C0=(s.sqrt(2)-1)/2
    rate=-2*(a+b)*nu*A*A*L0+b*A**3*C0
    chosen=32*nu*(a+b)/b
    factor=s.simplify(rate.subs(A,chosen)/(chosen**2*nu*(a+b)))
    zero(factor-14*s.sqrt(2)+18,'The complete fixed-weight rate')
    # sqrt2>7/5 follows by squaring positive quantities. No decimal sign test.
    require(s.Rational(7,5)**2<2,'Exact positive square-root lower bound')
    zero(14*s.Rational(7,5)-18-s.Rational(8,5),'A strict rational margin')
    require(s.Rational(8,5)>1,'The full rate exceeds the displayed lower bound')
    explicit=s.simplify(rate.subs({a:1,b:1,nu:1,A:64}))
    require(s.Rational(4096)*s.Rational(16,5)>2**13,'Explicit A64 margin above2^13')
    zero(explicit-4096*(28*s.sqrt(2)-36),'Explicit positive unit-weight derivative')
    # Original-data finite allowance for this actual class is still possible.
    r,m,S,nn=s.symbols('r m S nn',nonnegative=True)
    Phi=lambda x:2*x+S**6*x*x/nu**2
    require(s.diff(Phi(r),r).is_nonnegative,'Proper modulus is increasing on nonnegative stocks')
    zero((a*r+b*m+2*a*nu*nn)-(a*(r+2*nu*nn)+b*m),
         'The same already-spent dissipation is carried across composition')
    return dict(quantifier='forall nu>0,a>=0,b>0, exists smooth actual unforced periodic datum',
                stock='a Rc+b M',chosen_amplitude=str(chosen),
                full_rate_factor=str(factor),strict_lower='A^2 nu(a+b)',
                explicit_A64_a1_b1_nu1_rate=str(explicit),explicit_rate_lower='>2^13',
                b_zero_edge='caloric_reserve_growth identity/verifier; full derivative replay in the envelope consumer',
                all_nonzero_fixed_nonnegative_weights_monotone=False,
                source_state_independent_weights_refuted=True,datum_dependent_weights_refuted=False,
                finite_original_K_refuted=False,
                triangular_original_allowance='b[Phi(Rc0)-M0]>=0, Phi(R)=2R+S_D^6 R^2/nu^2',
                triangular_integrated_law='a Rc(t)+b M(t)+2a nu integral L <=a Rc0+b M0+b[Phi(Rc0)-M0]',
                arbitrary_reciprocal_parent_history_payment=False)


def envelope_value():
    """Add a value observation to the existing full derivative certificate.

    This uses the prior verifier's exact operators, polynomial witnesses,
    residual comparison and quadrature helpers, without editing its source.
    The extra observation is integral C_a(F,F), so Rc-M has a complete
    signed enclosure. Its error is4U sqrt(Jf If)+2U Jf plus U_T E_f(T).
    The sign of the derivative alone cannot select the active max branch.
    """
    g.arithmetic_check();started=time.monotonic();N=14;T=3.
    geometry=g.source_geometry();m=g.model(N);d=m['d'];n=len(d)
    dfull=np.concatenate([d,m['outd']]);weight=np.sqrt(d);werr=2.**-40
    for value in set(d):
        root=Q(float(np.sqrt(value)))
        require((root-Q(werr))**2<=Q(float(value))<=(root+Q(werr))**2,
                'The exact critical multiplier is enclosed')
    l1b=g.group_l1(m['u'],16);l1h=g.group_l1(m['source'],256)
    groups={name:{r:g.Matrix(M,m[out][r],N,l1[r]/scale,scale) for r,M in m[name].items()}
            for name,out,scale,l1 in [('B','Bo',16,l1b),('H','Ho',256,l1h)]}
    nodes=g.gauss_nodes();y=np.zeros(2*n);y[:n]=16*m['init']
    for k in fr.modes(m['u']):
        if k<(0,0,0):continue
        ix=m['index'][k]
        for j,z in enumerate(fr.coef(m['u'],k)):
            require(Q(float(y[3*ix+j]))==16*Q(str(z.y)),'The literal initial datum')
    def combo(box,t,v,scale):
        ans=np.zeros(n)
        for r,M in box.items():ans+=scale*np.exp(-r*t)*(M@v)
        return ans
    def rhs(t,state):
        f,z=state[:n],state[n:]
        return np.concatenate([-d*f-combo(m['B'],t,f,16),
                               -d*z-combo(m['B'],t,z,16)-combo(m['H'],t,f,256)])
    solver=DOP853(rhs,0.,y,T,rtol=1e-11,atol=1e-13)
    previous=y.copy();previous_time=Q(0);jf=jg=0.;I=(Q(0),Q(0));C=(Q(0),Q(0));steps=0
    print(json.dumps(dict(status='joint stock witness started',parent_geometry=geometry)),flush=True)
    while solver.status=='running':
        require(np.array_equal(solver.y,previous) and Q(solver.t)==previous_time,
                'Literal shared endpoints and times, independent of solver accuracy')
        left=previous;solver.step();require(solver.status!='failed','Finite proposal available')
        right=solver.y.copy();tright=Q(solver.t);h=tright-previous_time
        require(h>0,'A genuine continuous positive-width interval')
        mid=(tright+previous_time)/2
        coeff,rad=g.centered_curve(solver.dense_output(),left,right)
        P=g.Poly(coeff[:n],rad);Z=g.Poly(coeff[n:],rad)
        BF={r:M.apply(P) for r,M in groups['B'].items()}
        BZ={r:M.apply(Z) for r,M in groups['B'].items()}
        HF={r:M.apply(P) for r,M in groups['H'].items()}
        exps=g.setup_exp(sorted(set(l1b)|set(l1h)),mid,h)
        r0,r1=g.residual(P,Z,BF,BZ,HF,exps,h,d,dfull,l1b,l1h)
        jf=g.add(jf,r0);jg=g.add(jg,r1)
        ilo,ihi=g.output(P,Z,BF,BZ,HF,exps,h,nodes,weight,werr,n)
        clo,chi=g.output(P,Z,{}, {},BF,exps,h,nodes,weight,werr,n)
        da=sum(exps[r][1]*l1b[r] for r in l1b)
        dn=sum(exps[r][1]*l1h[r] for r in l1h)
        pf,pz=Q(P.bound()),Q(Z.bound());dmax=Q(float(d.max()))
        ierr=4*h*dmax*dn*pf*pf+8*h*dmax*da*pf*pz
        cerr=4*h*dmax*da*pf*pf
        I=(Q(g.qlo(I[0]+ilo-ierr)),Q(g.ru(I[1]+ihi+ierr)))
        C=(Q(g.qlo(C[0]+clo-cerr)),Q(g.ru(C[1]+chi+cerr)))
        previous=right.copy();previous_time=tright;steps+=1
        if steps%40==0:
            print(json.dumps(dict(status='joint stock continuous slabs enclosed',steps=steps,time=solver.t,
                                  C_lower=float(C[0]),C_upper=float(C[1]),Jf=jf,Jg=jg,
                                  seconds=time.monotonic()-started)),flush=True)
    require(solver.status=='finished' and previous_time==Q(T),'The entire prescribed interval is covered')
    L=256*(Q(3,2)+Q(3,2)*Q(g.su(Q(2))))
    derivative=g.final_bounds(jf,jg,I,(right[:n],right[n:]),576,40,896,T,L)
    comparison=4*40*Q(g.su(Q(jf)*288))+2*40*Q(jf)
    _,_,endpoint_norm=P.evaluate((Q(1,2),Q(1,2)))
    EF=(Q(g.su(2*Q(endpoint_norm)**2))+Q(g.su(Q(jf))))**2
    e1=g.exp_bounds(Q(3))[1];e2=g.exp_bounds(Q(6))[1]
    Ut=16*(Q(g.su(Q(3)))*e1+e2)
    tail=Ut*EF;gaplo=C[0]-comparison-tail;gaphi=C[1]+comparison+tail
    require(derivative['reserve_derivative_lower']>250,'Complete physical derivative sign retained')
    require(gaplo>350,'Complete value enclosure selects the growing Rc branch')
    return dict(genuine3D_data='16(W-N(W)), W=(sin z,sin x,sin y), nu1',
                forecast_C_integral_lower=g.qlo(C[0]),forecast_C_integral_upper=g.ru(C[1]),
                value_comparison_error_upper=g.ru(comparison),value_age_tail_upper=g.ru(tail),
                Rc_minus_M_lower=g.qlo(gaplo),Rc_minus_M_upper=g.ru(gaphi),
                active_max_branch='Rc strictly exceeds M',max_right_derivative_lower='>250',
                corrections_supported_only_on_M_ge_Rc_refuted=True,
                physical_derivative_certificate=derivative,head=N,age=T,steps=steps,
                actual_unforced_NS_tangent=True,all_modes_all_ages=True,
                finite_closed_NS_evolution=False,analytic_computational_not_Lean=True,
                seconds=time.monotonic()-started)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--algebra-only',action='store_true')
    args=parser.parse_args();p=physical();w=weights()
    e=dict(tested=False) if args.algebra_only else envelope_value()
    print(json.dumps(dict(physical=p,weights=w,envelope=e,
        scope=dict(analytic_not_new_Lean=True,new_Lean_declarations=0,new_axioms=0,
                   new_physical_NS_numerical_runs=0,whole_space_counterexample=False,
                   fixed_weight_monotonicity='REFUTED',
                   max_envelope_monotonicity='not replayed' if args.algebra_only else 'REFUTED',
                   arbitrary_original_data_payment='OPEN',arbitrary_data_R3_T3_regularity='OPEN',
                   genuine3D_perturbation='analytic strict-sign continuity; no explicit perturbation radius claimed')),
        indent=None if not args.algebra_only else 2,sort_keys=True),flush=True)


if __name__=='__main__':main()
