#!/usr/bin/env python3
"""A coercive frozen-transport candidate, with its actual NS renewal defect.

For a smooth solenoidal state u, freeze A_u=nu(-Delta)+Pi(u.grad),
 f_s=exp(-s A_u)u, C_u(f)=-2<Lambda f,Pi(u.grad f)>.
The classical projected-transport/Oseen equation has energy identity
 E_f'=-2nu Z_f and |C_u(f)|<=2||u||inf Z_f. Hence the entire positive
forecast cost V=int_0^infinity [C_u(f_s)]_+ ds is finite and
 M<=R=M+V<=M+||u||inf E/nu, on R3 and the mean-zero torus.
These are analytic all-state facts, not new Lean certificates.

The forecast agrees with the actual NS tangent at s=0. It is NOT the
nonlinear future or the full NS linearization: all coefficient variation
must be charged. For the actual tangent h, Df[h]=partial_s f+z,
 z_s+A_u z=-Pi(h.grad f), z0=0. Put
 D_s=C_h(f)-2<Lambda z,Pi(u.grad f)>-2<Lambda f,Pi(u.grad z)>.
The complete actual stock law is
 Rprime+2nu L=-[Pcrit(u)]_- + integral_{C>0} D_s
                                  +integral_{C=0}[D_s]_+.
The zero-level contribution cannot be dropped. All pressure/phase/source
positions remain. The signed complete-history renewal price is OPEN.
A bound on current acceleration norms is not an original-data allowance.

Exact full Fourier age/sensitivity jets and the physical second-jet
difference are checked. A force on a newly generated mode has zero direct
energy/critical work but changes the forecast curve. A full-pressure cube
fixture has positive included renewal at small forecast ages at sufficiently
large finite amplitude: discarding that term is invalid. This does not
determine the sign of its entire infinite-age integral. Classical decaying
ABC flow calibrates the zero-forecast case. No NS or forecast PDE is evolved
by a closed finite mode truncation, and the infinite forecast integral is
not numerically evaluated below.

The operator is classical evolutionary Oseen transport, not an identified
positive scalar Brownian kernel. Its full tangent/Weber versions have
additional deformation terms. No novelty or arbitrary-data regularity is
claimed; the exact actual-history defect is the proposed research target.
Classical operator background: the evolutionary Oseen system in
https://www.sciencedirect.com/science/article/pii/S0096300318302698 .
"""
from math import comb
import json

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
import shared_plane_history as h
import helicity_renewal as hr
import moment_bellman_obstruction as mb
import transverse_width_reserve as width
from cyclic_pressure_history import velocity_time_jets


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,(label,value))


def modes(u):return set().union(*u)
def coef(u,k):return [row.get(k,f.ZERO) for row in u]
def add(*vs):return [f.add(*(v[i] for v in vs)) for i in range(3)]
def scale(a,u):return [f.scale(a,z) for z in u]
def lap(u):return [f.lap(z) for z in u]


def equal(u,v,label):
    for x,y in zip(u,v):f.equal(x,y,label)


def transport(a,b,targets=None):
    """Full Pi(a.grad b), or its exact specified test coefficients.

    Restricting nonzero test receivers is an observable pairing, not an
    evolution or a projection of either complete parent field.
    """
    out=[{},{},{}];pressure={}
    pairs=((p,r) for p in modes(a) for r in modes(b)) if targets is None else (
        (tuple(q[i]-r[i] for i in range(3)),r) for q in targets for r in modes(b))
    for p,r in pairs:
        q=tuple(p[i]+r[i] for i in range(3));kk=sum(i*i for i in q)
        if not kk:continue
        aa=coef(a,p);adv=sum((r[i]*aa[i] for i in range(3)),f.ZERO)
        if not adv:continue
        bb=coef(b,r);div=sum((q[i]*bb[i] for i in range(3)),f.ZERO)/kk
        for i in range(3):
            out[i][q]=out[i].get(q,f.ZERO)+f.II*adv*(bb[i]-q[i]*div)
        pressure[q]=pressure.get(q,f.ZERO)-adv*div
    return [f.clean(z) for z in out],f.clean(pressure)


def generator(u,v,nu):return add(scale(nu,lap(v)),scale(-1,transport(u,v)[0]))


def C(a,b,d=None):
    # -2<Lambda b,Pi(a.grad d)>; all b receivers and a,d parents remain.
    if d is None:d=b
    return -2*hr.sobolev_pair(b,transport(a,d,modes(b))[0])


def forecast_jets(u,nu,count):
    v=[u];pressures=[]
    for _ in range(count):
        B,P=transport(u,v[-1]);pressures.append(P)
        v.append(add(scale(nu,lap(v[-1])),scale(-1,B)))
    return v,pressures


def sensitivity(u,direction,nu,v,count):
    d=[direction]
    for j in range(count):
        d.append(add(generator(u,d[-1],nu),scale(-1,transport(direction,v[j])[0])))
    return d


def age_source(u,v,j):
    return s.expand(sum(comb(j,a)*C(u,v[a],v[j-a]) for a in range(j+1)))


def variation_source(u,direction,v,d,j):
    return s.expand(sum(comb(j,a)*(C(direction,v[a],v[j-a])+C(u,d[a],v[j-a])+
                                  C(u,v[a],d[j-a])) for a in range(j+1)))


def seed_and_jets():
    u=mb.seed();nu=s.Rational(1,1024);N,P=c.nonlinear(u)
    B,p=transport(u,u);equal(scale(-1,B),N,'independent full actual source')
    f.equal(p,P,'the entire canonical pressure')
    v,fp=forecast_jets(u,nu,3);direction=v[1]
    actual,ap=velocity_time_jets(u,nu,2)
    equal(actual[1],v[1],'first forecast age matches the actual NS tangent')
    missing,mp=transport(direction,u)
    equal(actual[2],add(v[2],scale(-1,missing)),
          'the actual second derivative includes the missing advector feedback')
    require(any(missing),'frozen transport is not silently identified with the nonlinear future')
    for j in range(3):
        Eage=sum(comb(j+1,a)*hr.sobolev_pair(v[a],v[j+1-a],0) for a in range(j+2))
        Zage=sum(comb(j,a)*hr.sobolev_pair(v[a],v[j-a],2) for a in range(j+1))
        zero(Eage+2*nu*Zage,'full frozen energy identity through changing ages')
        Mage=sum(comb(j+1,a)*hr.sobolev_pair(v[a],v[j+1-a]) for a in range(j+2))
        Lage=sum(comb(j,a)*hr.sobolev_pair(v[a],v[j-a],3) for a in range(j+1))
        zero(Mage+2*nu*Lage-age_source(u,v,j),'full frozen critical balance and pressure')
    d=sensitivity(u,direction,nu,v,2)
    z=[add(d[j],scale(-1,v[j+1])) for j in range(3)]
    equal(z[0],[{},{},{}],'no fictitious initial memory in the renewal response')
    for j in range(2):
        equal(z[j+1],add(generator(u,z[j],nu),scale(-1,transport(direction,v[j])[0])),
              'complete generated response to the evolving advector')
    for j in range(2):
        defect=variation_source(u,direction,v,z,j)
        zero(variation_source(u,direction,v,d,j)-age_source(u,v,j+1)-defect,
             'every coefficient and both receiver positions of the signed renewal')
    # Independent exact cubic interpolation, not a finite-difference limit.
    values={}
    for a in [-2,-1,1,2]:
        trial=add(u,scale(a,direction));values[a]=C(trial,trial)
    zero((8*(values[1]-values[-1])-(values[2]-values[-2]))/12-
         variation_source(u,direction,v,d,0),'all three source variations by independent polynomial interpolation')
    zero(age_source(u,v,0)-2,'positive initial forecast source')
    zero(variation_source(u,direction,v,z,0)+s.Rational(9,512),'initial favorable renewal coefficient')
    return u,N,P,v,dict(input_modes=len(modes(u)),full_source_modes=len(modes(N)),canonical_pressure_modes=len(P),
        frozen_age_modes=[len(modes(x)) for x in v],actual_age_modes=[len(modes(x)) for x in actual],
        frozen_pressure_modes=[len(x) for x in fp],actual_pressure_modes=[len(x) for x in ap],
        sensitivity_modes=[len(modes(x)) for x in d],second_derivative_missing_modes=len(modes(missing)),
        missing_advector_pressure_modes=len(mp),C0='2',renewal_age0='-9/512',
        renewal_age1=str(variation_source(u,direction,v,z,1)),every_output_retained=True)


def zero_work_force(u,N):
    q=(6,4,0);selected={q,tuple(-i for i in q)}
    force=[{k:-value for k,value in row.items() if k in selected} for row in N]
    require(any(force) and not selected.intersection(modes(u)),'a real force only on absent, actually generated modes')
    zero(2*hr.sobolev_pair(u,force,0),'zero direct kinetic work')
    zero(2*hr.sobolev_pair(u,force),'zero direct critical work')
    derivative=C(force,u)+C(u,force,u)+C(u,u,force)
    zero(derivative-(20-8*s.sqrt(13)),'exact hidden-force change of the forecast curve at age zero')
    require(derivative<0,'the curve detects a force invisible to the two work labels')
    return dict(force_modes=len(modes(force)),energy_work='0',critical_work='0',
                forecast_curve_variation_at_zero=str(derivative),full_infinite_stock_variation_evaluated=False,
                imported_forced_hypotheses_claimed=False,actual_unforced_internal_realization_claimed=False)


def cube_renewal():
    u=width.datum();N,P=c.nonlinear(u)
    require((len(modes(u)),len(modes(N)),len(P))==(144,8976,8826),'all actual cube parents and canonical pressure')
    heat=C(lap(u),u);nonlinear=C(N,u)
    zero(heat+24749176752,'complete heat contribution to age-zero renewal')
    lower=s.floor(nonlinear)
    require(lower==261059790 and lower<nonlinear<lower+1,'rational enclosure of the full changing-parent contribution')
    amplitude=s.Integer(s.ceiling(-heat/nonlinear)+1)
    require(heat+amplitude*nonlinear>0,'positive included renewal at viscosity one and finite amplitude')
    require(C(u,u)==363312>0,'the positive-part selector includes a whole initial age interval')
    return dict(input_modes=144,full_source_modes=8976,full_pressure_modes=8826,
                all_parent_coefficients_retained=True,only_nonzero_test_receivers_summed=True,
                heat_renewal0=str(heat),nonlinear_renewal0_interval=[int(lower),int(lower+1)],
                positive_renewal_nu='1',positive_renewal_amplitude=str(amplitude),normalized_renewal0_lower=str(heat+amplitude*lower),
                claim_D_s_nonpositive_refuted=True,sign_of_entire_infinite_integral_decided=False,
                candidate_coercivity_or_global_payment_refuted=False)


def abc_calibration():
    u=h.waves([((0,0,1),(1,0,0),False),((0,1,0),(1,0,0),True),
               ((1,0,0),(0,1,0),False),((0,0,1),(0,1,0),True),
               ((0,1,0),(0,0,1),False),((1,0,0),(0,0,1),True)])
    equal(f.curl(u),u,'classical genuine3D ABC Beltrami field')
    N,P=c.nonlinear(u);require(not any(N) and P,'zero projected source retains a nonzero pressure')
    require(s.Matrix(list(modes(u))).rank()==3,'genuinely3D zero-forecast calibration')
    nu=s.Rational(3,7);v,pressures=forecast_jets(u,nu,3)
    for j,row in enumerate(v):
        equal(row,scale((-nu)**j,u),'the full frozen history is the exact decaying ABC history')
    d=sensitivity(u,v[1],nu,v,2)
    for j in range(2):
        equal(add(d[j],scale(-1,v[j+1])),[{},{},{}],'no hidden renewal on the exact calibration')
    return dict(canonical_pressure_modes=len(P),velocity_modes=len(modes(u)),forecast_cost='0',renewal='0',
                stock='M',scope='classical exact decaying ABC calibration at every finite amplitude; not the arbitrary-data gate')


def doubling(u,v):
    transform=lambda w,a:[{tuple(2*i for i in k):a*z for k,z in row.items()} for row in w]
    scaled,pressure=forecast_jets(transform(u,2),s.Rational(1,1024),2)
    for j,row in enumerate(scaled):
        equal(row,transform(v[j],2*4**j),'full u=2v(2x,4t) forecast scaling, no problem removed')
    return dict(periodic_stock_factor=8,periodic_renewal_factor=32,R3_stock_factor=1,R3_renewal_factor='lambda^2',
                actual_drift_renewal_still_required=True)


def bounds_and_consumer():
    E,nu,U,H,H3,CS=s.symbols('E nu U H H3 CS',positive=True)
    Zf=E/(2*nu);Zz=CS**2*H3**2*E/(2*nu**3)
    zero(2*U*Zf-U*E/nu,'the whole positive forecast has an original-state energy bank')
    zero(2*H*Zf+4*U*s.sqrt(Zf*Zz)-(E*H/nu+2*CS*U*H3*E/nu**2),
         'both generated-response receiver positions and the advector derivative are charged')
    Pplus,Pminus,L=s.symbols('Pplus Pminus L',nonnegative=True);D=s.symbols('D',real=True)
    derivative=(Pplus-Pminus)-2*nu*L-Pplus+D
    zero(derivative+2*nu*L+Pminus-D,'exact stock law keeps the favorable signed source')
    delta,B=s.symbols('delta B',positive=True);C=27*CS**6/16
    Z0=s.symbols('Z0',positive=True)
    exponent=s.simplify(C/nu**3*B*(B/(delta*nu)))
    zero(exponent-27*CS**6*B**2/(16*delta*nu**4),'native enstrophy Gronwall exponent after a genuine renewal price')
    y=s.symbols('y',nonnegative=True)
    zero(3*y**4-4*y**3+1-(y-1)**2*(3*y*y+2*y+1),
         'sharp Young absorption fixes the enstrophy coefficient before the future')
    a=s.symbols('a',positive=True)
    # The null-forecast branch is not zero when its directional variation is positive.
    zero(s.diff(s.integrate(a*s.exp(-s.Symbol('age',positive=True)),
         (s.Symbol('age',positive=True),0,s.oo)),a)-1,'positive one-sided activation at an identically zero forecast')
    return dict(stock='R=M+integral_0^infinity [C_u(exp(-s A_u)u)]_+ ds',
                initial_bound='M0+||u0||inf E0/nu',coercivity='R>=M>=0',
                frozen_tail_bank='||u||inf E_f(age)/nu, pays remaining fixed-advector forecast cost',
                full_actual_law='Rprime+2nu L=-[Pcrit]_-+Dstar',
                Dstar='integral_{C>0} D_s + integral_{C=0}[D_s]_+',
                current_norm_bound='|Dstar|<=E[||h||inf/nu+2 CS ||u||inf ||h||L3/nu^2], h=actual NS tangent',
                current_norm_bound_is_original_allowance=False,zero_level_term_retained=True,
                sufficient_open_payment='integral(Dstar-[Pcrit]_- )<=K0+(2-delta)nu integral L, K0 original, delta>0',
                after_payment='M<=B=R0+K0; integral L<=B/(delta nu); Z<=Z0 exp(27 CS^6 B^2/(16 delta nu^4))',
                all_data_payment_obtained=False,infinite_forecast_integral_numerically_evaluated=False,
                new_Lean_certification=False)


def main():
    u,N,P,v,jets=seed_and_jets()
    print(json.dumps(dict(full_NS_jets=jets,zero_work_force=zero_work_force(u,N),
        positive_renewal=cube_renewal(),exact_calibration=abc_calibration(),
        scaling=doubling(u,v),candidate=bounds_and_consumer(),
        scope=dict(stock_definition_and_physical_evolution='analytic R3 and normalized mean-zero T3',
                   infinite_age_PDE_or_derivative_Lean_certified=False,full_original_data_continuation_bound_proved=False,
                   current_state_initial_cap_proved_analytically=True,full_renewal_history_paid=False,
                   forecast_assumed_actual_NS_future=False,forecast_assumed_full_NS_linearization=False,
                   new_Galerkin_evolution=False,new_NS_blowup=False)),indent=2,sort_keys=True))


if __name__=='__main__':main()
