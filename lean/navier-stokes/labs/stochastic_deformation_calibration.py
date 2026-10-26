#!/usr/bin/env python3
"""Calibrate two magnitude bounds against actual unforced NS histories.

Analytic PDE/ODE/probability statements with exact algebraic and complete
Fourier checks. No new Lean theorem, numerical NS trajectory or singularity
is claimed. Arbitrary-data unforced regularity on R3/T3 remains OPEN.

1. The stronger pressure detector from joint_pressure_sector_crossing.py
also has an ACTUAL exit, while the original geometric reserve decreases.
Use its fixed two-phase projection Q, A=2^19, unchanged rational shape d,
and original u_r=A b+r d with22<=r<=24. Let P be canonical pressure,
 p1=P(b,d)+P(d,b), p2=P(d,d), Ld=DN(b)[d], Nd=N(d).
Their pressure supports are disjoint and every p1 coefficient has rational
ordinary modulus. Put H1=2P(b,Ld),
 H2=2P(b,Nd)+2P(d,Ld), H3=2P(d,Nd),
 V1=2P(Delta b,d)+2P(b,Delta d), V2=2P(d,Delta d).
Here2P always denotes the sum of BOTH ordered positions. The actual
pressure and its full time derivative are
 p=A r p1+r^2 p2,
 p_t=A^2 r H1+A r V1+A r^2 H2+r^2 V2+r^3 H3.
Every newly generated pressure output is retained.

For sigma=547723/1048576, exact norm bounds give
 ||p_t-sigma A p||W0 <(1/2000) A||p||W0
uniformly over22<=r<=24. Thus the actual right ordinary norm derivative
is >A||p||W0/2, without replacing complex moduli by Gaussian l1 sums.
The old defect norms increase and the actual coherent amplitude decreases.
The receiver factor of Phi(Pcap) increases with each defect norm and
decreases with A even when Pcap is held fixed. Exact rational bounds give
 Phi_P(22)<1<Phi_P(24), Phi_P=Phi(||p||W0).
It follows that the specified Q-tracked exact-pressure region, and also
the split-pressure region, have actual strict-interior exits by local
NS continuous dependence. These are analytic local PDE constructions,
not closed Fourier or norm-curve evolutions. The exact sign bounds below
give Rprime<-A^3 at EVERY original datum in this interval; continuity
retains this through a reached exit. Failure of this norm certificate
does not identify physical growth. No invariance claim for the union over
all alternative decompositions is refuted.

2. The actual stochastic Jacobian can be exponentially more costly than
the actual vorticity, even in an exact, globally regular3D flow. On the
normalized period-2pi torus set
 b_ABC=(sin z+cos y,sin x+cos z,sin y+cos x),
 u=A exp(-nu t)b_ABC, p=A^2 exp(-2nu t)(3-|b_ABC|^2)/2.
This is an exact unforced NS history: div b=0,curl b=b,Delta b=-b.
Its actual BKM integral up to H=1/nu is sqrt6(A/nu)(1-exp(-1)).

For COMMON additive Brownian noise dX=u(t,X)dt+sqrt(2nu)dW,
J=D_label X satisfies J'=Du(t,X)J with no spatial-noise derivative.
Let G(t)=E sup_label||J_t||op, retaining THIS E/sup order. Then
 (1/(2nu))exp[-22500pi^2+A/(3nu)]
 <=int_0^(1/nu)G(t)dt <=(1/nu)exp(2A/nu).
In particular, no uniform polynomial in any fixed finite set of initial
Sobolev norms, energy and1/nu bounds this Jacobian integral for the whole
actual family. Finite exponential original-data allowances remain valid.

Here is the analytic argument supported by the exact constants below.
At x*=(-pi/4)^3, b=0 and M=Db is symmetric with eigenvalues
sqrt2,-1/sqrt2,-1/sqrt2. Write P for the expanding line, Q=I-P.
The entire trigonometric field obeys
 ||Db(x*+z)-M||op<=sqrt2|z|,
 |b(x*+z)-Mz|<=|z|^2/sqrt2.
In time tau=(A/nu)(1-exp(-nu t)), remove the continuous noise path a.
If sup|a|<=delta=1/100, the hyperbolic Green operator with boundary
Qy(0)=0,Py(L)=0 has norm<=3/sqrt2. On ||y||<=4delta its fixed-point
map has size<=3delta+(75/2)delta^2<4delta and Lipschitz constant15delta<1.
Thus some actual label stays within5delta=1/20 of x* through the horizon.
Along it, J evolves by M+E with ||E||<=sqrt2/20. For w=J e, where e is
the unit expanding eigenvector, the cone |Qw|<=e.w is invariant:
its boundary has derivative<=(-3/sqrt2+1/5)(e.w)<0. Inside,
(e.w)'>=(sqrt2-1/10)(e.w)>(e.w), giving ||J||>=exp(tau).

The selected label may depend on the whole noise path. This is permitted
for a lower bound on the spatial SUPREMUM AFTER noise; it is not an
adapted random initial particle or a change to the physical fluid. Flow
derivatives are taken at fixed noise and ordinary initial labels. The
supremum is measurable by continuity and a countable dense label set.
Brownian scaling gives an amplitude-independent small-ball event.
For a=delta/sqrt6, stopped cos(pi x/(2a)) in each coordinate gives its
survival probability>=exp(-pi^2/(8a^2)); independence yields the explicit
three-dimensional event bound exp(-22500pi^2). No probability is omitted.
On that event the SAME actual Jacobian grows as above. Conversely
||Db||F=sqrt3<2 yields the deterministic upper bound exp(2A/nu).

The physical Cauchy formula instead retains the transported initial
vorticity and its noise correlation:
 omega(t,x)=E[J_t(A_t(x))omega0(A_t(x))].
It gives the exactly decaying ABC vorticity. Taking all directions and
moving the absolute value and supremum outside that expectation can
severely overcharge this regular history. Retaining a vector while losing
its correlation is not proved sufficient either. The general original-data
bound for G, or a smaller justified physical history, remains OPEN.

3. There is an original-data payment on EVERY actual smooth prefix, at
every amplitude on R3 and the torus, for a weaker deformation quantity.
Set E=||u||2^2, Z=||grad u||2^2, and prescribe H. The nonnegative bank
 B_log(t)=sqrt((H-t)E(t)/(2nu))
satisfies B_log'+sqrt(Z)<=0, from E'=-2nu Z and a scalar square.
Volume preservation of the SAME noisy flow then gives, pathwise,
 ||log||J_t||op||L2_label
 <=int_0^t sqrt(Z(s))ds <=sqrt(H E0/(2nu)), t<=H.
Indeed det J=1 implies ||J||op>=1, and log||J||op is bounded above by
the accumulated |Du(s,X_s)|F, whose label L2 norm is sqrt(Z(s)).
This also prices the measure of labels with ||J_t||op>=exp(L) by
H E0/(2nu L^2), including on R3 without assuming grad u is in L1.
The bank carries remaining energy and horizon at joins, without resetting.
This is a mean-logarithmic bound, NOT an expected spatial maximum or a
continuation estimate. It also follows from energy/volume structure in
averaged models; those properties alone cannot close the physical gap.

Smooth averaged-model velocities still have noisy flows and kinematic
Biot--Savart identities. What fails is the UNFORCED NS evolution/Cauchy
identification without an extra transported curl-source term.
Reference: Constantin--Iyer, CPAM61(2008),330--345, Theorem2.2,
Proposition2.7 and Remark2.8,
https://web.math.princeton.edu/~const/detsnsnew.pdf .
The stochastic identification, shadowing and probability arguments above
are analytic; the checker certifies their finite algebraic ingredients,
not Brownian integration or continuum inequalities in Lean. No novelty
priority or finite-energy whole-space ABC example is claimed.
"""
import json

import sympy as s

import full_pressure_entropy_weight as prior
import joint_pressure_sector_crossing as crossing

f,c,fr=prior.f,prior.c,prior.fr
require,zero=c.require,c.zero


def pressure_cross(v,w):
    return f.add(prior.pressure(v,w),prior.pressure(w,v))


def joint_sector_departure():
    b,dx=prior.fields();d=fr.add(dx,fr.scale(s.Rational(1,2),prior.rotate(dx)))
    a=s.Integer(2)**19;sig=s.Rational(547723,1048576);r=s.Integer(24)
    ld,nd=c.tangent(b,d),c.nonlinear(d)
    p1,p2=pressure_cross(b,d),prior.pressure(d,d)
    require(not(set(p1)&set(p2)), 'mixed and self pressure output supports are disjoint')
    require(all(not(z.x and z.y) for z in p1.values()), 'ordinary p1 moduli are exactly rational')
    h1=pressure_cross(b,ld)
    h2=f.add(pressure_cross(b,nd),pressure_cross(d,ld));h3=pressure_cross(d,nd)
    v1=f.add(pressure_cross(fr.lap(b),d),pressure_cross(b,fr.lap(d)));v2=pressure_cross(d,fr.lap(d))
    norm=lambda poly:prior.norm([poly])
    p1norm,p2upper=norm(p1),norm(p2)
    response=dict(H1=norm(f.add(h1,f.scale(-sig,p1))),H2=norm(f.add(h2,f.scale(-sig,p2))),
                  H3=norm(h3),V1=norm(v1),V2=norm(v2))
    err=(response['H1']/p1norm+response['V1']/(a*p1norm)+r*response['H2']/(a*p1norm)
         +r*response['V2']/(a*a*p1norm)+r*r*response['H3']/(a*a*p1norm))
    require(err<s.Rational(1,2000) and sig-err>s.Rational(1,2), 'uniform full pressure right norm rate exceeds A/2')
    norms=[prior.norm(crossing.observed_rows(d,j)) for j in range(3)]
    lower24=crossing.detector(a,[r*x for x in norms],a*r*p1norm)
    upper22=crossing.detector(a,[22*x for x in norms],a*22*p1norm+22**2*p2upper)
    require(upper22<1<lower24, 'the ordinary full-pressure boundary lies strictly between22and24')
    for q in [s.Integer(22),s.Integer(24)]:
        u=fr.add(fr.scale(a,b),fr.scale(q,d));n,pressure=fr.c.nonlinear(u)
        tangent=fr.add(fr.lap(u),n);pt=pressure_cross(u,tangent)
        f.equal(pressure,f.add(f.scale(a*q,p1),f.scale(q*q,p2)), 'same actual full pressure')
        f.equal(pt,f.add(f.scale(a*a*q,h1),f.scale(a*q,v1),f.scale(a*q*q,h2),f.scale(q*q,v2),f.scale(q**3,h3)),
                'full pressure derivative includes every internally generated parent')
        zero(c.sobolev_pair(u,tangent,0)+c.moment(u,2), 'actual unforced energy loss')
    x,y,z,aa=s.symbols('x y z aa',positive=True)
    t=aa*(4+2*x+y)+z+x*y
    receiver=(aa+x)*t/((aa-x)**2*(2*aa-y)**2)
    tn=4+2*x+y+(z+x*y)/aa
    positive=2/aa+x/(aa*aa*(1+x/aa))+(z+x*y)/(aa*aa*tn)+2*x/(aa*aa*(1-x/aa))+2*y/(aa*aa*(2-y/aa))
    zero(s.diff(receiver,aa)/receiver+positive, 'loss of actual coherent amplitude increases the receiver factor')
    # Uniform physical Rprime bound on the ENTIRE original parameter interval.
    dc=prior.norm(d);wd=prior.norm(f.curl(d))
    hcap=prior.norm(fr.lap(b))+r*prior.norm(ld)+(r*prior.norm(fr.lap(d))+r*r*prior.norm(nd))/a
    wc=prior.norm(f.curl(fr.lap(b)))+r*prior.norm(f.curl(ld))+(r*prior.norm(f.curl(fr.lap(d)))+r*r*prior.norm(f.curl(nd)))/a
    mdev=2*r*dc+((r*dc)**2+2*r*wd)/a
    rate=s.Rational(3,2)*(-2+(mdev*(1+r*dc/a)*hcap+(2+mdev/a)*wc)/a)
    require(rate<-1, 'the actual regularized geometric reserve decreases through the stronger detector exit')
    return dict(PhiP22_upper=str(upper22),PhiP24_lower=str(lower24),pressure_relative_error=str(err),
                actual_geometric_R_rate_upper_coefficient=str(rate),actual_Q_region_invariance=False,
                physical_depletion_failure=False,analytic_actual_NS_transfer=True,
                new_mode_pressure_tangent=len(pt),all_decomposition_union_invariance='NOT TESTED')


def abc_constants():
    waves=[((0,0,1),(1,0,0),False),((0,1,0),(1,0,0),True),
           ((1,0,0),(0,1,0),False),((0,0,1),(0,1,0),True),
           ((0,1,0),(0,0,1),False),((1,0,0),(0,0,1),True)]
    fourier=fr.h.waves(waves);nonlinear,pressure=fr.c.nonlinear(fourier)
    fr.equal(nonlinear,[{}, {}, {}], 'entire actual ABC projected nonlinearity vanishes')
    fr.equal(f.curl(fourier),fourier, 'entire ABC vorticity is the actual curl')
    fr.equal(fr.lap(fourier),fr.scale(-1,fourier), 'entire actual viscous ABC decay')
    f.equal(pressure,f.add({(0,0,0):f.QQ_I(s.Rational(3,2))},f.scale(-s.Rational(1,2),f.dot(fourier,fourier))),
            'entire canonical ABC pressure, including its zero mean')
    zero(c.moment(fourier,0)-3, 'original normalized ABC energy')
    require(s.Matrix(list(fr.modes(fourier))).rank()==3, 'the actual regular example is genuinely three dimensional')
    x,y,z=s.symbols('x y z',real=True);coords=(x,y,z)
    b=s.Matrix([s.sin(z)+s.cos(y),s.sin(x)+s.cos(z),s.sin(y)+s.cos(x)])
    db=b.jacobian(coords);star={v:-s.pi/4 for v in coords}
    zero(s.trace(db), 'actual ABC incompressibility')
    for i in range(3):zero(sum(s.diff(b[i],v,2) for v in coords)+b[i], 'actual ABC viscous eigenfield')
    curl=s.Matrix([s.diff(b[2],y)-s.diff(b[1],z),s.diff(b[0],z)-s.diff(b[2],x),s.diff(b[1],x)-s.diff(b[0],y)])
    for i in range(3):zero(curl[i]-b[i], 'actual Beltrami vorticity')
    for value in b.subs(star):zero(value, 'actual hyperbolic stagnation point')
    zero(b.dot(b).subs({v:s.pi/4 for v in coords})-6, 'the Cauchy upper bound sqrt6 is attained')
    p=(3-b.dot(b))/2
    for i in range(3):zero((db*b)[i]+s.diff(p,coords[i]), 'actual nonlinear advection and canonical pressure cancel')
    matrix=db.subs(star);project=s.ones(3)/3;other=s.eye(3)-project
    require(matrix==matrix.T, 'symmetric stagnation strain')
    require(project*project==project and project*other==s.zeros(3), 'orthogonal expanding and stable projections')
    require(matrix*project==s.sqrt(2)*project and matrix*other==-other/s.sqrt(2), 'exact hyperbolic eigenvalues')
    zero(s.trigsimp(sum(v*v for v in db))-3, 'uniform Frobenius gradient bound')
    counts=[0,0,0]
    for value in db:
        if value==0:continue
        involved=[j for j,v in enumerate(coords) if v in value.free_symbols]
        require(len(involved)==1, 'each nonzero gradient entry has one trigonometric coordinate')
        j=involved[0];require(value in [s.sin(coords[j]),-s.sin(coords[j]),s.cos(coords[j]),-s.cos(coords[j])],
                               'global unit Lipschitz entry bound')
        counts[j]+=1
    require(counts==[2,2,2], 'global squared gradient difference is bounded by2|z|^2')
    delta=s.Rational(1,100);radius=4*delta;green=3/s.sqrt(2)
    map_upper=green*(s.sqrt(2)*delta+(radius+delta)**2/s.sqrt(2))
    contraction=s.simplify(green*s.sqrt(2)*(radius+delta))
    require(radius-map_upper==s.Rational(1,160) and contraction==s.Rational(3,20),
            'uniform shadowing fixed-point margins, independent of amplitude and time')
    epsilon=s.sqrt(2)*(radius+delta)
    growth=s.sqrt(2)-s.sqrt(2)*epsilon
    boundary_margin=3/s.sqrt(2)-2*s.sqrt(2)*epsilon
    require(c.enclosure(growth-1)[0]>0 and c.enclosure(boundary_margin)[0]>0, 'true Jacobian expanding cone margins')
    half=s.Rational(1,2)
    require(1+half+half**2/2>s.Rational(3,2), 'positive exponential Taylor lower bound gives1-exp(-1/2)>1/3')
    width=delta/s.sqrt(6);prob_exponent=s.simplify(3*s.pi**2/(8*width**2))
    zero(prob_exponent-22500*s.pi**2, 'all three Brownian small-ball costs are retained')
    q=s.symbols('q',real=True);eigenfunction=s.cos(s.pi*q/(2*width));killed=s.pi**2/(8*width**2)
    zero(s.diff(eigenfunction,q,2)/2+killed*eigenfunction, 'stopped-cosine Brownian survival eigenfunction')
    zero(eigenfunction.subs(q,width), 'zero killed-boundary value')
    zero(eigenfunction.subs(q,-width), 'zero opposite killed-boundary value')
    return dict(ABC_is_exact_global_unforced_NS=True,initial_energy='3A^2',actual_BKM='sqrt6(A/nu)(1-exp(-1)) at H=1/nu',
        stagnation_eigenvalues=['sqrt2','-1/sqrt2','-1/sqrt2'],noise_radius=str(delta),
        shadowing_map_margin=str(radius-map_upper),shadowing_contraction=str(contraction),
        cone_growth_lower='1 per internal time',cone_boundary_margin=str(boundary_margin),
        probability_lower='exp(-22500pi^2)',jacobian_integral_lower='exp(-22500pi^2+A/(3nu))/(2nu)',
        jacobian_integral_upper='exp(2A/nu)/nu',uniform_polynomial_Jacobian_prices='REFUTED analytically',
        finite_original_exponential_allowance='ESTABLISHED for exact ABC family',
        expectation_sup_order='E sup_label opnorm J',adapted_random_initial_label_asserted=False,
        Brownian_ODE_and_continuum_transfer='analytic, not Lean-certified')


def mean_log_bank():
    h,e,z,nu=s.symbols('h e z nu',positive=True)
    bank=s.sqrt(h*e/(2*nu))
    spent=s.diff(bank,h)+2*nu*z*s.diff(bank,e)-s.sqrt(z)
    square=(s.sqrt(e/(2*nu))-s.sqrt(h*z))**2/(2*bank)
    zero(spent-square, 'one original energy and horizon bank pays the accumulated L2 logarithmic deformation')
    return dict(bank='sqrt((H-t)E(t)/(2nu))',initial_allowance='sqrt(H E0/(2nu))',
                actual_prefixes_and_amplitudes='all under the stated smooth unforced hypotheses',
                domains=['R3','periodic T3'],noise='every continuous spatially common additive path',
                label_tail_bound='H E0/(2nu L^2) for opnorm J>=exp(L)',
                continuation_or_expected_spatial_maximum_paid=False,
                energy_volume_component_survives_averaged_filter=True)


def main():
    print(json.dumps(dict(joint_sector=joint_sector_departure(),stochastic_deformation=abc_constants(),mean_log_bank=mean_log_bank(),
        arbitrary_data_NS_regularity='OPEN',arbitrary_data_deformation_bound='OPEN',
        all_original_data_allowances_refuted=False,actual_NS_singularity_constructed=False,
        new_Lean_declarations=0,new_axioms=0,new_numerical_NS_histories=0),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
