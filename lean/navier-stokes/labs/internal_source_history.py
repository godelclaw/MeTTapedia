#!/usr/bin/env python3
"""Actual NS source jets, hidden parents and a fixed-observation memory price.

On the normalized period-2pi torus let Q retain a prescribed finite coarse
band, v=Qu and F=Q[N(u)-N(v)], N(u)=-Pi div(u tensor u). For any prescribed
finite real mean-zero solenoidal F0,G0, separated high-frequency parents
can give v(0)=0, F(0)=F0 and Fprime(0)=G0 in the FULL unforced NS equation.
Two carrier ages per target suffice. No original triple reaches the band,
so the first force derivative is its exact viscous two-input heat derivative.
The carrier phases, off-band outputs and canonical pressure are retained.
The encoding is analytic for arbitrary finite profiles; finite identities
and concrete full PDE jets are checked below, not a Galerkin evolution.

An eight-mode, genuinely3D pair has equal original kinetic energy and the
same F0,Fprime0=0, but opposite signs of <F0,Fsecond0>. Smooth local PDE
existence gives opposite short-time changes of the actual coarse forcing
magnitude. This does not prescribe the later history or produce blowup.

For every actual smooth unforced prefix in R3 or T3, put w=P_(|k|>=K)u.
Its COMPLETE high-high source f=N(w), including that pressure component,
obeys |fhat(q)|<=|q| E_high on T3
and the unitary Fourier version on R3. Thus one original energy reserve
pays its finite coarse observations over the ENTIRE available history,
including internally renewed high parents. Positive memory envelopes carry
the old source through every seam; they are not reset or treated as fluids.
This also bounds the accumulated gradient of its causal coarse heat response.

The fixed-band price grows with observation volume. It does not give a
uniform bound at changing scales or pay the remaining complete critical
NS source. Mean-zero forcing is essential; momentum conservation forbids
encoding a nonzero constant force. The arbitrary-data global goal is open.

Quadratic mode generation is classical. Controlled saturation results, e.g.
Agrachev--Sarychev, doi:10.1007/s00021-004-0110-1, use external controls;
no such controllability theorem is asserted for these unforced histories.
Source encoding, local intervals and the all-prefix estimates are analytic,
not new Lean certificates. No novelty claim is made.
"""

import itertools
import json

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
from cyclic_pressure_history import velocity_time_jets


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def add(*vs):
    return [f.add(*(v[j] for v in vs)) for j in range(3)]


def scale(a,v):
    return [f.scale(f.QQ_I.convert(a),z) for z in v]


def lap(v):
    return [f.lap(z) for z in v]


def coarse(v,L):
    return [{k:a for k,a in z.items() if max(map(abs,k))<=L} for z in v]


def high(v,K):
    return [{k:a for k,a in z.items() if sum(x*x for x in k)>=K*K} for z in v]


def equal(v,w,label):
    for a,b in zip(v,w):
        f.equal(a,b,label)


def modes(v):
    return set().union(*v)


def coefficient(v,k):
    return s.Matrix([f.QQ_I.to_sympy(z.get(k,f.ZERO)) for z in v])


def transverse(q,v):
    return v-q*q.dot(v)/q.dot(q)


def harmonic(q,vector):
    out=[{}, {}, {}]
    for j,value in enumerate(vector):
        z=f.QQ_I.convert(s.expand(value))
        if z:
            out[j][q]=z
            out[j][tuple(-x for x in q)]=f.QQ_I.convert(s.conjugate(f.QQ_I.to_sympy(z)))
    return out


def pair(q,target,K,axis,amplitude=s.Integer(1)):
    q=s.Matrix(q);target=s.Matrix(target);axis=s.Matrix(axis)
    require(q.dot(q)>0 and q.dot(target)==0,'nonzero solenoidal target')
    require(q.dot(axis)!=0 and any(axis.cross(q)),'nondegenerate carrier direction')
    require(amplitude>0,'positive amplitude allocation')
    k=K*axis;l=q-k
    A=transverse(k,q);T=axis.cross(q);P=transverse(q,axis)
    B1=transverse(l,q)
    S1=transverse(q,q.dot(A)*B1+q.dot(B1)*A)
    den=S1.dot(P)
    require(den!=0,'the two-dimensional source map is invertible')
    B=s.I*target.dot(T)/(q.dot(A)*T.dot(T))*T+s.I*target.dot(P)/den*B1
    A=amplitude*A;B=B/amplitude
    require(k.dot(A)==0 and s.simplify(l.dot(B))==0,'full parent solenoidality')
    actual=-s.I*transverse(q,q.dot(A)*B+q.dot(B)*A)
    require(all(s.simplify(x)==0 for x in actual-target),'exact pressure-projected target coefficient')
    u=add(harmonic(tuple(map(int,k)),A),harmonic(tuple(map(int,l)),B))
    return u,dict(q=tuple(map(int,q)),k=tuple(map(int,k)),l=tuple(map(int,l)),
                  age=int(k.dot(k)+l.dot(l)),target=list(map(str,target)))


def axes(q):
    q=s.Matrix(q)
    choices=[s.Matrix(v) for v in [(1,0,0),(1,1,0),(1,0,1)]]
    first=next(a for a in choices if q.dot(a)!=0 and any(a.cross(q)))
    candidates=[s.Matrix(v) for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]]
    second=next(a for a in candidates if q.dot(a)!=0 and s.Matrix.hstack(q,first,a).det()!=0)
    return first,second


def encode(specs,nu,L,base):
    require(nu>0 and L>=1 and base>10*L*L+10,'fixed viscosity and safe carrier separation')
    parents=[];records=[];target=[];derivative=[];used=set()
    for index,(q,F,G) in enumerate(specs):
        require(q!=(0,0,0) and max(map(abs,q))<=L,'target belongs to the coarse band')
        require(q not in used and tuple(-x for x in q) not in used,'one representative per conjugate pair')
        used.add(q)
        qq=s.Matrix(q);F=s.Matrix(F);G=s.Matrix(G)
        require(qq.dot(F)==qq.dot(G)==0,'both prescribed jets are solenoidal')
        a1,a2=axes(q);K1=base*11**(2*index);K2=11*K1
        k1=K1*a1;k2=K2*a2
        age1=k1.dot(k1)+(qq-k1).dot(qq-k1)
        age2=k2.dot(k2)+(qq-k2).dot(qq-k2)
        first=(age2*F+G/nu)/(age2-age1);second=F-first
        for K,axis,value in [(K1,a1,first),(K2,a2,second)]:
            u,row=pair(q,value,K,axis);parents.append(u);records.append(row)
        target.append(harmonic(q,F));derivative.append(harmonic(q,G))
    return add(*parents),add(*target),add(*derivative),records


def no_coarse_triple(u,L):
    support=modes(u)
    require(all(max(map(abs,k))>4*L for k in support),'all initial modes are high')
    require(all(max(abs(a[j]+b[j]+c[j]) for j in range(3))>L
                for a,b,c in itertools.product(support,repeat=3)),
            'no initial triple reaches ANY observed mode')


def prescribed_jets():
    specs=[((1,1,0),(1,-1,1),(s.I,-s.I,2*s.I)),
           ((0,1,1),(s.I,1,-1),(1,2,-2)),
           ((1,0,2),(2,s.I,-1),(2*s.I,1,-s.I))]
    nu=s.Rational(1,7);L=3
    u,F,G,rows=encode(specs,nu,L,1001)
    f.equal(f.trace(f.jac(u)),{},'the entire constructed input is solenoidal')
    no_coarse_triple(u,L)
    jets,pressures=velocity_time_jets(u,nu,2)
    equal(coarse(u,L),[{},{},{}],'zero original coarse velocity')
    equal(coarse(jets[1],L),F,'every prescribed coarse forcing coefficient')
    equal(add(coarse(jets[2],L),scale(-nu,lap(F))),G,'every prescribed actual first force derivative')
    require(s.Matrix(list(modes(u))).rank()==3,'genuine three-dimensional initial field')
    return dict(target_pairs=len(specs),parent_pairs=len(rows),original_modes=len(modes(u)),
                full_NS_tangent_modes=len(modes(jets[1])),full_second_velocity_jet_modes=len(modes(jets[2])),
                full_pressure_jet_modes=[len(z) for z in pressures],
                arbitrary_prescribed_finite_F_and_Fprime='analytic separated-pair construction; this exact 3D fixture passed',
                whole_future_forcing_prescribed=False,nonzero_mean_force_allowed=False)


def renewal_twin(alpha):
    nu=s.Rational(1,7);H=17;L=3;q=(1,1,0)
    F=s.Matrix([1,-1,s.Rational(215,216)])
    age1=614;age2=139504
    first=age2*F/(age2-age1);second=-age1*F/(age2-age1)
    u1,r1=pair(q,first,H,(-1,0,0),alpha)
    u2,r2=pair(q,second,11*H,(1,0,1))
    require([r1['age'],r2['age']]==[age1,age2],'actual carrier ages, not fitted damping')
    u=add(u1,u2);target=harmonic(q,F)
    f.equal(f.trace(f.jac(u)),{},'the full nonlinear twin input is solenoidal')
    no_coarse_triple(u,L)
    jets,pressures=velocity_time_jets(u,nu,3)
    equal(coarse(jets[1],L),target,'common actual force')
    equal(add(coarse(jets[2],L),scale(-nu,lap(target))),[{},{},{}],
          'common actual zero first force derivative')
    second=add(coarse(jets[3],L),scale(-nu,lap(coarse(jets[2],L))),
               scale(-2,coarse(c.nonlinear(target)[0],L)))
    euler,_=velocity_time_jets(u,0,3)
    nonlinear=add(coarse(euler[3],L),scale(-2,coarse(c.nonlinear(target)[0],L)))
    equal(second,add(harmonic(q,-nu**2*age1*age2*F),nonlinear),
          'complete fourth-order parent return plus complete viscous curvature')
    # Check that this is also the actual high-input source, with the same
    # fixed threshold. Low and newly generated intermediate modes are retained.
    K=10
    w0,w1,w2=[high(j,K) for j in jets[:3]]
    N0=c.nonlinear(w0)[0];N2=c.nonlinear(w2)[0]
    D02=add(c.nonlinear(add(w0,w2))[0],scale(-1,N0),scale(-1,N2))
    hi2=coarse(add(scale(2,c.nonlinear(w1)[0]),D02),L)
    equal(hi2,second,'the complete high-input source has the same initial second derivative')
    work=s.simplify(F.dot(coefficient(second,q)))
    require(work.is_Rational,'the sign certificate is an exact rational')
    return dict(amplitude=str(alpha),energy=str(c.kinetic(u)),
                curvature_work=str(work),nonlinear_work=str(s.simplify(F.dot(coefficient(nonlinear,q)))),
                rank=int(s.Matrix(list(modes(u))).rank()),original_modes=len(modes(u)),
                full_velocity_jet_modes=[len(modes(v)) for v in jets],
                full_pressure_jet_modes=[len(z) for z in pressures],
                actual_high_threshold=K,actual_unforced=True,external_force=False,
                actual_force_squared_second_derivative='4*curvature_work')


def equal_energy_twins():
    small=s.Rational(1,4096)
    ratio=s.Rational(139504,139504-614)*s.Rational(305,216)
    large=ratio/small
    a=renewal_twin(small);b=renewal_twin(large)
    require(a['energy']==b['energy'],'identical original full kinetic energy')
    require(s.Rational(a['curvature_work'])>20000000,'strict positive actual renewal work')
    require(s.Rational(b['curvature_work'])<-240000000,'strict negative actual renewal work')
    require(a['rank']==b['rank']==3,'both full histories are genuinely3D')
    return dict(growing=a,depleting=b,equal_original_energy=True,
                same_zero_coarse_velocity=True,same_coarse_force=True,same_first_force_derivative=True,
                same_full_initial_datum=False,same_initial_dissipation_claimed=False,
                local_history='smooth unforced PDE existence and continuity give one common positive interval of opposite forcing-magnitude changes; analytic, no numerical duration',
                every_viscosity='u_nu(t)=7nu*u_(1/7)(7nu*t); energy and forcing jets scale accordingly')


def memory_price():
    nu,K,n=s.symbols('nu K n',positive=True)
    Ehi,Z,source,aged,gradient=s.symbols('Ehi Z source aged gradient',nonnegative=True)
    # source=sum |f_q|/|q|, aged=sum |q| A_q. The same actual energy pays
    # every selected output with the single factor 1/n.
    Bprime=-2*nu*Z+2*nu*K**2*(source-nu*aged)/n
    slack=2*nu*(Z-K*K*Ehi)+2*nu*K*K*(n*Ehi-source)/n
    slack+=2*nu**2*K*K*(aged-gradient)/n
    require(s.expand(Bprime+2*nu**2*K*K*gradient/n+slack)==0,
            'one exact carried energy-plus-memory balance with all nonnegative slacks')
    combined=-2*nu*Z+nu*K**2*(source-nu*aged)/n
    combined_slack=2*nu*(Z-K*K*Ehi)+2*nu*K*K*(n*Ehi-source)/n
    combined_slack+=nu**2*K*K*(aged-gradient)/n
    require(s.expand(combined+nu*K*K*source/n+nu**2*K*K*gradient/n+combined_slack)==0,
            'an explicit half-memory budget pays source and response together without spending the energy twice')
    L,E=s.symbols('L E',positive=True)
    volume=4*s.pi*L**3/3
    gamma=s.simplify(E*volume/(2*nu**2*K*K*(2*s.pi)**3))
    require(s.simplify(gamma-E*L**3/(12*s.pi**2*nu**2*K*K))==0,
            'unitary R3 Fourier normalization, not a torus counting factor')
    lam=s.symbols('lambda',positive=True)
    require(s.simplify(gamma.subs({E:E/lam,L:lam*L,K:lam*K},simultaneous=True)-gamma)==0,
            'the entire actual NS scaling is retained, not reduced to a simpler dynamics')
    power=s.symbols('power',real=True)
    require(s.simplify((E/lam)*(lam*L)**power/(lam*K)**2
                      -lam**(power-3)*E*L**power/K**2)==0,
            'a bare energy price with a smaller observation-volume power fails the R3 scaling test')
    # General mixed-critical transfer when this causal parent is not an
    # orthogonal current projection. Do not silently assume contractivity.
    x,y,q=s.symbols('x y q',nonnegative=True)
    polynomial=4*q*(x*x+x*(x+y)+(x+y)**2)
    require(s.expand(18*q*x*x+10*q*y*y-polynomial-6*q*(x-y)**2)==0,
            'full noncontractive mixed-source bound, with its exact square slack')
    return dict(actual_source='f=N(P_(|k|>=K)u), with canonical high-high pressure and every output; the other full-NS terms remain',
                periodic_force_bound='|fhat(q)|<=|q| Ehi, K^2 Ehi<=Z',
                periodic_memory='A_q(t)=integral_0^t exp[-nu|q|^2(t-s)]|fhat(q,s)|ds',
                periodic_parent='V_q(t)=integral_0^t exp[-nu|q|^2(t-s)]fhat(q,s)ds, same complex source',
                periodic_reserve='B=E+(2nuK^2/n)sum A_q/|q|>=0, B(0)=E0',
                periodic_law='Bprime+(2nu^2K^2/n)||grad V||inf=-sigma, sigma>=0',
                periodic_all_prefix_price='integral||grad V||inf<=n E0/(2nu^2K^2)',
                simultaneous_source_and_gradient='use Bhalf=E+(nuK^2/n)sum A_q/|q|; Bhalfprime+(nuK^2/n)sum|f_q|/|q|+(nu^2K^2/n)||grad V||inf<=0',
                periodic_parent_critical_cap='M(V)<=E0^2 sum|q|^3/(4nu^2K^4)',
                R3_all_prefix_price=str(gamma),
                R3_parent_critical_cap='E0^2 L^6/(48pi^2 nu^2 K^4)',
                mixed_critical_bound='|J(u)-J(u-V)|<=(9/2)q M(u)+(5/2)q M(V)',
                mixed_critical_original_allowance='10 M_V_cap Gamma, beta=exp[-18 integral q]',
                carried_state='same actual u, complex V_q and positive A_q; never reset memory at a seam',
                all_nonlinear_high_parent_renewal_retained=True,
                fixed_observation_required=True,
                changing_scale_problem='observation volume gives Gamma_R3~E0 L^3/(nu^2 K^2); no uniform bound when L~K->infinity at fixed original energy',
                R3_scaling='E0->E0/lambda, L,K->lambda*(L,K), actual integral||grad V||inf invariant',
                smaller_volume_power='a uniform C E0 L^p/(nu^2 K^2) with p<3 is impossible by a nonzero actual localized source and NS scaling; analytic seed argument',
                remaining_complete_signed_critical_history='OPEN')


def main():
    print(json.dumps(dict(prescribed_jets=prescribed_jets(),
        equal_energy_actual_histories=equal_energy_twins(),
        complete_fixed_observation_memory=memory_price(),
        scope=dict(new_Lean_certification=False,new_Lean_declarations=0,
                   actual_unforced_NS_local_histories=True,actual_unforced_blowup=False,
                   arbitrary_forced_history_embedded=False,full_original_data_continuation_payment=False,
                   fixed_coarse_projection_is_autonomous_NS=False,
                   source_jet_construction='periodic only; the all-prefix source price is R3 and T3',
                   strong_gradient_source_L2_price_proved=False,
                   source_price_pays_every_scale_simultaneously=False,
                   full_initial_datum_reserve_refuted=False)),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
