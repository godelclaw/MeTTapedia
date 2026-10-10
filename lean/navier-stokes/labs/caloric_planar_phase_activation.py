#!/usr/bin/env python3
"""Planar phase selects actual unforced null-forecast activation.

Exact complete operators support a local analytic NS pair with genuinely
three-dimensional support. Both fields have the same fine velocity and
quadratic heat spectrum; their evolving planar parents have opposite phases.
This full-velocity observation is distinct from the original-heat departure.
Its integrated physical pressure has a local phase-energy price; its
caloric activation does not have the same quadratic price. The accepted
observer bank also gives a direct fine-pressure continuation contract.
No complete history payment or new Lean PDE certificate is asserted.
"""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as sym
import caloric_fine_observer_payment as incoming

cp,f,c,rc,heat,old,p,low=(incoming.cp,incoming.f,incoming.c,incoming.rc,
                        incoming.heat,incoming.old,incoming.p,incoming.low)
add,scale,require=incoming.add,incoming.scale,incoming.require
ROOT=Path(__file__).resolve().parent
INPUT_PIN='92f6653eec73b51752f228d0b8278d96d7d5480a350fb0fdb15cb38376e42159'
BASE_I={56:Q(10,9),104:Q(4)}
BASE_C={56:-Q(6),64:-Q(32,3),72:Q(10)}


def inputs():
    path=ROOT/'caloric_fine_observer_payment_results.json'
    require(c.digest(path)==INPUT_PIN,'CPA1: the paid observer contract is unchanged')
    row=json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_fine_observer_payment.py')==row['source_sha256'],
            'CPA1: the physically derived fine activation retains its source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'CPA1: every incoming source and receipt remains pinned')
    incoming.inputs()
    return row


def real(z):
    require(not z.y,'CPA2: every complete physical pairing is real')
    return Q(str(z.x))


def inner(a,b):return real(heat.vector_pair(a,b))


def shell_energy(w):
    shells=sorted({sum(n*n for n in k) for row in w for k in row})
    return {shell:inner([{k:a for k,a in row.items() if sum(n*n for n in k)==shell}
                        for row in w],
                       [{k:a for k,a in row.items() if sum(n*n for n in k)==shell}
                        for row in w]) for shell in shells}


def invert(w):
    return [{tuple(-n for n in k):a for k,a in row.items()} for row in w]


def even(w):return scale(Q(1,2),add(w,invert(w)))


def odd(w):return scale(Q(1,2),add(w,scale(-1,invert(w))))


def curl(w):
    return [f.add(f.diff(w[2],1),f.scale(-1,f.diff(w[1],2))),
            f.add(f.diff(w[0],2),f.scale(-1,f.diff(w[2],0))),
            f.add(f.diff(w[1],0),f.scale(-1,f.diff(w[0],1)))]


def stretching(w):
    omega=curl(w)
    return real(sum((heat.scalar_pair(f.mul(omega[i],omega[j]),f.diff(w[i],j))
                     for i in range(3) for j in range(3)),f.ZERO))


def stretching_derivative(w,z):
    omega,domega=curl(w),curl(z)
    return real(sum((
        heat.scalar_pair(f.add(f.mul(domega[i],omega[j]),f.mul(omega[i],domega[j])),
                         f.diff(w[i],j))
        +heat.scalar_pair(f.mul(omega[i],omega[j]),f.diff(z[i],j))
        for i in range(3) for j in range(3)),f.ZERO))


def fields():
    base=low.spatial_cover(add(
        c.cosine_vector((1,0,1),(1,2,-1)),
        c.cosine_vector((0,1,1),(2,1,-1)),
        c.cosine_vector((1,1,2),(1,1,-1))),2)
    extra=c.cosine_vector((6,0,0),(0,1,0))
    v=add(base,scale(Q(1,100),extra))
    s=c.cosine_vector((2,-2,0),(0,0,1))
    require(sym.Matrix([(2,0,2),(0,2,2),(6,0,0)]).det()==-24,
            'CPA2: the complete initial Fourier support spans three dimensions')
    for w in (base,extra,v,s):c.physical(w)
    require(not cp.profile(v) and not any(p.planar(v)),
            'CPA2: the actual fine field has identically null heat forecast')
    return base,v,s


def source_parts(v,s):
    intrinsic=incoming.high(p.departure(rc.bilinear(v,v)),1)
    cross=incoming.high(p.departure(add(rc.bilinear(s,v),rc.bilinear(v,s))),1)
    transport=scale(-1,[f.adv(s,z) for z in v])
    deformation=scale(-1,[f.adv(v,z) for z in s])
    mixed=f.add(old.pressure(add(v,s)),f.scale(-1,old.pressure(v)))
    pressure=scale(-1,f.grad(mixed))
    parts=[incoming.high(p.departure(z),1) for z in (transport,deformation,pressure)]
    rc.equal_vectors(cross,add(*parts),'CPA3: every parent source and pressure is retained')
    return intrinsic,cross,parts


def exact_pair(base,v,s):
    intrinsic,cross,parts=source_parts(v,s)
    _,I=cp.profile(v,intrinsic)
    _,C=cp.profile(v,cross)
    i0,c0,_=source_parts(base,s)
    require(cp.profile(base,i0)[1]==BASE_I and cp.profile(base,c0)[1]==BASE_C,
            'CPA3: complete base operators reproduce every intrinsic and parent heat rate')
    error=Q(0)
    for current,reference in ((I,BASE_I),(C,BASE_C)):
        delta=low.profile_sum(current,{k:-a for k,a in reference.items()})
        require(all(k>=56 for k in delta),'CPA3: the three-dimensional addition keeps the Gaussian sign margin')
        error+=sum(map(abs,delta.values()),Q(0))
    require(error==Q(3198941937539219,124958121750000000)<Q(1,9),
            'CPA3: one exact uniform margin preserves both signs at every heat time')
    first,second=low.boundary.derivative_legs(v,cross)
    require(C==low.profile_sum(first,second),'CPA3: both complete parent pressure legs reconstruct')
    require(bool(first) and bool(second),
            'CPA3: neither changing-pressure nor receiver leg vanishes in the complete 3D pair')
    split=[cp.profile(v,z)[1] for z in parts]
    require(C==low.profile_sum(*split),'CPA3: transport, deformation and mixed pressure remain joint')
    energy=Q(160001,20000)
    gradient=Q(440009,5000)
    receiver=[f.mul(f.dot(v,v),z) for z in v]
    d=real(-4*heat.vector_pair(receiver,[f.lap(z) for z in v]))
    require(d==Q(288206340027,50000000)>0,'CPA4: the complete fine diffusion is nonzero')
    rows=[]
    spectrum={8:Q(13,2),24:Q(3,2),36:Q(1,20000)}
    for sign in (1,-1):
        parent=scale(sign,s);u=add(v,parent);N=rc.bilinear(u,u)
        c.physical(u);c.physical(N)
        require(inner(u,u)==energy and inner(u,scale(-1,[f.lap(z) for z in u]))==gradient,
                'CPA4: both full initial data have identical energy and gradient energy')
        require(shell_energy(u)==spectrum,
                'CPA4: opposite parent phases preserve every initial quadratic heat shell')
        require(inner(u,N)==0 and inner(parent,p.planar(N))==0,
                'CPA4: nonlinear kinetic work and initial parent kinetic transfer both vanish')
        require(not any(odd(u)) and any(N),
                'CPA4: the complete actual nonlinear response generates a new odd sector')
        require(not any(low.low(u,1)) and not any(low.low(N,1)),
                'CPA4: the complete source keeps the actual high Fourier lattice')
        expected=low.profile_sum(I,{k:sign*a for k,a in C.items()})
        for nu in (Q(1,7),Q(2,3)):
            ut=old.rhs(u,nu);vt=incoming.high(p.departure(ut),1);st=p.planar(ut)
            rc.equal_vectors(ut,add(vt,st),'CPA4: the parent evolves by its own complete unforced equation')
            require(cp.profile(v,vt)[1]==expected,
                    'CPA4: positive viscosity is retained in the actual forecast derivative')
        require(not cp.profile(v,scale(Q(1,7),[f.lap(z) for z in v]))[1],
                'CPA4: heat preserves the initial null forecast')
        require(stretching(u)==0 and stretching_derivative(u,[f.lap(z) for z in u])==0,
                'CPA4: whole-fluid initial stretching and its initial heat variation vanish')
        creation=stretching_derivative(u,N)
        require(creation==(Q(3500639,8750) if sign==1 else Q(4340639,8750))>0,
                'CPA4: both full unforced fields initially create positive actual vorticity stretching')
        pressure_slope=sum(expected.values(),Q(0));n=inner(N,N)
        require((pressure_slope<0 if sign==1 else pressure_slope>0) and n>0,
                'CPA4: the actual integrated physical bill starts at quadratic time order')
        rows.append(dict(parent_sign=sign,complete_fine_variation=incoming.encoded(expected),
                         newborn_odd_energy_coefficient=str(n),
                         physical_pressure_slope=str(pressure_slope),
                         local_phase_price_per_L_squared=str(max(Q(0),pressure_slope/n)),
                         whole_vorticity_stretching_creation=str(creation),
                         nonlinear_parent_kinetic_work='0'))
    return dict(energy=str(energy),gradient_energy=str(gradient),diffusion_per_nu=str(d),
                quadratic_heat_spectrum=incoming.encoded(spectrum),
                intrinsic=incoming.encoded(I),parent=incoming.encoded(C),
                parent_receiver_leg=incoming.encoded(first),parent_pressure_leg=incoming.encoded(second),
                transport=incoming.encoded(split[0]),deformation=incoming.encoded(split[1]),
                mixed_pressure=incoming.encoded(split[2]),uniform_error=str(error),histories=rows)


def phase_rule(v,s):
    o=scale(-Q(1,2),[f.diff(z,0) for z in c.cosine_vector((2,0,2),(1,2,-1))])
    so=scale(-Q(1,2),[f.diff(z,0) for z in s])
    e=v
    for w in (e,o,s,so,add(e,o)):c.physical(w)
    for a,b in ((e,e),(e,o),(o,e),(o,o),(s,e),(so,e)):
        rc.equal_vectors(rc.bilinear(invert(a),invert(b)),scale(-1,invert(rc.bilinear(a,b))),
                         'CPA5: the NS source is anti-equivariant under argument inversion')
    for w in (add(e,o),rc.bilinear(add(e,o),add(e,o))):
        rc.equal_vectors(p.departure(invert(w)),invert(p.departure(w)),
                         'CPA5: the actual departure projection preserves the phase split')
        rc.equal_vectors(incoming.high(invert(w),1),invert(incoming.high(w,1)),
                         'CPA5: the fixed frequency boundary preserves the phase split')
        require(cp.profile(invert(w))=={k:-a for k,a in cp.profile(w).items()},
                'CPA5: pressure forecast is odd under argument inversion at every heat rate')
    cross_odd=incoming.high(p.departure(add(rc.bilinear(so,e),rc.bilinear(e,so))),1)
    require(not cp.profile(e,cross_odd)[1],
            'CPA5: an odd planar parent cannot activate an even fine null forecast')
    w=add(e,o);N=rc.bilinear(w,w)
    rc.equal_vectors(even(N),add(rc.bilinear(e,o),rc.bilinear(o,e)),
                     'CPA5: mixed phases reconstruct the actual even source')
    rc.equal_vectors(odd(N),add(rc.bilinear(e,e),rc.bilinear(o,o)),
                     'CPA5: equal phases reconstruct the actual odd source')
    require(inner(e,rc.bilinear(o,e))==0 and inner(o,rc.bilinear(o,o))==0,
            'CPA5: both intra-sector transport works cancel')
    require(inner(e,rc.bilinear(e,o))+inner(o,rc.bilinear(e,e))==0,
            'CPA5: all nonlinear phase energy exchange is paid from one full fluid')
    ring=f.QQ_I.poly_ring('L');marker,=ring.gens
    formal=incoming.five_slots([add(e,scale(marker,o))]*5)
    powers=incoming.marker_coefficients(formal,ring)
    require(bool(powers) and set(powers)<={1,3,5},
            'CPA5: the complete joint pressure forecast has only odd phase-defect powers')
    a=old.original(2,3,5);qe=add(e,s);qo=add(o,so);q=add(qe,qo)
    u=add(a,q);nu=Q(2,7)
    require(not any(odd(a)),'CPA5: the original coupled heat parent remains inversion-even')
    qt=add(old.rhs(u,nu),scale(-nu,[f.lap(z) for z in a]))
    ue=add(a,qe)
    qe_t=add(scale(nu,[f.lap(z) for z in qe]),rc.bilinear(ue,qo),rc.bilinear(qo,ue))
    qo_t=add(scale(nu,[f.lap(z) for z in qo]),rc.bilinear(ue,ue),rc.bilinear(qo,qo))
    rc.equal_vectors(even(qt),qe_t,
                     'CPA5: actual even departure retains the original and all generated parents')
    rc.equal_vectors(odd(qt),qo_t,
                     'CPA5: actual odd departure is created by the complete evolving even fluid')
    observed=incoming.high(p.departure(qt),1)
    observed_split=add(incoming.high(p.departure(qe_t),1),
                       incoming.high(p.departure(qo_t),1))
    rc.equal_vectors(observed,observed_split,
                     'CPA5: phase transport reconstructs the actual fine departure tangent')
    return dict(pressure_phase_powers={str(n):incoming.encoded(z) for n,z in sorted(powers.items())},
                odd_planar_parent_variation='0',
                actual_even_source='N(e,o)+N(o,e)',actual_odd_source='N(e,e)+N(o,o)',
                energy_exchange='2<e,N(e,o)>=-2<o,N(e,e)>',
                original_heat_departure_even_source='nu Delta q_even+N(a+q_even,q_odd)+N(q_odd,a+q_even)',
                original_heat_departure_odd_source='nu Delta q_odd+N(a+q_even,a+q_even)+N(q_odd,q_odd)',
                original_heat_phase_transfer='For the even coupled initial data, a is even and q_odd=u_odd. Phase equations transfer through R and the fixed cutoff; this does not identify the separate local pair as a reached family seam.',
                scope='Exact phase labels and joint fields; labels alone do not reconstruct compatible histories.')


def scalar_rule():
    x=sym.symbols('x',nonnegative=True)
    plus=-sym.Rational(44,9)-sym.Rational(32,3)*x+10*x**2+4*x**6
    minus=sym.Rational(64,9)+sym.Rational(32,3)*x-10*x**2+4*x**6
    require(sym.expand(-sym.Rational(44,9)+sym.Rational(10,3)*x-plus
                       -10*x*(1-x)-4*x*(1-x)*sum(x**j for j in range(5)))==0,
            'CPA6: the complete negative profile has a uniform exact sign certificate')
    require(sym.expand(minus-sym.Rational(64,9)-sym.Rational(2,3)*x
                       -10*x*(1-x)-4*x**6)==0,
            'CPA6: the complete positive profile has a uniform exact sign certificate')
    require(Q(14,9)-Q(1,9)==Q(13,9) and Q(64,9)-Q(1,9)==7,
            'CPA6: both strict three-dimensional sign margins retain the full error')
    return dict(positive_profile_lower='7 exp(-56 tau)',negative_profile_upper='-13 exp(-56 tau)/9',
                positive_stock_derivative_lower='L^6(1-exp(-56 delta))/(8nu)',
                actual_stock_outcomes='For fixed delta>0, plus-parent stock stays zero locally; minus-parent stock activates at first order.',
                newborn_phase_energy='||u_odd(t)||2^2=L^4||N(u_base)||2^2 t^2+O(t^3)',
                rejected_price='For large enough L, no finite C(data,nu,H) pays the weighted renewal by C||u_odd(T)||2^2 plus a fixed fraction of fine diffusion, with zero original allowance.',
                retained_goal='One finite nonzero full-original-data allowance for complete actual history remains possible and OPEN.',
                physical_scope='Actual full velocity with zero reference; not a reached original-heat departure of the coupled family.',
                trust='Uniform phase identities and local smooth NS transfer are analytic, supported by exact operators, not new Lean PDE certificates.')


def physical_payment_rule(pair):
    positive=next(row for row in pair['histories'] if row['parent_sign']==-1)
    J,n=Q(positive['physical_pressure_slope']),Q(positive['newborn_odd_energy_coefficient'])
    price=Q(positive['local_phase_price_per_L_squared'])
    require(price==J/n and price*n-J/2==J/2>0,
            'CPA6: the physical phase-energy price retains a strict local Taylor margin')
    beta,D,B,J2,nu,Pv=sym.symbols('beta D B J2 nu Pv',nonnegative=True)
    defect=D/16+B+nu*J2
    Uprime=beta*(Pv+defect-D/4)
    Rprime=-B-nu*J2
    surplus=sym.expand(Uprime+Rprime+beta*3*D/16-beta*Pv)
    require(sym.expand(surplus-(beta-1)*(B+nu*J2))==0,
            'CPA6: the direct physical consumer spends the complete observer defect once')
    require(Q(1,4)-Q(1,16)==Q(3,16),
            'CPA6: three sixteenths of actual diffusion remain for physical fine history')
    return dict(local_positive_pressure_slope=str(J),
                local_phase_price_per_L_squared=str(price),
                local_original_allowance_per_L_fourth=str(price*Q(pair['energy'])),
                actual_physical_bill='integral_0^T P(Ru(t))dt=L^6 J T^2/2+O(T^3)',
                local_physical_payment='On one actual original short interval, integral P(Ru)<=C_L||u_odd(T)||2^2<=C_L E0; C_L=L^2 J/||N(u_base)||2^2.',
                local_scope='This full-velocity zero-reference pair is not a reached original-heat departure or a complete-history phase price.',
                direct_reserve='S_phys=U+R_P>=beta_C||r||4^4',
                direct_balance='S_physprime+beta_C 3D_r/16<=beta_C P(v)',
                direct_original_capital='B_C+R_P(0)',
                retained_surplus='(beta_C-1)(B_P+nu||grad r||2^2)<=0',
                complete_history_obligation='ONE original finite R_phys and fixed theta_phys<1 pay EVERY available same-datum prefix: integral beta_C P(v)<=R_phys+theta_phys integral beta_C 3D_r/16.',
                trust='The actual PDE transfer and all-prefix consumer are analytic consequences of the stated accepted banks; scalar checks are not Lean PDE certificates.')


def main(args):
    row=inputs();base,v,s=fields()
    pair=exact_pair(base,v,s)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
                exact_pair=pair,phase_rule=phase_rule(v,s),local_contract=scalar_rule(),
                physical_payment=physical_payment_rule(pair),
                actual_three_dimensional_initial_data=True,local_NS_activation_analytic=True,
                original_heat_departure_reachability_established=False,
                complete_original_heat_departure_history_paid=False,complete_independent_family_paid=False,
                arbitrary_history_paid=False,new_Lean_PDE_certificate=False)
    dependencies=dict(row['dependencies_sha256'])
    for name in ('caloric_fine_observer_payment.py','caloric_fine_observer_payment_results.json'):
        dependencies[name]=c.digest(ROOT/name)
    result['dependencies_sha256']=dict(sorted(dependencies.items()))
    target=Path(__file__).with_name('caloric_planar_phase_activation_results.json')
    payload=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'CPA7: fresh full physical and phase replay agrees byte for byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        actual_three_dimensional_initial_data=True,local_NS_activation_analytic=True,
        opposite_signed_forecast_variations=True,whole_vorticity_stretching_initially_increases_in_both=True,
        local_physical_phase_payment_analytic=True,direct_fine_pressure_consumer_analytic=True,
        complete_original_heat_departure_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
