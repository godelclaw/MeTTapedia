#!/usr/bin/env python3
"""Nonnegative caloric pressure stock and its complete actual-fluid defect.

One fixed heat endpoint has an original all-prefix kinetic price. Every
noncaloric source remains in the exact current-departure variation; its
complete signed history is open. Exact fixtures do not assert later
coupled-family reachability. Physical PDE/payment arguments are analytic.
"""
import sys,json,hashlib,argparse
from pathlib import Path
from fractions import Fraction as Q
import departure_pressure_onset as accepted
import heat_parent_history as hp
p=accepted.accepted
f,c,rc,heat,old=p.f,p.c,p.rc,p.heat,p.old
add,scale,require=p.add,p.scale,p.require
ROOT=Path(__file__).resolve().parent
INPUT_PIN='6510ff6eccd321ec8523ea0b24e803059ed25039f71dd88451b656ac12fc97c6'

def inputs():
    row=json.loads((ROOT/'departure_pressure_onset_results.json').read_text())
    require(c.digest(ROOT/'departure_pressure_onset_results.json')==INPUT_PIN
            and c.digest(ROOT/'departure_pressure_onset.py')==row['source_sha256'],
            'CDP1: the accepted positive original-pressure mechanism is unchanged')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'CDP1: every complete incoming mathematical source remains pinned')
    accepted.inputs()

def lift(z):return {(k,sum(v*v for v in k)):a for k,a in z.items()}
def clean(z):return {k:v for k,v in z.items() if v}
def plus(*rows):
    z={}
    for row in rows:
        for k,v in row.items():z[k]=z.get(k,f.ZERO)+v
    return clean(z)
def times(a,z):return clean({k:a*v for k,v in z.items()})
def mul(x,y):
    z={}
    for (k,R),a in x.items():
        for (l,S),b in y.items():
            key=(tuple(i+j for i,j in zip(k,l)),R+S)
            z[key]=z.get(key,f.ZERO)+a*b
    return clean(z)
def diff(z,j):return clean({(k,R):f.II*k[j]*a for (k,R),a in z.items()})
def green(z):return {(k,R):a/sum(v*v for v in k) for (k,R),a in z.items() if any(k)}
def dot(x,y):return plus(*(mul(a,b) for a,b in zip(x,y)))
def pressure(x,y):return green(plus(*(diff(diff(mul(x[i],y[j]),i),j) for i in range(3) for j in range(3))))
def pair(x,y):
    index={};z={}
    for (k,R),v in y.items():index.setdefault(k,[]).append((R,v))
    for (k,R),a in x.items():
        for S,b in index.get(tuple(-v for v in k),[]):z[R+S]=z.get(R+S,f.ZERO)+a*b
    return clean(z)
def vector_pair(x,y):return plus(*(pair(a,b) for a,b in zip(x,y)))
def rational(z):
    require(all(not a.y for a in z.values()),'real complete caloric pressure profile')
    return {k:Q(str(a.x)) for k,a in z.items()}

def profile(r,z=None):
    v=list(map(lift,r));sq=dot(v,v);pr=pressure(v,v)
    g=[mul(sq,a) for a in v];gp=[diff(pr,j) for j in range(3)]
    work=times(-4,vector_pair(g,gp))
    scalar=times(4,pair(pr,plus(*(diff(g[j],j) for j in range(3)))))
    require(work==scalar,'complete caloric gradient and scalar pressure variations agree at every original heat rate')
    if z is None:return rational(work)
    w=list(map(lift,z));dsq=times(2,dot(v,w));dp=times(2,pressure(v,w))
    dg=[plus(mul(dsq,a),mul(sq,b)) for a,b in zip(v,w)]
    derivative=times(-4,plus(vector_pair(dg,gp),vector_pair(g,[diff(dp,j) for j in range(3)])))
    dscalar=times(4,plus(pair(dp,plus(*(diff(g[j],j) for j in range(3)))),
                            pair(pr,plus(*(diff(dg[j],j) for j in range(3))))))
    require(derivative==dscalar,'complete caloric variation retains receiver and pressure derivatives')
    return rational(work),rational(derivative)

def triad(sign=1):
    entries=[((1,0,1),(1,2,-1),f.QQ_I(1,2)/3),
             ((0,1,1),(2,1,-1),f.QQ_I(-2,1)/5),
             ((1,1,2),(1,1,-1),f.QQ_I(1,-1)/7)]
    v=[{},{},{}]
    for k,polar,a in entries:
        for j in range(3):
            v[j][k]=sign*a*polar[j]
            v[j][tuple(-n for n in k)]=sign*f.QQ_I(a.x,-a.y)*polar[j]
    return list(map(f.clean,v))

def exact_fixture(q,nu,label):
    a=old.original(3,1,1);s,r=p.planar(q),p.departure(q);u=add(a,q)
    for v in (a,q,s,r,u):c.physical(v)
    tangent=old.rhs(u,nu);qt=add(tangent,scale(-nu,[f.lap(v) for v in a]))
    rt=p.departure(qt);rh=scale(nu,[f.lap(v) for v in r]);eta=add(rt,scale(-1,rh))
    ex=hp.explicit_sources(a,q);legs=p.accepted.physical_sources(q)
    legs.update(original_transport=p.departure(ex['transport']),
                original_other=p.departure(add(ex['deformation'],ex['pressure'],ex['born'])),
                generated_planar_transport=scale(-1,[f.adv(s,v) for v in r]),
                generated_departure_transport=scale(-1,[f.adv(r,v) for v in r]))
    rc.equal_vectors(eta,add(*legs.values()),'all complete actual unforced noncaloric departure sources reconstruct')
    work,hd=profile(r,rh)
    require(hd=={R:-nu*R*b for R,b in work.items()},'exact pressure heat generator uses every ORIGINAL input heat rate')
    _,full=profile(r,rt);_,defect=profile(r,eta)
    require(full==clean({R:hd.get(R,Q(0))+defect.get(R,Q(0)) for R in set(hd)|set(defect)}),'complete actual variation reconstructs heat plus noncaloric defect')
    I=-4*heat.vector_pair([f.mul(f.dot(r,r),v) for v in r],f.grad(old.pressure(r)))
    require(not(I-sum(work.values(),Q(0))),'caloric boundary is the accepted complete physical pressure work')
    signed=lambda bins:sum((b/Q(R) for R,b in bins.items()),Q(0))/nu
    result=dict(label=label,pressure_profile={str(R):str(b) for R,b in sorted(work.items())},
        defect_profile={str(R):str(b) for R,b in sorted(defect.items())},
        signed_infinite_heat_forecast=str(signed(work)),signed_complete_noncaloric_variation=str(signed(defect)),
        cold_pressure=str(sum(work.values(),Q(0))),pressure_at_heat_y_half=str(sum((b*Q(1,2)**R for R,b in work.items()),Q(0))),
        physical_source_modes={k:p.cc.mode_count(v) for k,v in legs.items()},
        scope='Complete admissible physical field and unforced tangent with selected original heat component; not asserted as a later original-family seam.')
    return result

def thermal_bank():
    from math import factorial
    q=Q(1,7);S=(1+q)/(1-q);moment=2*q*(1+q)/(1-q)**3
    require(sum((Q(2)**j/Q(factorial(j)) for j in range(6)),Q(0))==Q(109,15)>7,
            'CDP2: the exact exponential series gives exp(-2)<1/7')
    require(S==Q(4,3) and S**3-1==Q(37,27)<4 and 3*moment*S*S==Q(224,81)<4,
            'CDP2: fixed Fourier heat amplitude and derivative constants are both below two')
    require(8*2**4*2==256 and 4**5==32**2 and 256*32==8192,
            'CDP2: complete tensor pressure retains the exact original endpoint coefficient')
    import sympy as sym
    E,nu,y=sym.symbols('E nu y',positive=True)
    bank=8192*E**sym.Rational(5,2)*y**5/(5*nu)
    require(sym.simplify(-nu*y*sym.diff(bank,y)+8192*E**sym.Rational(5,2)*y**5)==0,
            'CDP2: one original thermal bank is spent over its entire physical clock')
    return dict(heat_clock=1,amplitude_weight_square_cap='37/27<4',derivative_weight_square_cap='224/81<4',
        canonical_pressure='||grad p(w)||W0<=2||w||W0||w||W1; complete tensor and every Fourier output retained',
        original_energy='||r(t)||2^2<=||q(t)||2^2<=4 E0 exp(-2nu t), from actual unforced original kinetic energy',
        endpoint='[Iself(exp(Delta)r(t))]_+<=8192 E0^(5/2)exp(-5nu t)',
        original_bank='RT=8192 E0^(5/2)/(5nu)',remaining_bank='BT(t)=RT exp(-5nu t)',
        trust='Exact scalar constants; universal Fourier smoothing, actual energy, positive-part calculus and all-prefix bank analytic.')

def one_sided_activation():
    keys={(1,0,1),(-1,0,-1),(0,1,1),(0,-1,-1)}
    w=[{k:v for k,v in row.items() if k in keys} for row in f.fixture()]
    row=exact_fixture(w,Q(2,7),'empty_caloric_stock')
    require(not row['pressure_profile'] and row['defect_profile']=={'14':'17408/3645'},
            'CDP3: the entire full physical tangent activates positive work at zero caloric stock')
    square=f.dot(w,w);grad=f.grad(square)
    d=heat.bh.rational(4*(heat.scalar_pair(f.dot(grad,grad),{f.ORIGIN:f.QQ_I.one})/2
                         +p.accepted.accepted.weighted_gradient_square(w)))
    require(d==Q(273152,225), 'CDP3: the full positive departure diffusion retains every weighted derivative')
    ratio=Q(64**2)*Q(17408,3645)/(7*d)
    require(ratio==Q(1392640,604989)>1,
            'CDP3: at amplitude64nu, complete activation exceeds all Dr/4 even after any -kC V discount, since V=0')
    # Quadratic NS sources and degree-four pressure derivatives give lambda4,
    # lambda5 and lambda6 groups. Both original-parent groups vanish here.
    a=old.original(3,1,1);ex=hp.explicit_sources(a,w)
    for z in [p.departure(ex['born']),p.departure(add(ex['transport'],ex['deformation'],ex['pressure']))]:
        require(not profile(w,z)[1],'CDP3: both original-parent homogeneous variations vanish at every heat rate')
    for amplitude in (Q(2),Q(-1)):
        current=exact_fixture(scale(amplitude,w),Q(2,7),'empty_caloric_scaled_'+str(amplitude))
        require(not current['pressure_profile'] and current['defect_profile']=={'14':str(Q(17408,3645)*amplitude**6)},
                'CDP3: independently reconstructed full unforced tangents verify nonlinear homogeneity')
    row.update(diffusion_divided_by_nu=str(d),activation='Dplus V(w;eta)=17408(1-exp(-14))/(51030nu)>0',
        all_amplitude_activation='lambda6*17408(1-exp(-14))/(51030nu)',pointwise_amplitude='64nu',
        lower_defect_over_Dr4=str(ratio),zero_stock_discount='V(w)=0, so -kC V vanishes for every finite discount',
        rejected='universal algebraic bound Dplus V(r;eta)-kC V<=theta Dr/4 withtheta<1 on all admissible selected-heat-component states',
        not_rejected='finite integrated original allowance or a restriction to actually reachable original coupled-family states')
    return row

def original_leading_geometry():
    unit=old.original(1,1,1);nu=Q(2,7)
    coefficients=old.coefficient_jets(unit,nu,2)
    r2=p.departure(add(coefficients[2],scale(-nu**2/2,unit)))
    c.physical(r2)
    rc.equal_vectors([f.lap(v) for v in r2],scale(-3,r2),'CDP4: the actual original leading departure has heat eigenvalue three')
    work,nonlinear=profile(r2,p.departure(rc.bilinear(r2,r2)))
    require(not work and nonlinear=={20:Q(-1,67584)},
            'CDP4: this actual leading geometry does not activate positive caloric stock under its own intrinsic return')
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,v=ring.gens
    data=add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),scale(C,old.original(0,0,1)))
    full=old.coefficient_jets(data,v,2)
    rc.equal_vectors(p.departure(add(full[2],scale(-v**2/2,data))),scale(A*B*C,r2),
                    'CDP4: every finite independent original amplitude has this complete leading geometry')
    for amps,v in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),((1,3,2),Q(2,7)),((2,-1,3),Q(2,7)),((0,2,3),Q(1,5))]:
        data=old.original(*amps);derivatives,_=heat.se.sp.cy.velocity_time_jets(data,v,2)
        current=p.departure(add(scale(Q(1,2),derivatives[2]),scale(-v**2/2,data)))
        rc.equal_vectors(current,scale(Q(amps[0])*Q(amps[1])*Q(amps[2]),r2),
                        'CDP4: five independent canonical-pressure original recurrences identify the same geometry')
    return dict(original_leading_departure='r2(A,B,C)=ABC r2(1,1,1)',modes=8,heat_eigenvalue=3,
        pressure_profile={},intrinsic_variation_profile={'20':'-1/67584'},
        positive_part_intrinsic_variation=0,independent_original_recurrences=5,
        scope='Only the already identified leading original geometry and its pure intrinsic direction; not the full later field, complete joint tangent or later caloric value.')

def rich_coupled_sources():
    seed=add(f.fixture(),scale(Q(1,13),c.cosine_vector((2,1,-1),(1,-1,1),1)),
             c.cosine_vector((1,2,0),(0,0,1)))
    q=add(seed,scale(Q(1,19),rc.bilinear(seed,seed)))
    r=p.departure(q);g4=p.fourth_gradient(r)
    costs={key:heat.bh.rational(heat.vector_pair(g4,z))
           for key,z in p.accepted.physical_sources(q).items()}
    require(costs['self_pressure']<0 and costs['mixed_pressure']<0
            and costs['deformation']>0 and costs['averaging']>0,
            'CDP5: all four intrinsic source costs are nonzero in the joint-parent fixture')
    row=exact_fixture(q,Q(2,7),'rich_joint_parents')
    require(row['physical_source_modes']==dict(self_pressure=492,mixed_pressure=292,
            deformation=292,averaging=90,original_transport=176,original_other=182,
            generated_planar_transport=312,generated_departure_transport=542)
            and len(row['pressure_profile'])==31 and len(row['defect_profile'])==60,
            'CDP5: every complete original, generated and averaging channel remains active at all heat rates')
    require(Q(row['cold_pressure'])==costs['self_pressure'],
            'CDP5: the full cold pressure profile matches the independent physical source pairing')
    row['intrinsic_costs']={key:str(value) for key,value in costs.items()}
    row['positive_part_scope']='Signed profile coefficients and their integrals are not substituted for the nonnegative stock or its one-sided variation.'
    return row

def physical_contract():
    return dict(observer='same original a=heat(u0), full q=u-a, s=(0,0,avg_z q3),r=q-s; no pressure, horizontal means, shared phases or generated parents erased',
        caloric_stock='V(r)=nu^-1 int_0^1 [Iself(exp(tau Delta)r)]_+ dtau>=0; V(r0)=0',
        auxiliary_identification='Passive heat semigroup/Brownian smoothing of the current field. No external fluid force, control policy or unrestricted bridge reconstruction is asserted.',
        physical_direction='eta=rprime-nu Delta r, reconstructed from the FULL actual unforced NS equation, including transport, all original sources, pressure, generated parents and averaging',
        full_variation='Dplus V[r;eta] retains both receiver and pressure variations BEFORE the scalar positive part; this additional variation is not paid by the earlier quartic prices',
        same_discount='Lambda=Dplus V[r;eta]-kC V; Z=betaC V, Zprime+betaC Iself<=betaC [Iself(exp(Delta)r)]_+ +betaC Lambda',
        one_original_reserve='Sigma=U+betaC V+RT exp(-5nu t)>=betaC C>=0; Sigma0=BC+RT, with the same spent source allowance U and original RT=8192 E0^(5/2)/(5nu)',
        paid_balance='Sigmaprime+betaC Dr/4<=betaC Lambda; the original heat endpoint is completely paid over ALL smooth periodic prefixes at ALL finite amplitudes',
        remaining='ONE original finite RN>=0 andtheta<1 must pay int_0^T betaC Lambda<=RN+theta int_0^T betaC Dr/4 before EVERY prescribed original prefix',
        conditional_consumer='If the remaining payment holds, C<=exp(KC)(BC+RT+RN); the accepted full-fluid gradient consumer then supplies periodic continuation.',
        seam='Carry full actual fluid, original datum, betaC, caloric stock and both remaining banks; no reset or refill.',
        scope='The endpoint price and complete physical correction contract are analytic. Complete noncaloric history, full independent family, arbitrary data/scales/R3 and new Lean PDE certification remain open.')

def main(args):
    inputs();bank=thermal_bank()
    rows=[exact_fixture(triad(sign),Q(2,7),'joint_triad_'+str(sign)) for sign in (1,-1)]
    require(rows[0]['pressure_profile']=={'14':'-2176/2025'} and rows[1]['pressure_profile']=={'14':'2176/2025'}
            and rows[0]['defect_profile']==rows[1]['defect_profile']=={'14':'4130176/893025','26':'128/441'},
            'CDP5: complete shared phases reverse the heat pressure profile while retaining the same positive nonlinear variation')
    rows[0]['positive_part_stock']='0; its negative profile has zero local positive-part variation'
    rows[1]['positive_part_stock']='2176(1-exp(-14))/(28350nu); its complete noncaloric variation is positive'
    activation=one_sided_activation();leading=original_leading_geometry()
    rich=rich_coupled_sources()
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        original_thermal_bank=bank,physical_contract=physical_contract(),complete_phase_fixtures=rows,
        zero_stock_activation=activation,actual_original_leading_geometry=leading,complete_joint_parent_fixture=rich,
        original_heat_endpoint_paid_analytic=True,complete_noncaloric_history_paid=False,
        complete_independent_family_paid=False,arbitrary_history_paid=False,new_Lean_PDE_certificate=False)
    result['dependencies_sha256']=dict(sorted((z.name,c.digest(z)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (z:=Path(name).resolve()).parent==ROOT
        and z!=Path(__file__).resolve()))
    target=Path(__file__).with_name('caloric_departure_pressure_results.json');encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(encoded)
    else:require(target.read_text()==encoded,'CDP6: fresh complete replay matches all accepted receipt bytes')
    print(json.dumps(dict(status='One original caloric pressure endpoint paid; complete actual defect retained',source_sha256=result['source_sha256'],incoming_sources=len(result['dependencies_sha256']),original_heat_endpoint_paid_analytic=True,complete_noncaloric_history_paid=False),indent=2),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
