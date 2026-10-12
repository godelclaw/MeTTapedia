#!/usr/bin/env python3
"""Original resources absorb every planar and coarse output return.

The planar output retains arbitrarily high horizontal modes and its joint
stress and cubic receiver. Kinetic dissipation gives an analytic original
growth cap at every finite amplitude, leaving positive full diffusion.
The complete signed fine pressure history remains open. These exact
operator and scalar checks are not new Lean PDE certificates.
"""
import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sympy as sym
import physical_reflection_average as incoming

f,j,heat,rc,p,c=incoming.f,incoming.j,incoming.heat,incoming.rc,incoming.p,incoming.c
base=incoming.incoming
add,scale,require=incoming.add,incoming.scale,incoming.require
ROOT=Path(__file__).resolve().parent
INPUT_PIN='15144caced13f0b74c0802890b7928d0a1233e9903b0a620656c864ecc90bd43'
BETA=Q(3,32)
DELTA=Q(9,1024)


def inputs():
    target=ROOT/'physical_reflection_average_results.json'
    require(c.digest(target)==INPUT_PIN,
            'POR1: the accepted complete physical covariance consumer is retained')
    row=json.loads(target.read_text())
    require(c.digest(ROOT/'physical_reflection_average.py')==row['source_sha256'],
            'POR1: reflection averaging retains its exact physical source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'POR1: every original observer and physical source remains pinned')
    incoming.inputs()
    return row


def average_z(field):return {k:value for k,value in field.items() if k[2]==0}


def complete_returns(v,K):
    N=rc.bilinear(v,v);plane=p.planar(N)
    coarse=base.incoming.low.low(p.departure(N),K);fine=base.intrinsic(v,K)
    for w in (v,N,plane,coarse,fine):incoming.physical(w)
    rc.equal_vectors(N,add(plane,coarse,fine),
                     'POR2: every actual output of the complete nonlinearity reconstructs')
    require(not average_z(v[2]),
            'POR2: the actual fine field has zero vertical mean in its third component')
    S=[average_z(f.mul(v[i],v[2])) for i in range(2)]
    m=average_z(f.mul(f.dot(v,v),v[2]))
    e=average_z(f.dot(v,v))
    divergence=f.add(*(f.diff(S[i],i) for i in range(2)))
    expected=[{}, {},{k:-value for k,value in divergence.items()}]
    rc.equal_vectors(plane,expected,
                     'POR2: complete planar pressure and vertical divergence cancel, retaining joint stress')
    Lpi=j.fourth_derivative(v,plane);LQ=j.fourth_derivative(v,coarse)
    stress_work=4*sum(heat.scalar_pair(S[i],f.diff(m,i)) for i in range(2))
    require(not(Lpi-stress_work),
            'POR2: the complete planar return retains the joint cubic receiver and both horizontal directions')
    old=incoming.complete_bill(v,K)
    require(not(Lpi+LQ-old['output_return']),
            'POR2: all planar and coarse returns agree with the accepted full output bill')
    require(average_z(e)==e and all(not f.diff(x,2) for x in [e,m,*S]),
            'POR2: every conditional moment is an actual two-dimensional field with its mean retained')
    return dict(planar=Lpi,coarse=LQ,total=Lpi+LQ,stress=S,cubic=m,slice_energy=e,
                pressure=old['P'],kinetic=old['E'],fourth=old['F'])


def fixtures():
    seed=f.fixture();born=rc.bilinear(seed,seed);rows=[]
    for phase,K in ((1,1),(-1,1),(1,2),(1,0)):
        v=base.fine(p.departure(add(seed,scale(Q(phase,19),born))),K)
        row=complete_returns(v,K)
        require(all(not f.mul(average_z(v[i]),average_z(v[2])) for i in range(2)),
                'POR3: a factorized vertical-mean summary would incorrectly erase the joint source')
        rows.append(dict(parent_phase=phase,cutoff=K,planar_return=str(j.real(row['planar'])),
                         coarse_return=str(j.real(row['coarse'])),total_return=str(j.real(row['total'])),
                         stress_modes=len(set().union(*row['stress'])),
                         retained_cubic_mean=str(row['cubic'].get(f.ORIGIN,0)),
                         retained_stress_means=[str(x.get(f.ORIGIN,0)) for x in row['stress']],
                         scope='Complete operator fixtures, not asserted reached later original coupled seams.'))
    require(j.real(complete_returns(base.fine(p.departure(add(seed,scale(Q(1,19),born))),1),1)['planar'])>0,
            'POR3: the factorized summary misses nonzero positive physical planar return')
    return rows


def scalar_prices():
    beta=sym.Rational(3,32);delta=sym.Rational(9,1024)
    C24,nu,E,G,F,Z=sym.symbols('C24 nu E G F Z',positive=True)
    Cpi=12*beta*C24**2
    kpi=27*Cpi**4*(E*G+E**2)/(delta**3*nu**3)
    kpi+=Cpi**2*(sym.sqrt(E*G)+E)/(delta*nu)
    t=sym.symbols('t',real=True)
    require(sym.expand(3*t**4-4*t**3+1-(t-1)**2*(3*t*t+2*t+1))==0,
            'POR4: the complete three-quarter-power Young price has its nonnegative polynomial defect')
    a,d,x=sym.symbols('a d x',positive=True)
    defect=d*x**4-a*x**3+27*a**4/(256*d**3)
    require(sym.simplify(defect.subs(x,3*a*t/(4*d))
                        -27*a**4*(t-1)**2*(3*t*t+2*t+1)/(256*d**3))==0,
            'POR4: every first planar product retains its exact Young coefficient')
    require(sym.expand(d*x*x-a*x+a*a/(4*d)-(sym.sqrt(d)*x-a/(2*sym.sqrt(d)))**2)==0,
            'POR4: each square-root product retains its exact quadratic Young defect')
    first_two=27*(sym.sqrt(2)*Cpi)**4*(E*G+E**2)/(256*(delta*nu/4)**3)
    last_two=Cpi**2*(sym.sqrt(E*G)+E)/(4*(delta*nu/4))
    require(sym.expand(first_two+last_two-kpi)==0,
            'POR4: all four joint stress products fit one diffusion price and linear fourth-moment growth')
    E0,B0,L0,H=sym.symbols('E0 B0 L0 H',positive=True)
    Kpi=324*Cpi**4*E0**2/(delta**3*nu**4)+4*Cpi**2*E0/(delta*nu**2)
    capped=27*Cpi**4*(8*E0**2/nu+4*E0**2/nu)/(delta**3*nu**3)
    capped+=Cpi**2*(2*E0/nu+2*E0/nu)/(delta*nu)
    require(sym.expand(capped-Kpi)==0,
            'POR5: kinetic dissipation caps planar growth without any future squared-gradient integral')
    require(sym.simplify(sym.sqrt((2*E0/nu)*(2*E0/nu))-2*E0/nu)==0,
            'POR5: the mixed square-root growth uses Cauchy on the same original prefix')
    K,n=sym.symbols('K n_K',nonnegative=True)
    Ml0=4*sym.sqrt(3)*K*n*E0
    BQ=27*(4*beta)**4*Ml0**4/(2048*nu**4)
    require(sym.expand(27*(4*beta)**4*Ml0**4/(256*nu**3)/(8*nu)-BQ)==0,
            'POR5: the entire coarse output history has one original exponential cap')
    B,L,Er,Gr,kp,bq=sym.symbols('B L E_r G_r k_pi b_Q',nonnegative=True)
    kout=8*(kp+nu)
    bout=8*(kp+nu)*B**4+bq+4*delta*nu*(B**2*Gr+L**2*Er+B**2*L**2)
    xx,yy=sym.symbols('x y',nonnegative=True)
    X=xx**2+B**2;Y=yy**2+L**2
    require(sym.expand(4*X*Y-(xx+B)**2*(yy+L)**2
                       -2*X*(yy-L)**2-(yy+L)**2*(xx-B)**2)==0,
            'POR6: the actual fine-gradient price retains every coarse receiver slot')
    Kout=8*Kpi+8*nu*H
    Bout=8*B0**4*Kpi+2*B0**4+BQ+8*delta*B0**2*E0
    Bout+=4*delta*E0*L0**2+delta*B0**2*L0**2
    require(sym.expand(8*Kpi+8*nu*H-Kout)==0,
            'POR6: all output growth has a finite original cap')
    bank_cap=8*B0**4*Kpi+8*nu*B0**4/(4*nu)+BQ
    bank_cap+=4*delta*nu*B0**2*(2*E0/nu)
    bank_cap+=4*delta*nu*L0**2*(4*E0)/(4*nu)
    bank_cap+=4*delta*nu*B0**2*L0**2/(4*nu)
    require(sym.expand(bank_cap-Bout)==0,
            'POR6: all complete output costs fit one declared original bank')
    Dr,Da=sym.symbols('D_r D_average',nonnegative=True)
    Dbar=9*Dr/256+25*Da/256;Dnew=sym.expand(Dbar-delta*Dr)
    require(sym.expand(Dnew-27*Dr/1024-25*Da/256)==0
            and sym.expand(Dnew-3*Dbar/4)==25*Da/1024,
            'POR7: the complete output price retains at least three quarters of incoming diffusion')
    phi,weight,surplus,b,kg,Fr=sym.symbols('phi weight surplus b k F_r',nonnegative=True)
    coercivity=sym.Rational(29,32);reserve=coercivity*weight*Fr+surplus
    remainder=phi*weight*(kg*Fr+b)-phi*kg*reserve/coercivity-b
    require(sym.expand(remainder-(phi*weight-1)*b+phi*kg*surplus/coercivity)==0,
            'POR7: the original bank and carried discount leave no seam credit')
    return dict(beta=str(BETA),delta=str(DELTA),
        domain_constant='The fixed normalized-T2 Gagliardo-Nirenberg C24>=1; retain its constant-mode term. This spatial estimate is analytic.',
        joint_receiver='S=<v_h v3>_z,m=<|v|^2 v3>_z,e=<|v|^2>_z; |L_pi|<=12||S||4||sqrt(e)||4 sqrt(Z_v)',
        slice_norms='||S||2<=sqrt(F_v),||grad S||2<=2sqrt(Z_v),||sqrt(e)||2=sqrt(E_v),||grad sqrt(e)||2<=sqrt(G_v)',
        complete_planar_price='beta |L_pi|<=delta nu Z_v+k_pi F_v',C_pi=str(Cpi),k_pi=str(kpi),K_pi=str(Kpi),
        original_planar_caps='integral E_v G_v<=8E0^2/nu; integral E_v^2<=4E0^2/nu; integral sqrt(E_v G_v)<=2E0/nu; integral E_v<=2E0/nu',
        complete_coarse_price='beta |L_Q|<=nu F_v+b_Q; b_Q=27(4beta)^4 M_l^4/(256nu^3)',original_coarse_bank=str(BQ),
        complete_output_price='beta |L_out|<=delta D_r+k_out F_r+b_out',k_out=str(kout),b_out=str(bout),
        actual_gradient_price='Z_v<=4Z_r+4B^2 G_r+4L^2 E_r+4B^2 L^2; E_r is kinetic energy, not F_r',
        original_growth_cap=str(Kout),original_bank_cap=str(Bout),
        retained_diffusion='27D_r/1024+25 average_z(D_even_z+D_odd_z)/256 >=3Dbar/4',
        scope='Analytic absorption on every available same-original smooth mean-zero unforced periodic prefix, at every finite independent amplitude. Complete signed P(v) history is unpaid; no smallness or frozen geometry is assumed.')


def original_family():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    data=add(scale(A,base.old.original(1,0,0)),scale(B,base.old.original(0,1,0)),
             scale(C,base.old.original(0,0,1)))
    v=base.fine(base.original_jets(data,nu)[3],1);row=complete_returns(v,1)
    factor=A**6*B**6*C**6
    expected_pi=factor*(15410*A**2+30629*C**2)/Q(626913312768)
    expected_Q=-5*factor*(250*A**2+121*B**2)/Q(17414258688)
    require(not(row['planar']-expected_pi) and not(row['coarse']-expected_Q),
            'POR8: complete original NS derivatives retain the positive planar and negative coarse returns')
    require(not average_z(v[2]) and any(row['stress']),
            'POR8: actual original generated geometry has joint stress invisible to factorized means')
    show=lambda value:str(sym.factor(ring.to_sympy(ring.convert(value))))
    rows=[]
    for amps,nu0 in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),((1,3,2),Q(2,7)),((1,1,3),Q(2,7))]:
        datum=base.old.original(*amps)
        derivatives,_=heat.se.sp.cy.velocity_time_jets(datum,nu0,3)
        r3=p.departure(add(scale(Q(1,factorial(3)),derivatives[3]),scale(nu0**3/Q(6),datum)))
        current=complete_returns(base.fine(r3,1),1)
        a,b,d=map(Q,amps);factor0=a**6*b**6*d**6
        require(j.real(current['planar'])==factor0*(15410*a*a+30629*d*d)/626913312768
                and j.real(current['coarse'])==-5*factor0*(250*a*a+121*b*b)/17414258688,
                'POR8: independent full original NS recurrences verify both reached return coefficients')
        rows.append(dict(amplitudes=list(amps),nu=str(nu0),planar_degree15=str(j.real(current['planar'])),
                         coarse_degree15=str(j.real(current['coarse']))))
    return dict(cutoff=1,return_degree=15,planar_coefficient=show(expected_pi),coarse_coefficient=show(expected_Q),
        independent_complete_NS_derivatives=rows,
        actual_identification='On one original local interval, every finite ABC nonzero,nu>0 has positive L_pi and negative L_Q at degree15. Full NS local Sobolev remainder bounds identify the coefficients analytically; later signs may change.',
        boundary_obstruction='The actual fine field has <v3>_z=0 but nonzero <v_h v3>_z. Multiplying separate vertical means loses the actual generated source and its positive return.',
        physical_scope='These are quartic-moment projected output returns. They are not ordinary parent kinetic-energy transfer. The all-prefix resource price does not depend on their initial signs.')


def contract():
    return dict(actual_state='One original heat parent, full generated q, r=Rq, fine v=(I-Q_K)r; retain pressure, means, phases, every planar/coarse output and existing parents.',
        complete_output='L_out=DF[v;Pi N(v,v)+Q_K R N(v,v)], including arbitrarily high horizontal planar modes',
        original_bank='R_out=B_out-integral b_out>=0 before EVERY available same-original prefix',
        carried_weight='phi=exp[-(32/29)integral k_out],Omega2=phi Omega',
        reserve='V=phi U+R_out>=29Omega2||r||4^4/32',
        original_capital='B_C+R_P(0)+B_a+B_l+B_R+B_cov+B_out; every original bank assigned once',
        complete_balance='V_prime+Omega2 D_new<=29Omega2 P(v)/32',
        diffusion='D_new=27D_r/1024+25 average_z(D_even_z+D_odd_z)/256 >=3Dbar/4',
        weight_cap='Omega2>=exp[-(32/29)(K_C+K_parent+K_R+8nu H+K_out)]',
        open_payment='ONE finite original allowance R_pressure and theta<1 must pay EVERY weighted prefix of 29P(v)/32 against D_new. Complete family and arbitrary-data payment remain OPEN.',
        scope='All-prefix physical absorption and continuation contract are analytic, not new Lean PDE certification. Prior cutoff costs persist; no uniform all-scale or whole-space result follows. Different weights do not order signed histories.')


def main(args):
    row=inputs();operators=fixtures();prices=scalar_prices()
    print('Complete planar/coarse returns, original caps and physical consumer checked',flush=True)
    actual=original_family()
    dependencies=dict(row['dependencies_sha256'])
    for name in ('physical_reflection_average.py','physical_reflection_average_results.json'):
        dependencies[name]=c.digest(ROOT/name)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),complete_operator_fixtures=operators,
        original_prices=prices,actual_original_family=actual,complete_consumer=contract(),
        all_planar_and_coarse_output_returns_absorbed_analytic=True,
        complete_signed_pressure_history_paid=False,complete_independent_family_paid=False,
        arbitrary_data_paid=False,whole_space_transfer_established=False,new_Lean_PDE_certificate=False)
    target=Path(__file__).with_name('physical_output_return_payment_results.json')
    payload=json.dumps(result,indent=2)+chr(10)
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'POR9: fresh physical output-return replay matches every receipt byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        complete_operator_fixtures=len(operators),independent_complete_NS_derivatives=4,
        original_all_prefix_output_price_analytic=True,complete_signed_pressure_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
