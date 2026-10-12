#!/usr/bin/env python3
"""Uniform reflection mixing retains physical pressure and boundary returns.

The actual coupled family preserves three physical reflection symmetries.
Uniformly averaging joint phase contrasts gives an exact fourth-moment and
covariance observer. Its intrinsic covariance work has an analytic
original-prefix absorption price. Removing all pressure from that averaged
bill loses fourth-moment coercivity. Complete fine history remains open;
these exact checks are not new Lean PDE certification.
"""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
import sympy as sym
from sympy.polys.rings import PolyElement
import physical_coarse_receiver_payment as incoming

f,j,heat,rc,p,c=incoming.f,incoming.j,incoming.heat,incoming.rc,incoming.p,incoming.c
add,scale,require=incoming.add,incoming.scale,incoming.require
ROOT=Path(__file__).resolve().parent
INPUT_PIN='c4a5b70fcfafc062c5ff6d5c1af6f5353478fbb37d9c82d9968ae8b4d42ee203'
ALPHA=Q(1,8)
GROUP=(
    ('y_reflection',(1,-1,1),(0,0,0)),
    ('z_reflection_x_half_shift',(1,1,-1),(1,0,0)),
    ('x_reflection_yz_half_shift',(-1,1,1),(0,1,1)),
)


def inputs():
    path=ROOT/'physical_coarse_receiver_payment_results.json'
    require(c.digest(path)==INPUT_PIN,'RAV1: the accepted paid receiver and original fine-history contract are retained')
    row=json.loads(path.read_text())
    require(c.digest(ROOT/'physical_coarse_receiver_payment.py')==row['source_sha256'],
            'RAV1: the actual fine field and full original reserve retain their source')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name==name and c.digest(ROOT/name)==pin,
                'RAV1: every incoming full physical source remains pinned')
    incoming.inputs()
    return row


def covariance(w,z=None):
    if z is None:
        return [[heat.scalar_pair(w[i],w[k]) for k in range(3)] for i in range(3)]
    return [[heat.scalar_pair(w[i],z[k])+heat.scalar_pair(z[i],w[k])
             for k in range(3)] for i in range(3)]


def trace(C):return sum(C[i][i] for i in range(3))
def matrix_pair(C,D):return sum(C[i][k]*D[i][k] for i in range(3) for k in range(3))
def second_stock(C):return Q(1,4)*trace(C)**2+Q(1,2)*matrix_pair(C,C)
def second_variation(C,Cz):return Q(1,2)*trace(C)*trace(Cz)+matrix_pair(C,Cz)


def conjugate_real_parameters(value):
    """Conjugate Gaussian coefficients; A, B, C and nu are real parameters."""
    if isinstance(value, PolyElement):
        require(value.ring.domain == f.QQ_I
                and {str(variable) for variable in value.ring.symbols}
                    <= {'A', 'B', 'C', 'nu'},
                'RAV4: formal physical fields use only the declared real parameters')
        return value.ring.from_dict({monomial: f.QQ_I(coefficient.x, -coefficient.y)
                                    for monomial, coefficient in value.items()})
    coefficient = f.QQ_I.convert(value)
    return f.QQ_I(coefficient.x, -coefficient.y)


def physical(w):
    require(not rc.divergence(w) and all(f.ORIGIN not in row for row in w),
            'RAV4: complete fields are mean-zero and incompressible')
    require(all(row.get(tuple(-coordinate for coordinate in k), 0)
                == conjugate_real_parameters(value)
                for row in w for k, value in row.items()),
            'RAV4: rational and real-parameter fields retain Hermitian reality')


def physical_transform(w,signs,shifts):
    out=[{} for _ in range(3)]
    for i,field in enumerate(w):
        for k,value in field.items():
            target=tuple(signs[a]*k[a] for a in range(3))
            phase=-1 if sum(k[a]*shifts[a] for a in range(3))%2 else 1
            out[i][target]=signs[i]*phase*value
    return out


def translate(w,quarter_shifts):
    imaginary=f.QQ_I(0,1)
    return [{k:imaginary**(sum(k[a]*quarter_shifts[a] for a in range(3))%4)*value
             for k,value in row.items()} for row in w]


def universal_observer():
    x=sym.Matrix(sym.symbols('x0:3'));y=sym.Matrix(sym.symbols('y0:3'))
    e,o=(x+y)/2,(x-y)/2
    local=2*e.dot(e)*o.dot(o)+4*e.dot(o)**2
    contracted=sym.Rational(3,8)*(x.dot(x)**2+y.dot(y)**2)-x.dot(x)*y.dot(y)/4-x.dot(y)**2/2
    require(sym.expand(local-contracted)==0,
            'RAV2: the complete shared reflection contrast has its exact two-point polynomial')
    F,E,CC,alpha=sym.symbols('F E CC alpha',real=True)
    Qc=E**2/4+CC/2;M=3*F/4-Qc
    corrected=sym.expand(F-alpha*M)
    require(sym.expand(corrected-(1-3*alpha/4)*F-alpha*Qc)==0,
            'RAV2: the averaged observer retains its exact fourth-moment coefficient')
    require(sym.expand(corrected.subs(alpha,sym.Rational(4,3))-4*Qc/3)==0,
            'RAV2: pressure cancellation at the critical coefficient loses quartic control')
    a,b,d,x0,y0,z0=sym.symbols('a b d x y z',real=True)
    norm=a*a+b*b+d*d+2*(x0*x0+y0*y0+z0*z0);T=a+b+d
    require(sym.expand(3*norm-T*T-(a-b)**2-(a-d)**2-(b-d)**2
                       -6*(x0*x0+y0*y0+z0*z0))==0,
            'RAV2: the covariance lower stock bound has an exact square certificate')
    require(sym.expand(T*T-norm-2*((a*b-x0*x0)+(a*d-y0*y0)+(b*d-z0*z0)))==0,
            'RAV2: positive covariance minors give the upper stock bound')
    N,k=sym.symbols('N k',positive=True,integer=True)
    pair_count=sym.summation(k*k,(k,1,N))+sym.summation(k*k,(k,1,N-1))
    require(sym.expand(pair_count-(2*N**3+N)/3)==0,
            'RAV2: the concentration comparison counts every equal-sum pair')
    nu,B,E0,G,Fv,Fr,B0,H=sym.symbols('nu B E0 G Fv Fr B0 H',positive=True)
    alpha=sym.Rational(1,8)
    w,z=sym.symbols('w z',real=True)
    require(sym.expand(nu*w*w+alpha**2*E0**2*z*z/nu-2*alpha*E0*w*z
                       -(sym.sqrt(nu)*w-alpha*E0*z/sym.sqrt(nu))**2)==0,
            'RAV3: covariance absorption has its complete nonnegative Young defect')
    x0,y0=sym.symbols('x y',nonnegative=True)
    require(sym.expand(8*(x0**4+y0**4)-(x0+y0)**4
                       -(x0-y0)**2*(7*x0*x0+10*x0*y0+7*y0*y0))==0,
            'RAV3: the fine fourth moment retains its full coarse receiver price')
    bank=2*B0**4+32*alpha**2*E0**3/nu**2
    require(sym.expand(8*nu*B0**4/(4*nu)+alpha**2*(4*E0)**2/nu*(2*E0/nu)-bank)==0,
            'RAV3: the entire covariance additive history has one finite original cap')
    chi,weight,b,surplus=sym.symbols('chi weight b surplus',nonnegative=True)
    coercivity=sym.Rational(29,32)
    reserve=coercivity*weight*Fr+surplus
    remainder=chi*weight*(8*nu*Fr+b)-8*nu*chi*reserve/coercivity-b
    require(sym.expand(remainder-(chi*weight-1)*b
                       +8*nu*chi*surplus/coercivity)==0,
            'RAV3: covariance is absorbed with the same spent bank and no new seam credit')
    return dict(
        reflection='J_h v(x)=v(2h-x); e_h=(v+J_h v)/2,o_h=(v-J_h v)/2',
        exact_average='Mbar=3F/4-Q(C),Q(C)=E^2/4+tr(C^2)/2,C=integral v tensor v,E=trace C',
        measure_scope='Normalized periodic means; the map (x,h)->(x,2h-x) preserves product Haar measure. This spatial transfer is analytic.',
        stock_bounds='5E^2/12<=Q(C)<=3E^2/4<=3F/4',
        corrected_observer='F-alpha Mbar=(1-3alpha/4)F+alpha Q(C)',
        current_alpha=str(ALPHA),current_fourth_coefficient='29/32',
        critical_alpha='4/3',critical_observer='4Q(C)/3; no uniform fourth-moment coercivity',
        nonlinear_variation='DMbar[v;z]=3DF[v;z]/4-DQ(C)[Cz],Cz=integral(v tensor z+z tensor v)',
        original_covariance_price='|alpha tr(C C_eta)|<=nu F_v+alpha^2 E_v^2 G_v/nu<=8nu F_r+8nu B^4+alpha^2 E_v^2 G_v/nu',
        original_caps='E_v<=4E0 exp(-2nu t),integral G_v<=2E0/nu,B<=B0 exp(-nu t)',
        original_covariance_bank=str(bank),
        covariance_growth_cap='8nu H, absorbed through the retained reserve coercivity',
        covariance_scope='Analytic absorption on every actual same-original smooth periodic prefix. It does not independently bound the absolute covariance bill without its growth term, or pay pressure and projected output returns.')


def complete_bill(v,cutoff):
    C=covariance(v);E=trace(C);F=j.fourth(v)
    N=rc.bilinear(v,v);eta=incoming.intrinsic(v,cutoff);lower=add(N,scale(-1,eta))
    for w in (v,N,eta,lower):physical(w)
    P=incoming.pressure(v);DF=j.fourth_derivative(v,eta);L=j.fourth_derivative(v,lower)
    require(not(j.fourth_derivative(v,N)-P) and not(DF-P+L),
            'RAV4: the complete pressure and every discarded-output return reconstruct fine work')
    Cz=covariance(v,eta);dQ=second_variation(C,Cz)
    require(not trace(Cz),
            'RAV4: the intrinsic fine source conserves kinetic energy through the actual orthogonal projection')
    dm=Q(3,4)*DF-dQ;bill=P-ALPHA*dm
    require(not(bill-Q(29,32)*P-Q(3,32)*L-ALPHA*dQ),
            'RAV4: reflection averaging retains physical pressure, covariance and boundary returns')
    return dict(C=C,E=E,F=F,Mbar=Q(3,4)*F-second_stock(C),
                P=P,output_return=L,covariance_work=dQ,averaged_bill=bill,
                fixed_bill=P-ALPHA*j.phase_derivative(v,eta))


def complete_fixtures():
    seed=f.fixture();born=rc.bilinear(seed,seed);rows=[]
    for sign,K in ((1,1),(-1,1),(1,2),(1,0)):
        v=incoming.fine(p.departure(add(seed,scale(Q(sign,19),born))),K)
        row=complete_bill(v,K);N=rc.bilinear(v,v)
        for name,signs,shifts in GROUP:
            transformed=physical_transform(v,signs,shifts)
            rc.equal_vectors(rc.bilinear(transformed,transformed),physical_transform(N,signs,shifts),
                             'RAV5: the complete unforced nonlinearity commutes with physical coordinate transformations')
            rc.equal_vectors(incoming.intrinsic(transformed,K),
                             physical_transform(incoming.intrinsic(v,K),signs,shifts),
                             'RAV5: the actual fine, planar and Leray projections retain the physical symmetry')
        for shifts in ((1,0,0),(0,1,1),(1,-1,1)):
            translated=translate(v,shifts);physical(translated)
            rc.equal_vectors(rc.bilinear(translated,translated),translate(N,shifts),
                             'RAV5: translated observers retain the complete physical nonlinearity')
            rc.equal_vectors(incoming.intrinsic(translated,K),
                             translate(incoming.intrinsic(v,K),shifts),
                             'RAV5: actual translated observers retain every projected output')
            require(not(j.fourth(translated)-row['F'])
                    and not(incoming.pressure(translated)-row['P']),
                    'RAV5: translation preserves the physical moment and complete pressure')
        rows.append(dict(parent_phase=sign,cutoff=K,
                         fourth=str(j.real(row['F'])),energy=str(j.real(row['E'])),
                         averaged_contrast=str(j.real(row['Mbar'])),
                         pressure=str(j.real(row['P'])),output_return=str(j.real(row['output_return'])),
                         covariance_work=str(j.real(row['covariance_work'])),
                         averaged_bill=str(j.real(row['averaged_bill'])),
                         scope='Complete operator states, not asserted reached later original coupled seams.'))
    return rows


def original_coupled():
    ring=f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu=ring.gens
    data=add(scale(A,incoming.old.original(1,0,0)),scale(B,incoming.old.original(0,1,0)),
             scale(C,incoming.old.original(0,0,1)))
    r=incoming.original_jets(data,nu)
    for w in (data,*r):
        physical(w)
        for name,signs,shifts in GROUP:
            rc.equal_vectors(w,physical_transform(w,signs,shifts),
                             'RAV6: every independent original amplitude and complete derivative retains the physical symmetry')
    v=incoming.fine(r[3],1);row=complete_bill(v,1)
    require(all(not row['C'][i][k] for i in range(3) for k in range(3) if i!=k),
            'RAV6: the complete coupled fine covariance has zero off-diagonal entries')
    factor=A**6*B**6*C**6
    expected=dict(
        P=-factor*(3382591*A**2+2623880*B**2+4907549*C**2)/Q(40226937569280),
        output_return=-factor*(29590*A**2+21780*B**2-30629*C**2)/Q(626913312768),
        covariance_work=factor*(8*A**2-17*B**2-15*C**2)/Q(967458816),
        averaged_bill=-factor*(204921308*A**2+166225220*B**2+277835277*C**2)/Q(2574524004433920))
    for key,value in expected.items():
        require(not(row[key]-value),'RAV6: complete original derivatives reconstruct each signed averaged-return coefficient')
    require(not(row['fixed_bill']-row['P']),
            'RAV6: the fixed odd-sector correction retains its previously delayed first return')
    show=lambda x:str(sym.factor(ring.to_sympy(ring.convert(x))))
    independent=[]
    from math import factorial
    for amps,viscosity in [((1,1,1),Q(1,500)),((3,1,1),Q(1,5000)),
                           ((1,3,2),Q(2,7)),((1,1,3),Q(2,7))]:
        datum=incoming.old.original(*amps)
        derivatives,_=heat.se.sp.cy.velocity_time_jets(datum,viscosity,3)
        heat3=scale(-viscosity**3/Q(6),datum)
        rr3=p.departure(add(scale(Q(1,factorial(3)),derivatives[3]),scale(-1,heat3)))
        rr=incoming.fine(rr3,1);current=complete_bill(rr,1)
        a,b,d=map(Q,amps);q=a**6*b**6*d**6
        target=-q*(204921308*a*a+166225220*b*b+277835277*d*d)/2574524004433920
        require(j.real(current['averaged_bill'])==target,
                'RAV7: independent full NS derivatives identify the actual averaged family return')
        for name,signs,shifts in GROUP:rc.equal_vectors(rr,physical_transform(rr,signs,shifts),
                    'RAV7: independent physical histories retain the reflection sector')
        independent.append(dict(amplitudes=list(amps),nu=str(viscosity),
             covariance_work=str(j.real(current['covariance_work'])),
             output_return=str(j.real(current['output_return'])),
             averaged_bill=str(j.real(current['averaged_bill']))))
    return dict(cutoff=1,bill_degree=15,
        complete_coefficients={key:show(value) for key,value in expected.items()},
        covariance_diagonal_degree6=[show(row['C'][i][i]) for i in range(3)],
        independent_original_NS_derivatives=independent,
        complete_actual_symmetry_law_analytic='The original datum is invariant under all three physical affine reflections. The full NS equation, heat and projections commute with them; smooth uniqueness preserves these symmetries on EVERY available original prefix. Therefore actual fine covariance remains diagonal.',
        local_law='The averaged first return is negative for all finite ABC nonzero and nu>0, on one original short interval. Covariance and output-return terms each change sign across independent amplitude ratios.',
        scope='The family-local coefficients verify the complete observer identity. They do not pay later renewal or justify restarting geometry at seams.')


def actual_comparisons():
    rows=[]
    for N in (1,2,3,5,8):
        K=1
        w=add(*(c.cosine_vector((0,2*K+2*m+1,0),(1,0,0)) for m in range(1,N+1)))
        physical(w);rc.equal_vectors(w,incoming.fine(p.departure(w),K),
                    'RAV8: the concentration comparison is a genuine complete high solenoidal field')
        for name,signs,shifts in GROUP:rc.equal_vectors(w,physical_transform(w,signs,shifts),
                    'RAV8: the comparison obeys the coupled family physical symmetries')
        require(not any(rc.bilinear(w,w)) and not incoming.pressure(w),
                'RAV8: these shear comparisons are actual unforced heat flows with zero pressure')
        C=covariance(w);E=trace(C);F=j.fourth(w);M=Q(3,4)*F-second_stock(C)
        require(j.real(E)==Q(N,2) and j.real(F)>=Q(2*N**3+N,8),
                'RAV8: exact concentration counts retain the unbounded fourth-moment ratio')
        critical=F-Q(4,3)*M
        require(not(critical-E*E),'RAV8: critical pressure cancellation observes only energy squared')
        rows.append(dict(N=N,energy=str(j.real(E)),fourth=str(j.real(F)),
             critical_observer=str(j.real(critical)),ratio=str(j.real(F)/j.real(critical))))
    r=incoming.original_jets(incoming.old.original(1,1,1),Q(1,7))
    w=incoming.fine(r[3],1);left=complete_bill(w,1);right=complete_bill(scale(-1,w),1)
    require(all(not(left[key]-right[key]) for key in ('E','F','Mbar'))
            and not(left['P']+right['P']) and j.real(left['P'])<0,
            'RAV8: equal global phase and energy observations retain opposite physical pressure')
    return dict(concentration_flows=rows,
        uniform_ratio_law='For N high odd-frequency shear modes, F/E^2>=N+1/(2N). Each shear is an actual smooth global unforced heat solution in the same reflection symmetry class.',
        lost_coercivity='No positive uniform c has F-(4/3)Mbar>=cF; pressure cancellation removes the norm needed by the continuation consumer.',
        opposite_pressure_pair=dict(negative=str(j.real(left['P'])),positive=str(j.real(right['P'])),
            same_energy=str(j.real(left['E'])),same_fourth=str(j.real(left['F'])),
            same_averaged_contrast=str(j.real(left['Mbar']))),
        physical_scope='Comparison initial fields have actual smooth local unforced NS histories; shear comparisons are explicit global heat flows. They are not asserted as original-heat departures or later coupled-family seams.')


def main(args):
    incoming_row=inputs();observer=universal_observer();fixtures=complete_fixtures()
    print('Complete reflection observer, original covariance price and projected sources checked',flush=True)
    onset=original_coupled();comparisons=actual_comparisons()
    dependencies=dict(incoming_row['dependencies_sha256'])
    for name in ('physical_coarse_receiver_payment.py','physical_coarse_receiver_payment_results.json'):
        dependencies[name]=c.digest(ROOT/name)
    result=dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dict(sorted(dependencies.items())),analytic_observer_and_original_price=observer,
        complete_operator_fixtures=fixtures,actual_original_coupled_family=onset,
        actual_comparison_flows=comparisons,
        averaged_bill='Jbar=(1-3alpha/4)P(v)+3alpha L_out/4+alpha tr(C C_eta); all planar and coarse returns remain.',
        averaged_original_consumer_analytic=dict(
            translation_scope='Translate the complete previously derived physical consumer; all original norm prices and causal discounts are translation invariant. Average observers of the SAME actual history, not separate or reset histories.',
            retained_diffusion='Dbar=9D_r/256+25 average_h(D_even_h+D_odd_h)/256',
            original_bank='R_cov(0)=B_cov=2B0^4+32alpha^2 E0^3/nu^2; R_cov_prime=-b_cov, nonnegative before every original prefix',
            covariance_discount='chi_cov=exp[-(32/29)8nu t]; Omega=chi_cov omega',
            reserve='U=chi_cov average_h(W_R,h)+R_cov>=29Omega||r||4^4/32',
            all_prefix_balance='U_prime+Omega Dbar<=Omega[29P(v)/32+3L_out/32]',
            original_capital='B_C+R_P(0)+B_a+B_l+B_R+B_cov, each original bank assigned once',
            weight_lower_bound='Omega>=exp[-(32/29)(K_C+K_parent+K_R+8nu H)]',
            open_payment='ONE finite original allowance and theta<1 must pay EVERY prefix of 29P(v)/32+3L_out/32 against Dbar. No complete pressure history or family theorem is claimed.'),
        intrinsic_covariance_history_absorption_analytic=True,
        uniform_average_cancels_pressure_with_quartic_coercivity=False,
        complete_original_history_paid=False,complete_independent_family_paid=False,
        arbitrary_history_paid=False,whole_space_transfer_established=False,new_Lean_PDE_certificate=False)
    target=Path(__file__).with_name('physical_reflection_average_results.json')
    payload=json.dumps(result,indent=2)+chr(10)
    if args.write_results:target.write_text(payload)
    else:require(target.read_text()==payload,'RAV9: fresh complete physical reflection replay matches every receipt byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        independent_original_NS_derivatives=4,actual_original_covariance_diagonal_analytic=True,
        covariance_work_absorption_analytic=True,pressure_cancellation_loses_quartic_control=True,
        complete_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
