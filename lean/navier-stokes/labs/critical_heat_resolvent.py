#!/usr/bin/env python3
"""Critical heat-resolvent identities and actual NS regeneration tests.

Finite Fourier coefficients, canonical pressure jets, homological identities
and radical inequalities are exact. Functional heat bounds, local actual NS
histories and continuation implications are analytic in README.md, not new
Lean certificates or a claim of unforced singularity.
"""
from collections import defaultdict
from fractions import Fraction as Q
import json
import sympy as s
from caloric_tangent_projection import normalize
from current_spectrum_renewal import enclosure, lap, moment, nonlinear, require, tangent, zero
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import coefficient, coefficient_inner, modes, sobolev_pair
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale

def radius(k):
    return sum(a*a for a in k)

def dot(v,w):
    return sum(a*b for a,b in zip(v,w))

def vector(field,k):
    return tuple(f.QQ_I.convert(row.get(k,0)) for row in field)

def grade(u,h=None):
    """Label current Fourier inputs by heat exponent and directional degree."""
    out={(k,radius(k),0):vector(u,k) for k in modes(u)}
    if h is not None:
        out.update({(k,radius(k),1):vector(h,k) for k in modes(h)})
    return out

def gnonlinear(U):
    """Full Leray source; generated modes carry the sum of both parent ages."""
    out={}
    for (p,ph,pd),b in U.items():
        for (q,qh,qd),c in U.items():
            if pd+qd>1:
                continue
            k=tuple(a+b for a,b in zip(p,q))
            kk=radius(k)
            if not kk:
                continue
            adv=dot(q,b)
            if not adv:
                continue
            div=dot(k,c)/kk
            term=tuple(-f.II*adv*(c[j]-k[j]*div) for j in range(3))
            key=(k,ph+qh,pd+qd)
            old=out.get(key,(0,0,0))
            out[key]=tuple(a+b for a,b in zip(old,term))
    return {key:value for key,value in out.items() if any(value)}

def collapse(U,degree):
    """Evaluate a graded field at zero heat lag and fixed directional degree."""
    out=[{}, {}, {}]
    for (k,heat,d),value in U.items():
        if d==degree:
            for j in range(3):
                out[j][k]=out[j].get(k,0)+value[j]
    return [{k:c for k,c in row.items() if c} for row in out]

def trires(A,B,C):
    """Integrate the full trilinear critical production on a common heat orbit.

    The inner denominator uses the three actual leg frequencies. The outer
    heat label, needed by C4, retains the original parent ages inside N.
    Directional degree one is exact differentiation, not a finite difference.
    """
    index=defaultdict(list)
    for (k,h,d),a in A.items():
        index[k].append((h,d,a))
    out=defaultdict(lambda:f.QQ_I.zero)
    for (p,ph,pd),b in B.items():
        for (q,qh,qd),c in C.items():
            if pd+qd>1:
                continue
            k=tuple(a+b for a,b in zip(p,q))
            kk=radius(k)
            if not kk:
                continue
            adv=dot(q,b)
            if not adv:
                continue
            div=dot(k,c)/kk
            projected=tuple(c[j]-k[j]*div for j in range(3))
            for ah,ad,a in index[tuple(-x for x in k)]:
                if ad+pd+qd>1:
                    continue
                coeff=-2*f.II*adv*dot(a,projected)/(kk+radius(p)+radius(q))
                out[(ah+ph+qh,ad+pd+qd,kk)]+=coeff
    result=defaultdict(lambda:s.Integer(0))
    for (heat,degree,kk),coeff in out.items():
        require(not coeff.y, 'a real physical scalar has no imaginary heat coefficient')
        result[(heat,degree)]+=s.Rational(coeff.x)*s.sqrt(kk)
    return {key:s.simplify(value) for key,value in result.items() if value!=0}

def sum_profiles(*profiles):
    out=defaultdict(lambda:s.Integer(0))
    for profile in profiles:
        for key,value in profile.items():
            out[key]+=value
    return {key:s.simplify(value) for key,value in out.items() if value!=0}

def primitives(u,h=None):
    """C3, Q4 and C4, with exact first variations in the supplied direction."""
    U=grade(u,h)
    N=gnonlinear(U)
    p3=trires(U,U,U)
    q4=sum_profiles(trires(N,U,U),trires(U,N,U),trires(U,U,N))
    C3=[s.simplify(sum(v for (heat,degree),v in p3.items() if degree==d)) for d in (0,1)]
    Q4=[s.simplify(sum(v for (heat,degree),v in q4.items() if degree==d)) for d in (0,1)]
    C4=[s.simplify(sum(v/heat for (heat,degree),v in q4.items() if degree==d)) for d in (0,1)]
    return C3,Q4,C4,q4

def nearly_parallel(n,eps):
    k,p,r=(n,1,0),(n,-1,0),(0,n,1)
    return normalize(add([harmonic(k),f.scale(-n,harmonic(k)),{}],
                         [{},{},harmonic(p)],
                         [f.scale(eps,harmonic(r)),{},{}]))

def physical_fixture(u,nu,label):
    N=nonlinear(u)
    jets,pressures=velocity_time_jets(u,Q(nu),2)
    a=jets[1]
    eqv(a,add(scale(nu,lap(u)),N),'full canonical physical tangent')
    eqv(jets[2],add(scale(nu,lap(a)),tangent(u,a)),
        'full actual second jet retains every generated parent and pressure derivative')
    require(s.Matrix(modes(u)).rank()==3 and not f.trace(f.jac(u)),
            'the physical initial datum has rank three and is solenoidal')
    graded_source=gnonlinear(grade(u,a))
    eqv(collapse(graded_source,0),N,
        'the graded operator retains every full physical nonlinear coefficient')
    eqv(collapse(graded_source,1),tangent(u,a),
        'the graded dual retains every full generated-parent derivative coefficient')
    C3,Q4,C4,profile=primitives(u,lap(u))
    P=2*sobolev_pair(u,N,1)
    zero(C3[1]+P,'complete heat homological identity')
    zero(C4[1]+Q4[0],'complete quartic heat homological identity')
    C3n,Q4n,C4n,pn=primitives(u,N)
    zero(C3n[1]-Q4[0],'complete generated-parent quartic derivative')
    C3a,Q4a,C4a,pa=primitives(u,a)
    zero(C3a[1]+nu*P-Q4[0],'actual full C3 evolution')
    zero(C4a[1]+nu*Q4[0]-C4n[1],'actual full C4 evolution')
    M,L=moment(u,1),moment(u,3)
    Erate=2*sobolev_pair(u,a,0)
    Mrate=2*sobolev_pair(u,a,1)
    zero(Erate+2*nu*moment(u,2),'the same actual unforced history loses kinetic energy')
    zero(Mrate-P+2*nu*L,'the actual critical production retains viscosity')
    # Evaluate both full correction functionals and their complete physical rates.
    J4=M+C3[0]/nu+C4[0]/(nu*nu)
    J4rate=Mrate+C3a[1]/nu+C4a[1]/(nu*nu)
    zero(J4rate+2*nu*L-C4n[1]/(nu*nu),'the full quartic-corrected invoice')
    return {
        'label':label,'nu':str(nu),'full_frequency_rank':3,
        'C3':str(C3[0]),'Q4':str(Q4[0]),'C4':str(C4[0]),'Q5':str(C4n[1]),
        'Q4_interval':[str(v) for v in enclosure(Q4[0])],
        'Q5_interval':[str(v) for v in enclosure(C4n[1])],
        'M':str(M),'L':str(L),'actual_Eprime':str(Erate),
        'actual_Mprime_interval':[str(v) for v in enclosure(Mrate)],
        'J4_interval':[str(v) for v in enclosure(J4)],
        'J4_strict_price_interval':[str(v) for v in enclosure(J4rate+nu*L)],
        'quartic_heat_profile':{str(h):str(v) for (h,d),v in profile.items() if d==0},
        'pressure_counts':[len(p) for p in pressures],
        'time_jet_modes':[len(modes(v)) for v in jets],
        'full_N_modes':len(modes(N)),
        'scope':'all full physical coefficients exact; strict comparisons extend to local actual histories analytically, with no future Fourier closure',
    }


def monochromatic_identity(u):
    radii={radius(k) for k in modes(u)}
    require(len(radii)==1,'one initial frequency sphere')
    K2=radii.pop()
    N=nonlinear(u)
    C3,Q4,C4,profile=primitives(u)
    formula=sum(2*(s.sqrt(radius(k))-s.sqrt(K2))/(radius(k)+2*K2)
                *s.Rational(coefficient_inner(coefficient(N,k),coefficient(N,k)))
                for k in modes(N))
    zero(C3[0],'the complete cubic heat forecast is initially null')
    zero(Q4[0]-formula,'all generated frequency contributions have their own heat denominator')
    zero(C4[0]-formula/(4*K2),'the full quartic source has the original four-leg heat rate')
    require(all(h==4*K2 for h,d in profile if d==0),
            'N(H_su) carries the heat ages of its two actual parents')
    parent_ages=gnonlinear(grade(u))
    heat_commutes=all(h==radius(k) for k,h,d in parent_ages)
    return {'initial_radius_squared':K2,'Q4':str(s.simplify(formula)),
            'C4':str(C4[0]),'source_heat_rate':4*K2,
            'initial_N_heat_commutes':heat_commutes,
            'formula':'Q4=2 sum_q (|q|-k)/( |q|^2+2k^2 ) |N_q(u)|^2; C4=Q4/(4k^2)',
            'scope':'a periodic monochromatic formula; no nonzero L2 whole-space monochromatic datum is asserted'}


def lowest_band_family():
    basis=[]
    for axis in range(3):
        k=tuple(int(i==axis) for i in range(3))
        for component in range(3):
            if component!=axis:
                for phase in ('sin','cos'):
                    u=[{}, {}, {}]
                    u[component]=harmonic(k,phase)
                    basis.append(normalize(u))
    for i,u in enumerate(basis):
        require(not modes(nonlinear(u)),('one transverse basis wave has no N',i))
        for j in range(i):
            require(all(radius(k)==2 for k in modes(nonlinear(add(u,basis[j])))),
                    ('all real lowest-band pair outputs retain the actual shell',i,j))
    return {'real_basis_dimension':len(basis),'all_quadratic_outputs_radius_squared':2,
            'uniform_law':'for every real solenoidal unit-band field, Q4=(sqrt(2)-1)||N(u)||2^2/2>=0, strictly if N!=0',
            'meaning':'null cubic heat forecast can reactivate at first order on actual unforced histories; this is not an arbitrary-time recurrence theorem'}


def scalar_storage_audit():
    M,nu=s.symbols('M nu',positive=True)
    C,L,P,Q4=s.symbols('C L P Q4',real=True)
    J=M+C/nu+C*C/(nu*nu*M)
    zero(J-3*M/4-(C+nu*M/2)**2/(nu*nu*M),
         'a square completion gives a genuinely nonnegative critical stock')
    rate=s.diff(J,M)*(P-2*nu*L)+s.diff(J,C)*(-nu*P+Q4)
    x=C/(nu*M)
    zero(rate+2*nu*L+x*(x+2)*P-2*nu*x*x*L-(1+2*x)*Q4/nu,
         'the coercive square completion keeps its entire production defect')
    zero(rate.subs(C,0)+nu*L-Q4/nu+nu*L,
         'at null cubic forecast the quartic bill still survives')
    cpos=3*(s.sqrt(2)-1)/8
    require(enclosure(4**4*cpos-4**2*s.Rational(3,2))[0]>0,
            'at A=4nu the positive critical stock requires a nonzero history allowance')
    negative=normalize(nearly_parallel(4,Q(1,16)))
    _,q4,c4,_=primitives(negative)
    require(enclosure(q4[0])[1]<-s.Rational(1,4),'the full3D quartic return can be negative')
    require(enclosure(moment(negative,1))[1]<38,'fixed original critical mass certificate')
    require(128**2>s.Integer(38)*272,'at A=128nu the proposed quartic stock is negative')
    return {'positive_square_stock':'J_square=M+C3/nu+C3^2/(nu^2 M)>=3M/4',
            'complete_square_bill':'J_squareprime+2nuL=-x(x+2)P+2nu x^2L+(1+2x)Q4/nu, x=C3/(nuM)',
            'positive_actual_counter':'unit cyclic datum A=4nu has C3=0 and J_squareprime+nuL=Q4/nu-nuL>0, Eprime<0',
            'failed_quartic_stock':'J4=M+C3/nu+C4/nu^2 is negative on the rank3 nearly-parallel datum at A=128nu',
            'not_refuted':'an original-data allowance, a coercive nonpolynomial correction, the existing weighted J_plus/F_fine or unforced regularity'}


def original_heat_bounds():
    t,k=s.symbols('t k',positive=True)
    first=s.integrate(t**(-s.Rational(1,2))*k*k*s.exp(-2*k*k*t),(t,0,s.oo))
    second=s.integrate(t**s.Rational(1,2)*k**4*s.exp(-2*k*k*t),(t,0,s.oo))
    zero(first-s.sqrt(s.pi/2)*k,'the first exact homogeneous heat moment')
    zero(second-s.sqrt(s.pi)/(4*s.sqrt(2))*k,'the second exact homogeneous heat moment')
    zero((first/k)*(second/k)-s.pi/8,'the joint heat Cauchy constant')
    M,nu,a,b=s.symbols('M nu a b',positive=True)
    lower=M-a*M**s.Rational(3,2)/nu+a*a*M*M/(nu*nu)
    zero(lower-3*M/4-M*(a*s.sqrt(M)/nu-s.Rational(1,2))**2,
         'fixed domain constants complete the signed quartic stock to a coercive one')
    C3,C4,P,L,Q5,D=s.symbols('C3 C4 P L Q5 D',real=True)
    J=M+C3/nu+C4/(nu*nu)+D*M*M/(nu*nu)
    Jrate=(1+2*D*M/(nu*nu))*(P-2*nu*L)+(-nu*P+s.Symbol('Q4'))/nu+(-nu*s.Symbol('Q4')+Q5)/(nu*nu)
    invoice=(Q5+2*D*M*P)/(nu*nu)-nu*L-4*D*M*L/nu
    zero(Jrate+nu*L-invoice,'the repaired reserve retains the complete joint quintic bill')
    E,kappa,Z=s.symbols('E kappa Z',real=True)
    weight=s.exp(kappa*E/(2*nu))
    zero(s.diff(weight,E)*(-2*nu*Z)*J+weight*(Jrate+nu*L)
         -weight*(invoice-kappa*Z*J),'the original energy discount keeps the complete bill')
    return {'finite_cubic':'|C3(u)|<=a M^(3/2),a=2S^(3/2)/3; |DC3(u)[h]|<=9S^(3/2) M ||Lambda^.5h||2',
            'physical_product':'||Lambda^.5N(u)||2<=C_N sqrt(Z D2),D2=||Lambda^2u||2^2; C_N is one fixed domain fractional-product constant',
            'exact_heat_price':'integral sqrt(Z_s D2_s)ds<=sqrt(pi/8) M, by the two exact spectral integrals and Cauchy-Schwarz',
            'finite_quartic':'integral |Q4(H_su)|ds<=b M^2,b=9S^(3/2) C_N sqrt(pi/8); hence |C4|<=b M^2 on both domains',
            'coercive_repair':'Dstar=a^2+b,J_NF=M+C3/nu+C4/nu^2+Dstar M^2/nu^2>=3M/4',
            'finite_original_stock':'J_NF0<=M0+a M0^(3/2)/nu+(a^2+2b)M0^2/nu^2',
            'complete_joint_bill':'J_NFprime+nuL=(Q5+2Dstar MP)/nu^2-nuL-4Dstar ML/nu; original energy weighting adds -kappa0 Z J_NF',
            'price_counter':'the epsilon3 actual fixture has Mprime>0 and Q5/nu^2-nuL>0, so the full unweighted invoice is positive for EVERY Dstar>=0',
            'consumer':'one finite ORIGINAL every-prefix payment B_NF0 gives M+nu integral L<=4*(J_NF0+B_NF0)/3; with original weight replace J_NF0 by its weighted value; then the same analytic495 and certified H1 consumers',
            'unpaid':'the complete signed ORIGINAL-DATA history payment remains OPEN; a positive burst refutes zero allowance only, and is permitted by a full-datum allowance',
            'scope':'exact heat/scalar coefficients; the function-space bounds, differentiation and continuation applications are analytic, not new Lean proofs'}


def phase_return_family():
    U=normalize(seed(Q(1)))
    N=nonlinear(U)
    values={}
    reports=[]
    for eps in (Q(0),Q(1,2),Q(-1,2),Q(1),Q(2),Q(3)):
        u=normalize(add(U,scale(eps,N)))
        C3,Q4,C4,_=primitives(u,nonlinear(u))
        values[eps]=(C3[0],Q4[0],C4[0],C4[1])
        reports.append({'epsilon':str(eps),'C3':str(C3[0]),'Q4':str(Q4[0]),
                        'C4':str(C4[0]),'Q5':str(C4[1])})
    c1=(166-177*s.sqrt(2)+11*s.sqrt(5))/512
    c3=(-1073-335*s.sqrt(5)+400*s.sqrt(6)+1008*s.sqrt(2))/19200
    for eps,vals in values.items():
        e=s.Rational(eps)
        zero(vals[3]-c1*e-c3*e**3,'the complete quintic phase polynomial')
        zero(vals[0]-e*3*(s.sqrt(2)-1)/8,'the full cubic correlation retains the planted parent phase')
    require(enclosure(c1)[1]<-s.Rational(1,10),'the first actual return depletes the next cost')
    require(enclosure(values[Q(1,2)][3])[1]<0
            and enclosure(values[Q(3)][3])[0]>0,
            'the same positive parent direction admits both signs of next production')
    for j in (1,2):
        zero(values[Q(1,2)][j]-values[Q(-1,2)][j],
             'same quadratic and quartic geometry does not decide the next shared phase')
    for sign in (-1,1):
        e=Q(sign,2)
        u=normalize(add(U,scale(e,N)))
        w=normalize(add(U,scale(-e,N)))
        zero(moment(u,0)-moment(w,0),'opposite planted phases have equal initial kinetic energy')
        zero(moment(u,1)-moment(w,1),'opposite planted phases have equal critical mass')
    return {'members':reports,'Q5_polynomial':'c1 epsilon+c3 epsilon^3',
            'c1':str(c1),'c3':str(c3),'c1_interval':[str(v) for v in enclosure(c1)],
            'uniformity':'Q5 is a homogeneous quintic; translation by(pi,pi,pi) gives odd dependence on epsilon. Values1,2,3 determine all three possible odd coefficients; half and negative-half values check the identity independently',
            'actual_seed_return':'for u0=A seed, Q5(u(t))=A^6 c1 t+o(t), c1<0, and C4(u(t))-C4(H_(nu t)u0)=A^6 c1 t^2/2+o(t^2)<0',
            'positive_return':'epsilon3 gives Q5>0; at A=32nu actual critical mass and J4 strict invoice both grow while kinetic energy falls',
            'scope':'the epsilon curve is a family of initial data, NOT one asserted NS orbit. Each member starts an actual local solution; later shape changes and all pressures remain'}


def dilation_check():
    U=normalize(seed(Q(1)))
    u=normalize(add(U,scale(Q(1,2),nonlinear(U))))
    N=nonlinear(u)
    C3,Q4,C4,_=primitives(u,N)
    def dilate(v,power):
        return [{tuple(2*a for a in k):2**power*c for k,c in row.items()} for row in v]
    w=dilate(u,1)
    Nw=nonlinear(w)
    eqv(Nw,dilate(N,3),'fixed-period doubling retains the complete physical NS nonlinearity')
    eqv(add(lap(w),Nw),dilate(add(lap(u),N),3),
        'the doubled field still has the actual unforced tangent')
    D3,DQ,D4,_=primitives(w,Nw)
    for left,right,label in [(D3[0],8*C3[0],'C3'),(D4[0],8*C4[0],'C4'),
                             (DQ[0],32*Q4[0],'Q4'),(D4[1],32*C4[1],'Q5')]:
        zero(left-right,('the full normal-form observation commutes with physical doubling',label))
    return {'operation':'u_lambda=lambda u(lambda x,lambda^2t),lambda2 on the fixed normalized torus',
            'stocks':'M,C3,C4 all scale lambda^3; Q4,Q5 and L scale lambda^5',
            'screen':'this still contains full periodic NS, not a strict reduction; the cancellation identities also apply to other regular quadratic energy-conserving nonlinearities, so no Tao averaged-model exclusion is proved'}

if __name__=='__main__':
    U=normalize(seed(Q(1)))
    physical=[physical_fixture(scale(4,U),Q(1),'null-forecast positive quartic activation'),
              physical_fixture(scale(128,nearly_parallel(4,Q(1,16))),Q(1),'negative quartic stock at finite amplitude'),
              physical_fixture(scale(32,normalize(add(U,scale(Q(1,2),nonlinear(U))))),Q(1),'growing critical mass and depleting next return'),
              physical_fixture(scale(32,normalize(add(U,scale(3,nonlinear(U))))),Q(1),'growing critical mass and positive next return')]
    require(Q(physical[1]['J4_interval'][1])<0,'the actual quartic stock is negative')
    require(all(Q(fix['actual_Mprime_interval'][0])>0 for fix in physical[2:]),
            'both interacting-parent tests have actual positive critical growth')
    require(Q(physical[3]['J4_interval'][0])>0
            and Q(physical[3]['J4_strict_price_interval'][0])>0,
            'a positive quartic stock still has positive genuine full production')
    print(json.dumps({'actual_histories':physical,'lowest_band_family':lowest_band_family(),
                      'monochromatic_returns':[monochromatic_identity(U),
                                               monochromatic_identity(nearly_parallel(4,Q(1,16)))],
                      'coercivity_and_price':scalar_storage_audit(),
                      'finite_original_resources':original_heat_bounds(),
                      'changing_parent_phase':phase_return_family(),'actual_dilation':dilation_check(),
                      'status':'exact full physical checks passed; analytic finite coercive reserve and initial return depletion; stated raw cubic/quartic stocks or zero-payment claims fail; complete arbitrary-data joint history payment OPEN'},
                     indent=2,sort_keys=True))
