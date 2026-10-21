#!/usr/bin/env python3
"""Exact heat-age defects of the curl/strain cancellation.

The raw identity is already Lean-certified. Unequal-age flux, its actual
local NS production and whole-space localization are analytic in README.md.
The remaining original-data history payment is open.
"""
from fractions import Fraction as Q
import json
import sympy as s

from caloric_tangent_projection import normalize
from current_spectrum_renewal import lap, moment, nonlinear, require, tangent, zero
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import coefficient, coefficient_inner, modes
from solenoidal_geometric_cost import add, cross, eqv, f, harmonic, pm, scale

q=s.symbols('q',positive=True)


def radius(k):
    return sum(a*a for a in k)


def shells(u):
    return {r:[{k:c for k,c in row.items() if radius(k)==r} for row in u]
            for r in sorted({radius(k) for k in modes(u)})}


def pairing(V,a,b):
    return sum(s.Rational(pm.mean(f.dot(a,f.matvec(f.jac(scale(-1,lap(v))),b))))*q**r
               for r,v in shells(V).items())


def profile(u):
    w=f.curl(u)
    return s.expand(pairing(u,w,w))


def variation(u,h):
    w,wh=f.curl(u),f.curl(h)
    return s.expand(pairing(h,w,w)+pairing(u,wh,w)+pairing(u,w,wh))


def second_variation(u,h):
    w,wh=f.curl(u),f.curl(h)
    return 2*(pairing(h,wh,w)+pairing(h,w,wh)+pairing(u,wh,wh))


def common_heat(u):
    pieces=shells(u)
    return s.expand(sum(pairing(va,f.curl(vb),f.curl(vc))*q**(bv+cv)
        for av,va in pieces.items() for bv,vb in pieces.items() for cv,vc in pieces.items()))


def phase(c,k=3,l=4):
    return normalize([harmonic((0,0,1),'cos'),
                      f.add(harmonic((k,0,0)),harmonic((0,0,1))),
                      f.add(harmonic((0,l,0),'cos'),f.scale(c,harmonic((k,l,0),'cos')))])


def complete_physical_record(u,label):
    N=nonlinear(u)
    require(not pm.divergence(u) and not pm.divergence(N),
            'the full actual datum and projected source are incompressible')
    jets,pressure=velocity_time_jets(u,Q(1),2)
    eqv(jets[1],add(lap(u),N),'full positive-viscosity momentum retains canonical pressure')
    eqv(jets[2],add(lap(jets[1]),tangent(u,jets[1])),
        'all generated parents and the changing pressure remain in the second jet')
    require(s.Matrix(modes(u)).rank()==3,'the actual datum depends on three independent directions')
    I,Iheat,IN=profile(u),variation(u,lap(u)),variation(u,N)
    w=f.curl(u)
    G=s.expand(sum(pairing(u,[f.diff(row,j) for row in w],
                          [f.diff(row,j) for row in w]) for j in range(3)))
    zero(Iheat+2*q*s.diff(I,q)+2*G,'the complete physical heat-age commutator')
    cross_profile=sum(s.Rational(pm.mean(f.dot(scale(-1,lap(v)),
        cross(w,scale(-1,lap(u))))))*q**r for r,v in shells(u).items())
    zero(I-cross_profile,'independent curl/Lamb-vector pairing of the full field')
    zero(common_heat(u),'all three common heat ages retain the already known cancellation')
    zero(I.subs(q,1),'the original unweighted curl/strain identity is unchanged')
    zero(variation(u,jets[1])-Iheat-IN,'full actual first derivative at every heat age')
    zero(IN.subs(q,1),'the raw cancellation also retains every nonlinear changing-parent term')
    zero(2*s.Rational(pm.mean(f.dot(u,jets[1])))+2*moment(u,2),
         'the same actual positive-viscosity history loses kinetic energy')
    stretching=s.Rational(pm.mean(f.dot(w,f.matvec(f.jac(u),w))))
    age_integral=sum(c/power[0] for power,c in s.Poly(I,q).terms() if power[0])
    zero(age_integral-stretching,'the entire signed age integral reconstructs actual vortex stretching')
    record={'label':label,'profile':str(I),'heat_variation':str(Iheat),
            'nonlinear_variation':str(IN),'gradient_diffusion_pairing':str(G),
            'profile_at_half':str(I.subs(q,s.Rational(1,2))),
            'nonlinear_at_half':str(IN.subs(q,s.Rational(1,2))),
            'age_integral_and_actual_stretching':str(stretching),
            'pressure_modes':[len(p) for p in pressure],
            'velocity_time_jet_modes':[len(modes(v)) for v in jets],
            'full_N_modes':len(modes(N))}
    return record,(I,Iheat,IN,second_variation(u,jets[1])+variation(u,jets[2]))


def actual_phase_test():
    minus,plus=phase(-1),phase(1)
    require(modes(minus)==modes(plus),'the two full phases have identical wavevectors')
    for k in modes(minus):
        require(coefficient_inner(coefficient(minus,k),coefficient(minus,k))
                ==coefficient_inner(coefficient(plus,k),coefficient(plus,k)),
                'every original modal energy agrees; only the shared phase differs')
    out=[]
    for sign,u in [(-1,minus),(1,plus)]:
        row,(I,Iheat,IN,Isecond)=complete_physical_record(u,'phase'+str(sign))
        expected=9*sign*(25*q**25-16*q**16-9*q**9)
        zero(I-expected,'the full unequal-age production has its exact cubic phase law')
        positive=81*q**9*(1-q**16)+144*q**16*(1-q**9)
        zero(-sign*I-positive,'the two positive factors certify the sign for every 0<q<1')
        zero(Iheat+50*I,'all three physical viscous legs are retained')
        quotient=s.Poly(s.cancel(IN/(q*(1-q))),q)
        require(all(c>=0 for c in quotient.all_coeffs()) and quotient.TC()>0,
                'the entire nonlinear return is positive at every positive heat age')
        require(row['pressure_modes']==[8,40] and row['velocity_time_jet_modes']==[8,24,60],
                'all canonical pressure and later generated modes are retained')
        if sign==-1:
            half=s.Rational(1,2)
            require((64*IN-50*I).subs(q,half)>0,'actual heat-defect growth at A64nu retains viscosity')
            zero(moment(u,2)-26,'original full gradient energy')
            zero(moment(u,4)-482,'original full viscous enstrophy cost')
            require(18*64-2*482>0,'the same actual finite-amplitude history has growing enstrophy')
        out.append(row)
    return {'members':out,'strict_sign':'phase-1 positive and phase+1 negative at every heat age s>0 initially',
            'actual_growth':'at A64nu phase-1 and s=log2,the filtered term and physical enstrophy both grow while kinetic energy decreases',
            'scope':'exact full coefficients; actual short intervals follow analytically, not a frozen-mode evolution'}


def actual_birth_from_zero():
    u=normalize(seed(Q(1)))
    row,(I,Iheat,IN,Isecond)=complete_physical_record(u,'cyclic')
    zero(I,'the entire initial unequal-age curve is zero')
    zero(Iheat,'ordinary viscosity does not create this initial curve')
    zero(IN-s.Rational(3,2)*q*(1-q),'the full actual nonlinear history creates a positive mixed-age curve')
    zero(Isecond.subs(q,s.Rational(1,2))+3,'independent second NS jet retains the later changes')
    require(row['pressure_modes']==[0,8] and row['velocity_time_jet_modes']==[6,18,30],
            'the generated pressure and all actual outputs remain')
    C,nu=s.symbols('Cscale nu',positive=True)
    K=s.Integer(2)**36
    amplitude_squared=C*nu**2/(3*K)
    threshold=K*(s.Rational(3,2)*amplitude_squared)/(C*nu**2)
    zero(threshold-s.Rational(1,2),'the same original coefficient puts the actual birth in the unpaid fine regime')
    zero(moment(u,4)/moment(u,3)-1,'the full current frequency ratio starts strictly above that threshold')
    return {'full_record':row,
            'actual_first_derivative':'d_t I_s(AU)|t0=(3/2)A^4 exp(-s)[1-exp(-s)]>0 for all s>0,every A>0,nu>0',
            'actual_fine_regime':'A^2=Cscale nu^2/(3*2^36) gives original rho0=1/2 and actual rho(0)=1; continuity keeps the positive-birth interval inside rho>rho0',
            'scope':'for each fixed positive age,an actual forward local NS history starts with I_s=0 and then has I_s>0; no backward solution or uniform all-age time is asserted'}


def radial_transfer_and_pair_flux():
    fixtures=[]
    for k,l in ((1,1),(1,2),(2,1),(2,3),(3,4)):
        I=profile(phase(1,k,l));r=k*k+l*l
        zero(I-s.Rational(l*k*k,4)*(r*q**r-k*k*q**(k*k)-l*l*q**(l*l)),
             'the complete orthogonal-triad family has the Pythagorean multiplier defect')
        fixtures.append([k,l])
    a0,a1,w0,w1=[s.Matrix(s.symbols(name+'0:3')) for name in ('a','b','v','w')]
    zero(a1.dot(w0.cross(a0))+a0.dot(w1.cross(a1))-(w0-w1).dot(a0.cross(a1)),
         'the symmetric heat-pair formula retains its signed triple product')
    return {'exact_fixtures':fixtures,
            'uniform_triad_law':'(l*k^2/4)abc[m(k^2+l^2)-m(k^2)-m(l^2)]',
            'radial_classification':'on R3,a smooth real radial multiplier preserving the null identity for EVERY solenoidal Schwartz field must have m(r)=c*r; necessity by localized triads and continuous additivity,sufficiency by Miller',
            'heat_failure':'m(r)=r exp(-s*r) is strictly subadditive for s>0,so it cannot preserve the raw cancellation on one leg',
            'signed_pair_flux':'I_s=(1/2)double_integral K_s(x-y)[omega(x)-omega(y)].[A(x)cross A(y)], A=curl omega',
            'scope':'finite coefficients and vector identity exact; continuum kernel formula,classification and whole-space forward-local realization are analytic'}


def full_equation_filter():
    u=phase(-1)
    def dilate(v,power):
        return [{tuple(2*a for a in k):2**power*c for k,c in row.items()} for row in v]
    doubled=dilate(u,1)
    eqv(nonlinear(doubled),dilate(nonlinear(u),3),
        'physical doubling retains the complete unforced NS nonlinearity')
    zero(profile(doubled)-256*profile(u).subs(q,q**4),
         'the fixed-torus geometric heat profile retains the exact NS spatial/time scaling')
    return {'doubling':'I_s(2u(2x))=256 I_(4s)(u); integral_0^delta scales64 with upper age4delta',
            'screen':'the fine heat history still contains full NS under dilation; this decomposition is not a strict reduction',
            'averaged_model':'the raw curl identity is kinematic and alone does not exclude Tao averaged dynamics; an altered source adds DI_s[tildeN-N] to the displayed actual NS evolution'}


def main():
    print(json.dumps({'phase_test':actual_phase_test(),'actual_birth':actual_birth_from_zero(),
                      'joint_flux':radial_transfer_and_pair_flux(),
                      'full_equation_filter':full_equation_filter(),
                      'physical_evolution':'(partial_t-2nu partial_s)I_s=DI_s[N(u)]-2nu integral H_s(-Delta S):sum_j partial_jomega tensor partial_jomega',
                      'status':'unequal-age zero/nonpositive curl-strain transfer refuted on actual unforced NS histories; raw certified identity unchanged; full original-data signed payment and global goal OPEN'},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
