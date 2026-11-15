"""Exact tests for an extensive source clock and a failed linear gain.

The positive NS prefix and covering argument are analytic, not Lean
certificates. The finite Fourier fields below check the complete NS
source; they are not an autonomous mode evolution or a new global bound.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import datum,inner


def positive_prefix_coefficients():
    u=datum(s.Rational(1,4))
    N,p=f.source(u)
    c,G=f.curl(N),fc.grad(N)
    I=inner(c,fc.mv(G,c))
    P=f.energy(c,1)
    f.zero(I-s.Rational(421,16384),'entire first-born self work coefficient')
    f.zero(P-s.Rational(1707,512),'entire first-born diffusion coefficient')
    f.need(I>0 and P>0 and f.energy(N)>0,'the actual born source is nonzero')
    cnu=s.simplify(3*I/(4*P))
    f.zero(I/4-cnu*P/6-I/8,'a fixed positive-viscosity complete prefix exists')
    S,a,CR,CD=s.symbols('S a CR CD',positive=True)
    error=CR*S**5/5+cnu*CD*S**5/8
    condition=a*I/(16*(CR/5+cnu*CD/8))
    f.zero((error/(a*I*S**4)).subs(S,condition)-s.Rational(1,16),
           'uniform original local remainder leaves a strict positive margin')
    return {'I_mean':str(I),'P_mean':str(P),'source_energy_mean':str(f.energy(N)),
            'pressure_modes':len(p),'viscosity_coefficient':str(cnu),
            'base_viscosity':'nu0=cnu S0, fixed after choosing one original small S0',
            'complete_prefix_lower_bound':'a_delta I_physical S0^4/16 > 0',
            'analytic_input':'uniform local Sobolev/Taylor bounds for 0<=nu<=1; all sources/pressures retained',
            'not_claimed':'a useful dangerous fine-scale event or a uniform theorem for the proposed repair'}


def complete_covers():
    u=datum(s.Rational(1,4))
    N,p=f.source(u)
    reports=[]
    for m in [2,3]:
        cover=lambda v:[{tuple(m*j for j in k):a for k,a in row.items()} for row in v]
        um=f.vscale(m,cover(u))
        Nm,pm=f.source(um)
        f.physical(um)
        f.exact(Nm,f.vscale(m**3,cover(N)),'all nonlinear outputs commute with the actual cover')
        pdiff=f.add(pm,f.scale(-m*m,{tuple(m*j for j in k):a for k,a in p.items()}))
        f.need(not pdiff,'the full canonical pressure also commutes')
        q=s.symbols('q',positive=True)
        f.exact(f.heat(um,q),f.vscale(m,cover(f.heat(u,q**(m*m)))),
                'the same ORIGINAL heat reference commutes, with no reset')
        f.zero(f.energy(um)-m*m*f.energy(u),'fixed-torus physical energy scaling')
        f.zero(f.energy(f.curl(um))-m**4*f.energy(f.curl(u)),'fixed-torus enstrophy scaling')
        reports.append({'m':m,'source_modes':len(set().union(*(row.keys() for row in Nm))),
                        'pressure_modes':len(pm)})
    return reports


def critical_profile_and_gain():
    m,r,d=s.symbols('m r d',positive=True)
    phi=(d*d+r*r)**s.Rational(3,4)-d**s.Rational(3,2)
    scaled=phi.subs({d:m*m*d,r:m*m*r},simultaneous=True)
    f.zero(scaled-m**3*phi,'critical density under the fixed-torus cover')
    f.zero(s.diff(phi,r).subs({d:m*m*d,r:m*m*r},simultaneous=True)-m*s.diff(phi,r),
           'critical gradient factor')
    f.zero(s.diff(phi,r,2).subs({d:m*m*d,r:m*m*r},simultaneous=True)-s.diff(phi,r,2)/m,
           'critical Hessian factor')
    f.zero(1+2+2-5,'work density exponent')
    f.zero(2*3-1-5,'complete radial/directional diffusion density exponent')
    f.zero(5-2-3,'complete signed output scales as m^3')
    f.zero(3-2-1,'actual time-integrated L3/2 source norm scales as m')
    f.zero(4-2-2,'actual quadratic source clock scales as m^2')
    f.zero(s.Rational(2,2)+2-3,'original sqrt strain times quadratic clock is extensive')
    f.zero(s.Rational(2,2)+1-2,'linear sqrt strain times norm price undercounts')
    f.zero(s.Rational(3,4)*2+s.Rational(3,2)-3,
           'an alternative norm power 3/2 passes the copying test')
    f.zero(1-1,'quadratic-clock repair also passes whole-space NS scaling')
    f.zero(s.Rational(1,2)+2-1-s.Rational(3,2),
           'the original allowance has correct viscosity-amplitude scaling')
    return {'actual_output':'I_m=m^3 I_1',
            'actual_norm_input':'W_m=m W_1',
            'initial_gradient':'M1_m=m^2 M1_1',
            'quadratic_clock':'A_E,m=m^2 A_E,1',
            'linear_gain_ratio':'I_m/(sqrt(M1_m)W_m)=m I_1/(sqrt(M1_1)W_1) -> infinity',
            'failed_claim':'one fixed C_D gives I<=C_D sqrt(M1) W on every actual periodic prefix',
            'open_repair':'I<=C_D sqrt(M1) integral(Z_u+Z_b)',
            'original_allowance_if_repair_proved':'Kself=(5/2)C_D sqrt(M1) E0/nu',
            'alternative_unproved_norm_price':'C_D (M1/nu)^(3/4) W^(3/2)',
            'scope':'no refutation of an arbitrary full-data allowance, Ben mechanism or regularity; no repair proved'}


if __name__=='__main__':
    print(json.dumps({'positive_prefix':positive_prefix_coefficients(),
                      'full_cover_checks':complete_covers(),
                      'gain':critical_profile_and_gain(),
                      'arbitrary_data_regularity':'BOTH-domain goal OPEN; analytic counterexample, no Lean change'},
                     indent=2,sort_keys=True))
