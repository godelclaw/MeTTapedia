"""Exact null-symbol, shared-mask, heat-exponent and energy-bank checks.

The angular partition, kernel envelopes and all-prefix PDE payment are
analytic arguments. These checks do not certify them in Lean or pay the
complete remaining nonlinear history.
"""
import json
import sympy as s

import mixed_parent_action as f


def null_symbol():
    theta,pn,qn=s.symbols('theta pn qn',positive=True)
    p1,p2,q1,q2,a1,a2=s.symbols('p1 p2 q1 q2 a1 a2',real=True)
    p=s.Matrix([pn,theta*p1,theta*p2])
    q=s.Matrix([qn,theta*q1,theta*q2])
    a=s.Matrix([-theta*(p1*a1+p2*a2)/pn,a1,a2])
    f.zero(p.dot(a),'the actual input polarization is solenoidal')
    expected=theta*((q1-qn*p1/pn)*a1+(q2-qn*p2/pn)*a2)
    f.zero(s.expand(q.dot(a)-expected),'the complete NS symbol has one angular null factor')
    f.zero(s.expand(p.dot(p)*q.dot(q)-p.dot(q)**2-p.cross(q).dot(p.cross(q))),
           'the null factor is the true transverse angle, not an averaged polarization')
    return {'actual_factor':'q.a=theta[(qperp-qparallel*pperp/pparallel).aperp]',
            'curl_source_order':'theta*N²',
            'exactly_collinear_NS_source':'zero'}


def paired_source(u,weight):
    modes=set().union(*u)
    B=[{}, {}, {}]
    for p in modes:
        ap=[u[j].get(p,0) for j in range(3)]
        for q in modes:
            w=weight(p,q)
            if w==0:continue
            bp=[u[j].get(q,0) for j in range(3)]
            adv=s.I*sum(q[j]*ap[j] for j in range(3))
            k=tuple(p[j]+q[j] for j in range(3))
            for i in range(3):B[i]=f.add(B[i],{k:w*adv*bp[i]})
    D=f.div(B)
    pressure={k:s.simplify(a/sum(j*j for j in k)) for k,a in D.items() if any(k)}
    N=f.vscale(-1,f.vadd(B,[f.dx(pressure,j) for j in range(3)]))
    f.exact(f.curl(N),f.vscale(-1,f.curl(B)),'the complete pair pressure is removed only by curl')
    f.need(not f.div(N),'the projected pair source remains solenoidal')
    return N,pressure


def coupled_integer_family():
    rows=[]
    for j in [3,10,20]:
        M=2**j;N=M**7;theta=s.Rational(1,M**6)
        p=(N,0,0);q=(N,1,0);r=(0,N,1)
        u=f.vadd(f.harmonic(p,(0,1,0)),f.harmonic(q,(0,0,1),True),
                 f.harmonic(r,(1,0,0),True))
        phases={p:s.Rational(3,5)+4*s.I/5,q:s.Rational(5,13)-12*s.I/13,
                r:s.Rational(8,17)+15*s.I/17}
        phases.update({tuple(-a for a in k):s.conjugate(v) for k,v in list(phases.items())})
        u=[f.clean({k:s.expand(a*phases[k]) for k,a in field.items()}) for field in u]
        f.physical(u);full,pressure=f.source(u)
        energy=sum(f.times(a,a).get((0,0,0),0) for a in u)
        omega=f.curl(u)
        enstrophy=sum(f.times(a,a).get((0,0,0),0) for a in omega)
        f.zero(energy-s.Rational(3,2),'all shared phases retain the same actual kinetic energy')
        f.zero(enstrophy-s.Rational(3*N*N+2,2),'the full actual curl retains every parent scale')
        f.need(bool(pressure),'the fully coupled physical fixture retains canonical pressure')
        opposite=lambda k:tuple(-a for a in k)
        selected={(p,q),(q,p),(opposite(p),opposite(q)),(opposite(q),opposite(p))}
        mask=lambda a,b:s.Integer((a,b) in selected)
        parallel,pp=paired_source(u,mask)
        rest,pr=paired_source(u,lambda a,b:1-mask(a,b))
        f.exact(full,f.vadd(parallel,rest),'all actual shared source outputs reconstruct with the complement')
        f.need(not f.add(pressure,f.scale(-1,f.add(pp,pr))),
               'the physical pressure is the sum of both exact source pressures')
        kplus=(2*N,1,0);kslow=(0,1,0)
        f.need(any(kplus in a for a in parallel),'the paid same-direction family has a genuine high output')
        f.need(any(kslow in a for a in rest),'the opposite-direction low return remains in the complement')
        f.need(all(kslow not in a for a in parallel),'no antiparallel output is silently counted as paid')
        # Shared cap weights: two nearby unit vectors with O(1/M) separation.
        cs=s.Rational(M*M-1,M*M+1);sn=s.Rational(2*M,M*M+1)
        xp=[s.Rational(3,5),s.Rational(4,5)]
        xq=[(3*cs-4*sn)/5,(3*sn+4*cs)/5]
        overlap=sum(a*b for a,b in zip(xp,xq))
        f.zero(sum(a*a for a in xp)-1,'first cap partition has unit square sum')
        f.zero(sum(a*a for a in xq)-1,'second cap partition has unit square sum')
        f.zero(overlap-cs,'joint overlap must be retained despite both marginal normalizations')
        beta=[a*b/overlap for a,b in zip(xp,xq)]
        f.need(all(a>0 for a in beta),'both normalized joint cap choices are positive')
        f.zero(sum(beta)-1,'the normalized pair partition covers the exact selected pair')
        assembled=f.vadd(*(f.vscale(a,parallel) for a in beta))
        f.exact(assembled,parallel,'joint cap choices reconstruct the genuine source')
        f.need(overlap!=1,'independent marginal normalization would miss part of this source')
        f.zero(N*theta-M,'the transverse Fourier width grows without lattice collapse')
        f.need(N**24>2**26,'at rho=N^-2 both inputs exceed the actual growing input bound with k0=2')
        f.need((4*N*N)**13>5**13*N**5,'the selected output exceeds the growing output transition')
        rows.append({'N':str(N),'transverse_width':M,'angle_over_aperture_upper_bound':'1/'+str(M),
                     'normalized_energy':str(energy),
                     'physical_pressure_modes':len(pressure),'parallel_curl_modes':len(set().union(*f.curl(parallel))),
                     'residual_curl_modes':len(set().union(*f.curl(rest))),
                     'joint_overlap':str(overlap),'normalized_cap_weights':list(map(str,beta))})
    return {'family':rows,
            'unbounded_admissibility':'angle/aperture<=1/M ->0, so every fixed small pair cutoff accepts it eventually',
            'classification':'exact actual NS spatial sources, not a claimed activated-record history'}


def anisotropic_and_heat_powers():
    N,theta,e,Z,rho,z,h=s.symbols('N theta e Z rho z h',positive=True)
    volume=N**3*theta**2
    f.zero(s.powsimp((N*theta)**2*N-volume,force=True),'the anisotropic Fourier volume is exact')
    phi2=theta**2*N**s.Rational(7,2)*e*h
    phi4sq=theta**5*N**s.Rational(17,2)*e**2*h**2
    phigrad=theta**5*N**s.Rational(19,2)*e**2*h**2
    G=N*phi2
    A=s.sqrt(Z)/rho*phi4sq+2*s.sqrt(Z/rho)*phigrad
    K=4*s.sqrt(Z/rho)*G+150*(s.sqrt(Z)/rho*phi2+s.sqrt(Z)*N*N*phi2)
    Ap=s.sqrt(Z)*theta**5*e**2*h**2*N**s.Rational(21,2)*(1/z+2/s.sqrt(z))
    Kp=s.sqrt(Z)*theta**2*e*h*N**s.Rational(11,2)*(4/s.sqrt(z)+150/z+150)
    f.zero(s.expand(A.subs(rho,z/N**2)-Ap),'complete positive-score power after the heat change of variables')
    f.zero(s.expand(K.subs(rho,z/N**2)-Kp),'all integrated-by-parts terms have the stated common scale')
    gradient=(Z/rho)**s.Rational(1,6)*G
    f.zero(s.powsimp(gradient.subs(rho,z/N**2)/N**2,force=True)
           -theta**2*Z**s.Rational(1,6)*e*h*N**s.Rational(17,6)*z**(-s.Rational(1,6)),
           'gradient heat integral leaves exponent17/6')
    value=s.powsimp((Ap*Kp)**s.Rational(1,3)/N**2,force=True)
    vp=theta**s.Rational(7,3)*Z**s.Rational(1,3)*e*h*N**s.Rational(10,3)
    f.zero(s.powsimp(value/vp,force=True)
           -((1/z+2/s.sqrt(z))*(4/s.sqrt(z)+150/z+150))**s.Rational(1,3),
           'value heat integral retains the full angular7/3 gain')
    sig=s.Rational(6,7);mg=s.Rational(17,6)-2*sig;mv=s.Rational(10,3)-s.Rational(7,3)*sig
    rg=1-mg/2;qg=s.Rational(1,6)+mg/2;rv=1-mv/2;qv=s.Rational(1,3)+mv/2
    for a,b in [(mg,s.Rational(47,42)),(mv,s.Rational(4,3)),(rg,s.Rational(37,84)),
                (qg,s.Rational(61,84)),(rv,s.Rational(1,3)),(qv,s.Integer(1))]:
        f.zero(a-b,'all dyadic moments and physical energy powers are exact')
    f.need(0<mg<2 and 0<mv<2 and 0<qg<1,'both moments lie in the actual energy/enstrophy range')
    no_null_value_threshold=s.Rational(3,2)
    sigma=s.symbols('sigma',real=True)
    physical_value=s.Rational(1,3)+(s.Rational(10,3)-s.Rational(7,3)*sigma)/2
    physical_gradient=s.Rational(1,6)+(s.Rational(17,6)-2*sigma)/2
    no_null_value=s.Rational(1,3)+(s.Rational(10,3)-s.Rational(4,3)*sigma)/2
    f.zero(physical_value.subs(sigma,sig)-1,'the value term fixes the paid aperture boundary')
    f.zero(physical_gradient.subs(sigma,s.Rational(7,12))-1,'the gradient term has its distinct weaker boundary')
    f.zero(no_null_value.subs(sigma,no_null_value_threshold)-1,
           'without incompressibility the same cap-volume majorant stops at sigma3/2')
    f.need(no_null_value_threshold>1 and sig<1,
           'the genuine null factor makes the paid aperture compatible with growing transverse width')
    return {'phi_L2':'theta² N^(7/2)e exp(-c rhoN²)',
            'phi_L4_squared':'theta^5 N^(17/2)e² exp(-2c rhoN²)',
            'band_heat_price':'e[theta² Z^(1/6)N^(17/6)+b^(-1/3)theta^(7/3)Z^(1/3)N^(10/3)]/nu',
            'aperture_exponent':str(sig),'gradient_moment':str(mg),'value_moment':str(mv),
            'physical_price':'Cg E^(37/84)Z^(61/84)/nu+Cv E^(1/3)Z/(nu b^(1/3))',
            'heat_integrability':'z^(-1/6) and z^(-2/3) at zero; exponential at infinity',
            'without_null_factor_value_aperture_requirement':'sigma>=3/2 in this majorant; no claimed impossibility theorem'}


def original_bank():
    E,Z,nu,T=s.symbols('E Z nu T',positive=True)
    q=s.Rational(61,84);r=s.Rational(37,84)
    L=s.Rational(61,196)/nu*E**s.Rational(98,61)
    f.zero(2*nu*Z*s.diff(L,E)-E**s.Rational(37,61)*Z,
           'the inner budget uses the actual full-fluid energy law')
    bank=T**(1-q)*L**q
    target=(L/T)**q*((1-q)+q*T*E**s.Rational(37,61)*Z/L)
    f.zero(s.powsimp(s.diff(bank,T)+2*nu*Z*s.diff(bank,E)-target,force=True),
           'every remaining-horizon and remaining-energy derivative is retained')
    y=s.symbols('y',nonnegative=True)
    gap=61*y**84-84*y**61+23
    polynomial,remainder=s.div(gap,(y-1)**2)
    f.zero(remainder,'the weighted AMGM gap has its exact double root')
    f.need(all(c>0 for c in s.Poly(polynomial,y).all_coeffs()),
           'the complete weighted AMGM remainder has positive coefficients')
    second=3*E**s.Rational(4,3)/(8*nu)
    f.zero(2*nu*Z*s.diff(second,E)-E**s.Rational(1,3)*Z,
           'the complete value source has an exact original-energy bank')
    f.zero((r+q)-s.Rational(7,6),'the first bank has energy power7/6')
    return {'nonnegative_remaining_bank':'(Cg/nu)(61/(196nu))^(61/84)E^(7/6)T^(23/84)+3Cv E^(4/3)/(8nu²b^(1/3))',
            'resources':'original E0,b,nu,H and fixed angular/kernel/profile constants',
            'AMGM_certificate_degree':int(s.degree(polynomial,y)),
            'time_dependence':'actual remaining full-fluid energy and horizon; no sector/reset assumption'}


def energy_filter_and_covering():
    a,b,c,kappa=s.symbols('a b c kappa',real=True)
    f.zero(2*a*(-kappa*b*c)+2*b*(-kappa*a*c)+2*c*(2*kappa*a*b),
           'energy cancellation alone allows a nonphysical aligned triad transfer')
    v=f.vadd(f.harmonic((3,0,0),(0,1,0)),f.harmonic((4,0,0),(0,2,1),True),
             f.harmonic((7,0,0),(0,-1,3)))
    full,p=f.source(v)
    f.need(not any(full) and not p,'the true NS source vanishes for every exact collinear pair')
    m=s.symbols('m',positive=True)
    sigma=s.Rational(6,7)
    f.zero(s.limit((m*128)**(-sigma),m,s.oo),'fixed nonzero base angles eventually lie outside the paid family')
    return {'uses_beyond_energy':'the exact same-frame incompressibility null symbol and Fourier cap volume',
            'toy_triads':'energy-conserving diagnostic only, not Tao full equation or actual NS',
            'covering_filter':'on every fixed finite nonparallel Fourier fixture, paid mask vanishes as covering grows',
            'remaining_inputs':'cross-band, opposite-direction and wider same-band angles',
            'arbitrary_data_signed_residual_payment':'OPEN'}


def main():
    print(json.dumps({'null_symbol':null_symbol(),'coupled_integer_family':coupled_integer_family(),
                      'powers':anisotropic_and_heat_powers(),'original_bank':original_bank(),
                      'filters':energy_filter_and_covering(),'new_Lean_certification':False,
                      'arbitrary_data_R3_T3_regularity':'OPEN'},indent=2,sort_keys=True))


if __name__=='__main__':main()
