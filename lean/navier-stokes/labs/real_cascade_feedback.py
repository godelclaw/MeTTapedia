"""Exact real closure of complex NS and an interacting Fourier replay.

The literature's complex blowup is not a physical real NS solution.
Projection, PDE persistence and embedding obstructions are analytic;
these checks certify finite identities, not arbitrary-data regularity.
The interacting datum and critical growth rate reuse coherent_family_audit.
"""
import json
import sympy as s
import mixed_parent_action as f


def conjugate_field(u):
    return [{tuple(-j for j in k):s.conjugate(a) for k,a in v.items()} for v in u]


def project(u,condition):
    return [{k:a for k,a in v.items() if condition(k)} for v in u]


def lap(u):
    return [{k:-sum(j*j for j in k)*a for k,a in v.items()} for v in u]


def rate(u,v,order=0):
    return s.simplify(2*s.re(sum(sum(sum(j*j for j in k)**(s.Rational(order,2))*s.conjugate(a)*v[j].get(k,0)
                                      for k,a in u[j].items()) for j in range(3))))


def feedback(n):
    M,nu=s.symbols('M nu',positive=True)
    u=f.vscale(M,f.vadd(f.harmonic((0,n,0),(1,0,0),True),
             f.harmonic((0,0,n),(0,1,0)),f.harmonic((n,0,0),(0,0,1)),
             f.harmonic((n,n,0),(0,0,-1))))
    f.physical(u)
    plus=lambda k:sum(k)>0
    z=project(u,plus);zb=conjugate_field(z)
    f.exact(f.vadd(z,zb),u,'the actual real datum retains both conjugate frequency halves')
    Nz,pz=f.source(z);Nzb,pzb=f.source(zb);Nu,pu=f.source(u)
    f.exact(conjugate_field(Nz),Nzb,'conjugation preserves the complete canonical NS source')
    f.need(all(plus(k) for v in Nz for k in v),'the complex one-sided self-interaction remains one-sided')
    cross=f.vadd(Nu,f.vscale(-1,Nz),f.vscale(-1,Nzb))
    pcross=f.add(pu,f.scale(-1,pz),f.scale(-1,pzb))
    f.physical(cross)
    raw_cross=f.vadd(f.adv(z,zb),f.adv(zb,z))
    f.exact(cross,f.vscale(-1,f.vadd(raw_cross,[f.dx(pcross,j) for j in range(3)])),
            'every mixed order and its actual pressure are retained')
    return_to_plus=project(cross,plus);neutral=project(cross,lambda k:sum(k)==0)
    f.need(any(return_to_plus),'conjugate parents feed back into the positive modes')
    f.need(any(neutral),'actual mixed interaction creates a nonconstant neutral-carrier parent')
    f.zero(f.energy(u)-2*M*M,'the complete original energy is exact')
    f.zero(f.energy(z)-M*M,'one-sided Hermitian energy is half the physical energy')
    f.zero(rate(z,Nz)-n*M**3/4,'the autonomous complex component creates Hermitian energy')
    f.zero(rate(z,return_to_plus)+n*M**3/4,'the actual conjugate feedback cancels that energy production')
    f.zero(rate(u,Nu),'the full actual real source conserves positive kinetic energy')
    forcing=f.vscale(-1,cross)
    f.zero(rate(u,forcing)-n*M**3/2,'unchanged realification needs a force with positive direct work')
    ut=f.vadd(f.vscale(nu,lap(u)),Nu)
    zt=f.vadd(f.vscale(nu,lap(z)),Nz)
    f.zero(rate(u,ut)+5*nu*n*n*M*M,'actual unforced real energy decreases with viscosity')
    f.zero(rate(z,zt)-(n*M**3/4-s.Rational(5,2)*nu*n*n*M*M),
           'positive viscosity is retained in the complex energy increase')
    critical=rate(u,ut,1)
    expected=n*n*M**3*(s.sqrt(2)-1)/2-nu*n**3*M*M*(3+2*s.sqrt(2))
    f.zero(critical-expected,'the previous actual critical H1/2 growth fixture is reused exactly')
    f.need(14*s.sqrt(2)>19,'M>=32nu n retains strict critical growth despite energy-safe parent return')
    real=f.vscale(s.Rational(1,2),u)
    imaginary=f.vscale(1/(2*s.I),f.vadd(z,f.vscale(-1,zb)))
    f.physical(real);f.physical(imaginary)
    T=s.simplify(sum(f.times(imaginary[i],f.times(imaginary[j],f.dx(real[i],j))).get((0,0,0),0)
                     for i in range(3) for j in range(3)))
    f.zero(T+n*M**3/16,'both real and imaginary complex components receive the same signed nonlinear energy')
    neutral_energy=f.energy(neutral)
    f.zero(neutral_energy-s.Rational(3,8)*n*n*M**4,
           'the actual neutral-carrier parent has a nonzero quadratic birth coefficient')
    return {'n':n,'real_energy':'2M²','complex_Hermitian_energy':'M²',
            'complex_nonlinear_energy_rate':'nM³/4','conjugate_return_rate':'-nM³/4',
            'required_realification_force_work':'nM³/2',
            'actual_real_energy_rate':'-5nu n²M²',
            'actual_critical_H1_over_2_rate':str(expected),
            'critical_growth_condition':'M>=32nu n',
            'neutral_source_energy':str(neutral_energy),
            'mixed_source_modes':len(set().union(*cross)),
            'neutral_source_modes':len(set().union(*neutral)),
            'mixed_pressure_modes':len(pcross),
            'scope':'full 3D actual NS initial jet; local real and complex PDE histories analytic, not a truncated evolution'}


def projection_and_signature():
    Dv,Dw,T,nu=s.symbols('Dv Dw T nu',real=True)
    Ev=-2*nu*Dv-2*T;Ew=-2*nu*Dw-2*T
    f.zero(Ev+Ew+2*nu*(Dv+Dw)+4*T,
           'complex NS has an unsigned Hermitian energy production, not a physical energy inequality')
    f.zero(Ev-Ew+2*nu*(Dv-Dw),
           'complex bilinear cancellation controls an indefinite energy difference')
    return {'real_imaginary_equations':'v_t=nu Delta v+N(v)-N(w), w_t=nu Delta w+N(v,w)+N(w,v)',
            'Hermitian_energy_rate':'(Ev+Ew)prime=-2nu(Dv+Dw)-4T, T=int w_i w_j partial_j v_i',
            'indefinite_difference':'(Ev-Ew)prime=-2nu(Dv-Dw)',
            'orthogonal_component_obstruction':'if Z=P_C U with C disjoint from -C and U real unforced, 2||Z(t)||2²<=||U0||2²',
            'scope':'excludes an unchanged L2-divergent complex component through a fixed bounded projection, not every real singularity'}


if __name__=='__main__':
    print(json.dumps({'signature':projection_and_signature(),'actual_feedback':[feedback(n) for n in [1,3]],
                      'status':'complex blowup is not a ready-made real unforced cascade; full original-data critical history price OPEN'},
                     indent=2,sort_keys=True))
